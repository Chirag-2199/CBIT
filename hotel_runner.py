#!/usr/bin/env python3
"""
Azzurro Hotel automation.

Layout (top to bottom):
  1. ApiClient         - auth, rate limiting, bounded retries with backoff
  2. Pure helpers      - room / booking rules, message classification, notice parsing
  3. Ctx               - shared state (latest rooms, booking cache, cooldowns)
  4. EventPoller       - cursor handling and event de-duplication
  5. BookingCache      - merged booking data + throttled reconciliation
  6. ArrivalManager    - assigns rooms to arriving guests
  7. SafetyManager     - safety-inspector notices (evacuate, clean, protect)
  8. CleaningManager   - at most two cleaners, never occupied rooms
  9. RepairManager     - one repair person, queue
 10. MessageManager    - classify and reply exactly once
 11. Runner            - main scheduler

Standard library only. The API key is read from HOTEL_API_KEY.
"""

import json
import os
import re
import sys
import time
import urllib.error
import urllib.request
from urllib.parse import quote

BASE_URL = "https://ai-interview.azzurrohotels.com/api/hotel/v1"

POLL_SECONDS = 3.0                 # main loop interval
MIN_REQUEST_GAP = 0.25             # <= 4 requests/second (limit is 5)
REQUEST_TIMEOUT = 15
MAX_RETRIES = 3                    # for transient failures only
BACKOFF_BASE = 1.0
BACKOFF_MAX = 8.0
TRANSIENT_STATUS = {429, 500, 502, 503, 504}

BOOKING_REFRESH_SECONDS = 60.0     # periodic reconciliation
BOOKING_WANTED_REFRESH_SECONDS = 10.0   # when a guest/booking is missing
MAX_CLEANERS = 2
CLEAN_REQUEST_GRACE = 15.0         # seconds to trust a /clean we just sent
REPAIR_MINUTES = 45
EVACUATE_LEAD_MINUTES = 120        # start moving guests this long before a deadline
MAX_REPAIR_ATTEMPTS = 5
MAX_INTAKE_ATTEMPTS = 60
EVENT_PAGE_HINT = 50               # a batch this big may have a next page

ALLOWED_TOPICS = (
    "room_problem", "noise", "late_arrival", "early_checkin",
    "refund", "lost_property", "safety", "question",
)


HOTEL_TIME = {"now": None}         # minutes since midnight, updated every tick


def log(tag, message):
    t = HOTEL_TIME["now"]
    stamp = "--:--" if t is None else f"{t // 60:02d}:{t % 60:02d}"
    print(f"{stamp} [{tag}] {message}", flush=True)


# ===========================================================================
# 1. API client
# ===========================================================================
def urllib_transport(method, url, headers, body, timeout):
    request = urllib.request.Request(url, data=body, method=method, headers=headers)
    try:
        with urllib.request.urlopen(request, timeout=timeout) as response:
            return response.status, response.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as error:
        return error.code, error.read().decode("utf-8", "replace")


class ApiResult:
    def __init__(self, status, data, text):
        self.status = status
        self.data = data
        self.text = text or ""

    @property
    def ok(self):
        return (
            self.status is not None
            and 200 <= self.status < 300
            and self.data is not None
        )

    @property
    def transient(self):
        """Worth retrying: network error, 429/5xx, or an unreadable 2xx body."""
        if self.status is None or self.status in TRANSIENT_STATUS:
            return True
        return 200 <= self.status < 300 and self.data is None

    def says(self, fragment):
        return fragment.lower() in self.text.lower()


class ApiClient:
    def __init__(self, api_key, transport=urllib_transport,
                 clock=time.monotonic, sleep=time.sleep):
        self.headers = {
            "Authorization": f"Bearer {api_key}",
            "Content-Type": "application/json",
            "Accept": "application/json",
        }
        self.transport = transport
        self.clock = clock
        self.sleep = sleep
        self._last_request = None
        self.request_count = 0

    def _throttle(self):
        if self._last_request is not None:
            wait = MIN_REQUEST_GAP - (self.clock() - self._last_request)
            if wait > 0:
                self.sleep(wait)
        self._last_request = self.clock()

    def request(self, method, endpoint, payload=None, expected=()):
        """Never raises. `expected` = HTTP codes the caller handles quietly."""
        body = None if payload is None else json.dumps(payload).encode()
        result = ApiResult(None, None, "")

        for attempt in range(MAX_RETRIES + 1):
            self._throttle()
            self.request_count += 1

            try:
                status, text = self.transport(
                    method, BASE_URL + endpoint, self.headers, body, REQUEST_TIMEOUT
                )
            except Exception as error:      # timeout, DNS, reset, ...
                status, text = None, f"{type(error).__name__}: {error}"

            data = None
            if status is not None and 200 <= status < 300:
                try:
                    data = json.loads(text) if text.strip() else {}
                except ValueError:
                    data = None

            result = ApiResult(status, data, text)

            if result.ok:
                return result
            if not result.transient:         # 400, 401, 404, 409, ...: permanent
                break
            if attempt < MAX_RETRIES:
                self.sleep(min(BACKOFF_BASE * 2 ** attempt, BACKOFF_MAX))

        if result.status not in expected:
            log("API", f"{method} {endpoint} -> {result.status}: {result.text[:200]}")
        return result

    def get(self, endpoint):
        return self.request("GET", endpoint)

    def post(self, endpoint, payload, expected=()):
        return self.request("POST", endpoint, payload, expected)


def get_items(data, key):
    if isinstance(data, list):
        return data
    if isinstance(data, dict):
        if isinstance(data.get(key), list):
            return data[key]
        inner = data.get("data")
        if isinstance(inner, list):
            return inner
        if isinstance(inner, dict) and isinstance(inner.get(key), list):
            return inner[key]
    return []


# ===========================================================================
# 2. Pure helpers
# ===========================================================================
def to_int(value, default=0):
    try:
        return int(value)
    except (ValueError, TypeError):
        return default


def truthy(value):
    if isinstance(value, str):
        return value.strip().lower() in ("true", "yes", "1", "y")
    return bool(value)


def room_no(room):
    return str(room.get("room", ""))


def room_occupant(room):
    value = room.get("occupied_by")
    if isinstance(value, dict):
        value = value.get("booking_id")
    return None if value in (None, "", False) else str(value)


def room_is_clean(room):
    return room.get("clean") is True


def room_has_cleaner(room):
    return truthy(room.get("cleaner_inside", False))


def room_floor(room):
    number = room_no(room)
    value = to_int(room.get("floor"), -1)
    if value >= 0:
        return value
    return to_int(number[:1]) if number else 0


def room_capacity(room):
    number = room_no(room)
    ending = number[-1:] if number else ""
    if ending in ("1", "2"):
        return 1          # single
    if ending in ("3", "4"):
        return 2          # double
    if ending == "5":
        return 4          # family
    kind = str(room.get("type", "")).lower()
    if "family" in kind:
        return 4
    if "double" in kind:
        return 2
    if "single" in kind:
        return 1
    return 0


_PEOPLE = (r"(?:sister|brother|friend|partner|wife|husband|spouse|girlfriend|boyfriend|"
           r"mother|father|mum|mom|dad|colleague|daughter|son|cousin|aunt|uncle)")
_JOINER = re.compile(
    r"\b" + _PEOPLE + r"\b.{0,40}\b(?:join\w*|coming|staying|arriv\w*|travel\w*)\b"
    r"|\b(?:joined by|joining|travel\w* with|staying with)\b.{0,25}\b" + _PEOPLE + r"\b")
_BIGGER_BED = re.compile(
    r"\b(?:bigger|larger|double|king|queen|twin|extra|second)\s+(?:bed|guest|person)\b"
    r"|\b(?:two|2)\s+(?:of us|people|guests|adults)\b")


def booking_need(booking):
    """Smallest room capacity that fits this booking."""
    kind = str(booking.get("room_type", "")).lower()
    base = 4 if "family" in kind else 2 if "double" in kind else 1

    guests = to_int(booking.get("guests"))
    adults = to_int(booking.get("adults"))
    children = to_int(booking.get("children"))

    if guests:
        party = guests
    elif adults:
        party = adults + children
    elif children:
        party = children + 1
    else:
        party = 1

    comment = str(booking.get("comment", "") or "").lower()
    if _JOINER.search(comment):
        party += 1                      # an extra person is coming
    elif _BIGGER_BED.search(comment):
        party = max(party, 2)

    return min(max(base, party), 4)


def is_complete(booking):
    """A booking built only from a partial 'changed' event lacks room_type."""
    return isinstance(booking, dict) and booking.get("room_type") not in (None, "")


def needs_step_free(booking):
    return truthy(booking.get("step_free", False))


def room_fits(booking, room):
    if room_capacity(room) < booking_need(booking):
        return False
    if needs_step_free(booking) and room_floor(room) != 1:
        return False
    return True


def room_free_for_assignment(room):
    return (
        room_occupant(room) is None
        and room_is_clean(room)
        and not room_has_cleaner(room)
    )


ORDINALS = {"first": 1, "1st": 1, "second": 2, "2nd": 2,
            "third": 3, "3rd": 3, "fourth": 4, "4th": 4}


def preferred_floor(comment, rooms):
    text = comment.lower()
    if "ground floor" in text:
        return 1
    if "top floor" in text:
        floors = [room_floor(r) for r in rooms]
        return max(floors) if floors else None
    match = re.search(r"\bfloor\s*(\d)\b", text)
    if match:
        return int(match.group(1))
    match = re.search(r"\b(first|second|third|fourth|1st|2nd|3rd|4th|\d)\s*floor\b", text)
    if match:
        word = match.group(1)
        return ORDINALS.get(word) or to_int(word) or None
    return None


def _floor_number(word):
    return ORDINALS.get(word) or to_int(word) or None


_NUM = r"(first|second|third|fourth|1st|2nd|3rd|4th|\d)"


def comment_rules(comment, rooms):
    """-> (max_floor, wanted_floor) from a booking comment."""
    text = comment.lower()
    max_floor = None

    match = re.search(r"\b(?:nothing|not|no|never)\s+(?:above|higher than|over)\s+"
                      r"(?:the\s+)?(?:floor\s*)?" + _NUM + r"\b", text)
    if match:
        max_floor = _floor_number(match.group(1))
    else:
        match = re.search(r"\b(?:below|under|lower than)\s+(?:the\s+)?(?:floor\s*)?"
                          + _NUM + r"\b", text)
        if match and _floor_number(match.group(1)):
            max_floor = _floor_number(match.group(1)) - 1 or 1

    if max_floor is None:
        if re.search(r"ground floor|wheelchair|mobility|stairs|knee|crutch|walking (?:stick|frame|difficult\w*)"
                     r"|can'?t climb|elderly|disabled|disability", text):
            max_floor = 1
        elif re.search(r"height|vertigo|low(?:er)? floor|dizz", text):
            max_floor = 2

    wanted = None if max_floor is not None else preferred_floor(comment, rooms)
    if wanted is None and max_floor is None and re.search(r"high(?:er)? floor|upper floor|good view|\bview\b", text):
        floors = [room_floor(r) for r in rooms]
        wanted = max(floors) if floors else None
    return max_floor, wanted


def choose_room(booking, rooms, excluded=()):
    """Smallest suitable free room; comments only act as soft preferences."""
    comment = str(booking.get("comment", "") or "")
    max_floor, wanted_floor = comment_rules(comment, rooms)
    match = re.search(r"\broom\s*(\d{3})\b", comment.lower())
    wanted_room = match.group(1) if match else None
    need = booking_need(booking)
    excluded = set(excluded)

    best = None
    for room in rooms:
        number = room_no(room)
        if not number or number in excluded:
            continue
        if not room_free_for_assignment(room) or not room_fits(booking, room):
            continue

        score = float(room_capacity(room) - need)   # do not waste big rooms
        if room_floor(room) == 1 and not needs_step_free(booking):
            score += 0.3                             # keep ground floor for step-free guests
        if max_floor is not None and room_floor(room) > max_floor:
            score += 10                              # comment constraint: avoid unless nothing else
        if wanted_floor is not None and room_floor(room) != wanted_floor:
            score += 3
        if wanted_room and number == wanted_room:
            score -= 0.4
        key = (score, number)
        if best is None or key < best[0]:
            best = (key, number)

    return best[1] if best else None


def apply_assignment(rooms, booking_id, new_room):
    """Mirror a successful /assign in the local room list."""
    for room in rooms:
        if room_occupant(room) == booking_id:
            room["occupied_by"] = None
            room["clean"] = False
        if room_no(room) == new_room:
            room["occupied_by"] = booking_id
            room["clean"] = False


# ---- message classification ------------------------------------------------
def _topic(*alternatives):
    return re.compile(r"(?<!\w)(?:" + "|".join(alternatives) + r")(?![\w-])")


TOPIC_PATTERNS = {
    "refund": _topic(
        r"refunds?", r"refunded", r"money back", r"reimburs\w*",
        r"compensat\w*", r"charge\s?back", r"overcharg\w*"),
    "safety": _topic(
        r"safety", r"unsafe", r"not safe", r"fire", r"smoke", r"gas leak",
        r"smell\w* (?:of )?gas", r"danger\w*", r"injur\w*", r"hurt",
        r"emergency", r"threat\w*", r"intruder", r"assault\w*",
        r"electric(?:al)? shock", r"sparks?", r"ambulance", r"police"),
    "room_problem": _topic(
        r"broken", r"broke", r"not working", r"doesn'?t work",
        r"does not work", r"won'?t (?:work|turn on|flush|close|open|lock)",
        r"leak\w*", r"faulty", r"malfunction\w*", r"no hot water",
        r"no (?:heating|heat|power|electricity|water|light)s?",
        r"stuck", r"jammed", r"clogged", r"blocked", r"overflow\w*",
        r"flood\w*", r"repair\w*", r"needs? fixing"),
    "noise": _topic(
        r"nois\w*", r"loud\w*", r"music", r"party", r"shouting", r"screaming",
        r"disturb\w*", r"can'?t sleep", r"keeping (?:me|us) awake"),
    "late_arrival": _topic(
        r"arriv\w* late", r"late arrival", r"be late", r"running late",
        r"late check-?in", r"arriv\w* after", r"flight (?:is )?delayed"),
    "early_checkin": _topic(
        r"early check-?in", r"check[- ]?in early", r"arriv\w* early",
        r"early arrival", r"early check ?in"),
    "lost_property": _topic(
        r"lost", r"left behind", r"left (?:my|our)", r"forgot\w*",
        r"misplaced", r"missing (?:my|our|item|wallet|phone|bag|keys?)",
        r"can'?t find my"),
}

TOPIC_ORDER = ("safety", "refund", "room_problem", "noise",
               "lost_property", "late_arrival", "early_checkin")


def message_text(data):
    for key in ("text", "message", "body", "content"):
        if data.get(key):
            return str(data[key])
    return ""


def classify_message(text):
    lowered = str(text).lower()
    topics = [t for t in TOPIC_ORDER if TOPIC_PATTERNS[t].search(lowered)]
    return topics or ["question"]


REPLY_PARTS = {
    "safety": ("Your safety concern has been escalated to the hotel manager as "
               "urgent. If you are in danger, please leave the room and go to "
               "reception or contact the emergency services."),
    "refund": ("Your refund request has been passed to the hotel manager, who is "
               "the only person who can approve refunds. We cannot confirm a "
               "refund at this stage."),
    "room_problem": ("We are sorry about the problem with your room. We are "
                     "arranging for our maintenance person to look at it."),
    "noise": ("We are sorry about the noise. We have passed this to the hotel "
              "team so it can be looked into."),
    "lost_property": ("We have passed your lost-property enquiry to the hotel "
                      "team, who will check and follow up with you."),
    "late_arrival": "Thank you for letting us know. We have noted your late arrival.",
    "early_checkin": ("We will do our best to help with early check-in; it depends "
                      "on a clean room being available."),
    "question": ("Thank you for your message. The hotel team has received your "
                 "enquiry and will get back to you."),
}


def build_reply(topics):
    return " ".join(REPLY_PARTS[t] for t in TOPIC_ORDER + ("question",) if t in topics)


# ---- safety notice parsing -------------------------------------------------
def parse_clock(text):
    """First HH:MM found in text, as minutes since midnight (or None)."""
    match = re.search(r"\b([01]?\d|2[0-3]):([0-5]\d)\b", str(text))
    return int(match.group(1)) * 60 + int(match.group(2)) if match else None


_NUMBER_WORDS = {"a": 1, "an": 1, "one": 1, "two": 2, "three": 3, "four": 4}
_DURATION = r"(\d+(?:\.\d+)?|an?|one|two|three|four)[\s-]*(hours?|hrs?|minutes?|mins?)\b"


def parse_notice(text):
    """-> dict(rooms, deadline, duration) from a safety-inspector notice."""
    lowered = text.lower()
    rooms = sorted(set(re.findall(r"(?<![\d:.])(\d{3})(?![\d:])", lowered)))
    times = [int(h) * 60 + int(m)
             for h, m in re.findall(r"\b([01]?\d|2[0-3]):([0-5]\d)\b", lowered)]
    deadline = times[0] if times else None

    duration = None
    if len(times) >= 2 and times[1] > times[0]:
        duration = times[1] - times[0]
    elif "half an hour" in lowered or "half hour" in lowered:
        duration = 30
    else:
        match = re.search(r"\bfor\s+" + _DURATION, lowered) or re.search(_DURATION, lowered)
        if match:
            raw = match.group(1)
            amount = _NUMBER_WORDS.get(raw) or float(raw)
            duration = int(amount * (60 if match.group(2).startswith("h") else 1))

    return {"rooms": rooms, "deadline": deadline, "duration": duration or 60}


# ===========================================================================
# 3. Shared state
# ===========================================================================
class Ctx:
    def __init__(self, client, clock=time.monotonic):
        self.client = client
        self.clock = clock
        self.rooms = []
        self.bookings = {}
        self.cancelled = set()
        self.now_min = None            # hotel time, minutes since midnight
        self.protected = set()         # rooms reserved by active safety notices
        self.priority_clean = []       # protected rooms to clean first
        self.wanted_clean = set()      # dirty rooms a waiting guest could use
        self.want_bookings = False     # somebody is waiting on missing booking data
        self.fetch_booking = lambda booking_id: None   # set by Runner
        self._cooldown = {}
        self._last_note = {}

    def get_booking(self, booking_id, allow_guess=False):
        """Cache -> direct fetch -> (optionally) a safe guess. Never leaves a guest stuck."""
        booking = self.bookings.get(booking_id)
        if not is_complete(booking) and not self.cooling(("fetch", booking_id)):
            self.cool(("fetch", booking_id), 5)
            booking = self.fetch_booking(booking_id) or booking
        if not is_complete(booking):
            if not allow_guess:
                return None
            self.note(("guess", booking_id), "BOOKING",
                      f"{booking_id}: details unavailable, assuming a double room")
            booking = {**(booking or {}), "booking_id": booking_id, "room_type": "double"}
        return booking

    def cooling(self, key):
        return self.clock() < self._cooldown.get(key, 0)

    def cool(self, key, seconds):
        self._cooldown[key] = self.clock() + seconds

    def note(self, key, tag, message):
        """Log only when the message for this key changes (no flooding)."""
        if self._last_note.get(key) != message:
            self._last_note[key] = message
            log(tag, message)

    def room(self, number):
        for room in self.rooms:
            if room_no(room) == str(number):
                return room
        return None

    def room_of(self, booking_id):
        for room in self.rooms:
            if room_occupant(room) == booking_id:
                return room
        return None


# ===========================================================================
# 4. Events
# ===========================================================================
def id_key(event_id):
    match = re.fullmatch(r"\D*(\d+)", str(event_id))
    return int(match.group(1)) if match else None


class EventPoller:
    """Keeps a forward-only cursor and drops events it has already returned."""

    def __init__(self, client):
        self.client = client
        self.cursor = "0"
        self.seen = set()

    @staticmethod
    def _event_key(event):
        if event.get("event_id") is not None:
            return str(event["event_id"])
        return json.dumps(event, sort_keys=True)

    def poll(self):
        fresh_events = []

        for _ in range(5):
            result = self.client.get(f"/events?after={quote(str(self.cursor))}")
            if not result.ok:
                break                      # cursor unchanged: nothing is lost

            events = [e for e in get_items(result.data, "events") if isinstance(e, dict)]
            if not events:
                break

            keys = [id_key(e["event_id"]) if e.get("event_id") is not None else None
                    for e in events]
            if all(k is not None for k in keys):
                events = [e for _, e in sorted(zip(keys, events), key=lambda p: p[0])]
                newest = events[-1]
                moved = id_key(newest["event_id"]) > (id_key(self.cursor) or 0)
            else:
                newest = events[-1]
                moved = newest.get("event_id") is not None and \
                    str(newest["event_id"]) != str(self.cursor)

            batch = []
            for event in events:
                key = self._event_key(event)
                if key not in self.seen:
                    self.seen.add(key)
                    batch.append(event)
            fresh_events.extend(batch)

            nxt = result.data.get("next") if isinstance(result.data, dict) else None
            if nxt not in (None, ""):
                moved = str(nxt) != str(self.cursor)
                self.cursor = str(nxt)
            elif moved:
                self.cursor = newest["event_id"]
            if not (batch and moved and len(events) >= EVENT_PAGE_HINT):
                break

        return fresh_events


# ===========================================================================
# 5. Booking cache
# ===========================================================================
class BookingCache:
    def __init__(self, ctx):
        self.ctx = ctx
        self.last_refresh = None

    def merge(self, data):
        inner = data.get("booking") if isinstance(data.get("booking"), dict) else data
        booking_id = str(inner.get("booking_id", "") or "")
        if not booking_id:
            return None
        merged = {**self.ctx.bookings.get(booking_id, {}), **inner}
        self.ctx.bookings[booking_id] = merged
        if str(merged.get("status", "")).lower() in ("cancelled", "canceled"):
            self.ctx.cancelled.add(booking_id)
        return booking_id

    def fetch_one(self, booking_id):
        """No per-booking endpoint exists: reload the whole (paginated) report."""
        self.refresh()
        booking = self.ctx.bookings.get(booking_id)
        return booking if is_complete(booking) else None

    def refresh(self):
        ctx = self.ctx
        self.last_refresh = ctx.clock()
        ctx.want_bookings = False

        page, pages = 1, 1
        while page <= pages and page <= 20:
            result = ctx.client.get(f"/bookings?page={page}")
            if not result.ok:
                return
            if isinstance(result.data, dict):
                pages = max(pages, to_int(result.data.get("pages"), 1))
            for booking in get_items(result.data, "bookings"):
                if isinstance(booking, dict):
                    self.merge(booking)
            page += 1
        ctx.note("bookings", "BOOKINGS", f"{len(ctx.bookings)} bookings known ({pages} pages)")

    def maybe_refresh(self):
        ctx = self.ctx
        gap = BOOKING_WANTED_REFRESH_SECONDS if ctx.want_bookings else BOOKING_REFRESH_SECONDS
        if self.last_refresh is not None and ctx.clock() - self.last_refresh < gap:
            return
        self.refresh()


# ===========================================================================
# 6. Arrivals
# ===========================================================================
class ArrivalManager:
    def __init__(self, ctx):
        self.ctx = ctx
        self.pending = {}          # booking_id -> time first seen
        self.recheck = set()       # in-house bookings that changed

    def on_arrived(self, booking_id):
        if booking_id and booking_id not in self.ctx.cancelled:
            self.pending.setdefault(booking_id, self.ctx.clock())

    def on_changed(self, booking_id):
        if booking_id:
            self.recheck.add(booking_id)

    def on_cancelled(self, booking_id):
        self.pending.pop(booking_id, None)
        self.recheck.discard(booking_id)

    def step(self):
        ctx = self.ctx
        if not ctx.rooms:
            return
        ctx.wanted_clean = set()

        # A changed booking only moves a guest if their current room no longer fits.
        for booking_id in list(self.recheck):
            booking = ctx.bookings.get(booking_id)
            current = ctx.room_of(booking_id)
            if current is None:
                self.recheck.discard(booking_id)
                continue
            if not is_complete(booking):
                ctx.want_bookings = True
                continue
            if not room_fits(booking, current):
                self.pending.setdefault(booking_id, ctx.clock())
                log("CHANGE", f"{booking_id} no longer fits room {room_no(current)}")
            self.recheck.discard(booking_id)

        for booking_id, since in sorted(self.pending.items(), key=lambda kv: kv[1]):
            if booking_id in ctx.cancelled:
                self.pending.pop(booking_id, None)
                log("CANCELLED", f"{booking_id} dropped from pending arrivals")
                continue

            known = is_complete(ctx.bookings.get(booking_id))
            booking = ctx.get_booking(booking_id, allow_guess=ctx.clock() - since >= 6)
            if booking is None:
                ctx.want_bookings = True
                ctx.note(("wait", booking_id), "WAIT", f"{booking_id}: booking data not available yet")
                continue
            if not known and not is_complete(ctx.bookings.get(booking_id)):
                self.recheck.add(booking_id)     # guessed: verify when real data arrives

            current = ctx.room_of(booking_id)
            if current is not None and room_fits(booking, current) \
                    and room_no(current) not in ctx.protected:
                self.pending.pop(booking_id, None)       # already has a suitable room
                log("ASSIGNED", f"{booking_id} already in room {room_no(current)}")
                continue

            if ctx.cooling(("assign", booking_id)):
                continue

            excluded = set(ctx.protected)
            if current is not None:
                excluded.add(room_no(current))
            target = choose_room(booking, ctx.rooms, excluded)
            if target is None:
                fitting = [r for r in ctx.rooms
                           if room_no(r) not in excluded and room_occupant(r) is None
                           and room_fits(booking, r)]
                cleaning = [room_no(r) for r in fitting if room_has_cleaner(r)]
                dirty = sorted((room_no(r) for r in fitting
                                if not room_is_clean(r) and not room_has_cleaner(r)),
                               key=lambda n: (room_capacity(ctx.room(n)), n))
                if dirty and not cleaning:
                    ctx.wanted_clean.add(dirty[0])       # clean it first
                ctx.note(("wait", booking_id), "WAIT",
                         f"{booking_id}: no suitable free room yet "
                         f"(needs capacity {booking_need(booking)}"
                         f"{', step-free' if needs_step_free(booking) else ''}; "
                         f"dirty fitting={dirty} being-cleaned={cleaning})")
                continue

            result = ctx.client.post("/assign", {"booking_id": booking_id, "room": target})
            if result.ok:
                apply_assignment(ctx.rooms, booking_id, target)
                self.pending.pop(booking_id, None)
                ctx.note(("wait", booking_id), "ASSIGNED", f"{booking_id} -> room {target}")
            else:
                ctx.cool(("assign", booking_id), 3 if result.transient else 10)


# ===========================================================================
# 7. Safety notices
# ===========================================================================
class SafetyManager:
    """Inspector notice: rooms must be empty AND clean at the deadline and stay
    that way for the stated duration. State is verified from /rooms every tick."""

    def __init__(self, ctx):
        self.ctx = ctx
        self.notices = []
        self.keys = set()

    def on_notice(self, key, text):
        if key in self.keys:
            return
        self.keys.add(key)

        parsed = parse_notice(text)
        deadline = parsed["deadline"]
        notice = {
            "key": key,
            "rooms": set(parsed["rooms"]),
            "deadline": deadline,
            "end": None if deadline is None else deadline + parsed["duration"],
            "done": False,
            "warned": False,
            "met": False,
        }
        self.notices.append(notice)

        def hhmm(m):
            return "unknown" if m is None else f"{m // 60:02d}:{m % 60:02d}"

        log("NOTICE", f"{text}")
        log("NOTICE", f"parsed: rooms={sorted(notice['rooms'])} deadline={hhmm(deadline)} "
                      f"until={hhmm(notice['end'])}")
        if not notice["rooms"] or deadline is None:
            log("NOTICE", "WARNING: could not fully parse this notice - check it manually")
        self._refresh_protected()

    def _active(self):
        return [n for n in self.notices if not n["done"]]

    def _refresh_protected(self):
        protected = set()
        for notice in self._active():
            protected |= notice["rooms"]
        self.ctx.protected = protected

    def _evacuate(self, room, booking_id):
        ctx = self.ctx
        booking = ctx.get_booking(booking_id, allow_guess=True)
        if ctx.cooling(("evac", booking_id)):
            return

        target = choose_room(booking, ctx.rooms, set(ctx.protected) | {room_no(room)})
        if target is None:
            ctx.note(("evac", booking_id), "SAFETY",
                     f"room {room_no(room)}: no replacement room for {booking_id} yet")
            return

        result = ctx.client.post("/assign", {"booking_id": booking_id, "room": target})
        if result.ok:
            apply_assignment(ctx.rooms, booking_id, target)
            ctx.note(("evac", booking_id), "SAFETY",
                     f"moved {booking_id} from room {room_no(room)} to {target}")
        else:
            ctx.cool(("evac", booking_id), 3 if result.transient else 10)

    def step(self):
        ctx = self.ctx
        now = ctx.now_min

        for notice in self._active():
            if notice["end"] is not None and now is not None and now >= notice["end"]:
                notice["done"] = True
                log("SAFETY", f"protection period for rooms {sorted(notice['rooms'])} is over")
        self._refresh_protected()

        priority = []
        for notice in sorted(self._active(), key=lambda n: n["deadline"] or 0):
            deadline = notice["deadline"]
            started = now is None or deadline is None or now >= deadline - EVACUATE_LEAD_MINUTES
            if not started or not ctx.rooms:
                continue

            states, all_ready = [], True
            for number in sorted(notice["rooms"]):
                room = ctx.room(number)
                if room is None:
                    states.append(f"{number}:unknown-room")
                    continue
                occupant = room_occupant(room)
                if occupant:
                    self._evacuate(room, occupant)
                    occupant = room_occupant(room)       # may have changed
                if occupant:
                    states.append(f"{number}:occupied")
                    all_ready = False
                elif room_has_cleaner(room):
                    states.append(f"{number}:being-cleaned")
                    all_ready = False
                    priority.append(number)
                elif not room_is_clean(room):
                    states.append(f"{number}:needs-cleaning")
                    all_ready = False
                    priority.append(number)
                else:
                    states.append(f"{number}:READY")

            ctx.note(("notice", notice["key"]), "SAFETY", " ".join(states))
            notice["met"] = all_ready

            if deadline is not None and now is not None and now >= deadline:
                if all_ready and not notice["warned"]:
                    ctx.note(("deadline", notice["key"]), "SAFETY", "deadline reached: all rooms empty and clean")
                elif not all_ready and not notice["warned"]:
                    notice["warned"] = True
                    log("SAFETY", "WARNING: deadline reached but rooms are not ready: " + " ".join(states))

        ctx.priority_clean = priority


# ===========================================================================
# 8. Cleaning
# ===========================================================================
class CleaningManager:
    def __init__(self, ctx):
        self.ctx = ctx
        self.requested = {}        # room -> time we asked
        self.dirty_since = {}      # room -> first time seen dirty and vacant
        self.repair_room = lambda: None

    def on_finished(self, room):
        self.requested.pop(str(room), None)

    def step(self):
        ctx = self.ctx
        rooms = ctx.rooms
        if not rooms:
            return
        now = ctx.clock()
        by_no = {room_no(r): r for r in rooms}

        for number, room in by_no.items():
            if room_is_clean(room) and not room_has_cleaner(room):
                self.requested.pop(number, None)
                self.dirty_since.pop(number, None)
            elif room_occupant(room) is None and not room_has_cleaner(room):
                self.dirty_since.setdefault(number, now)

        for number, asked in list(self.requested.items()):
            room = by_no.get(number)
            if room is not None and not room_has_cleaner(room) and now - asked > CLEAN_REQUEST_GRACE:
                del self.requested[number]          # never started: allow a retry

        active = {n for n, r in by_no.items() if room_has_cleaner(r)} | set(self.requested)
        free = MAX_CLEANERS - len(active)
        if free <= 0:
            return

        priority = ctx.priority_clean
        repairing = self.repair_room()

        candidates = [
            r for r in rooms
            if room_occupant(r) is None            # never clean an occupied room
            and not room_is_clean(r)
            and not room_has_cleaner(r)
            and room_no(r) not in self.requested
            and room_no(r)
            and (room_no(r) != repairing or room_no(r) in priority)
        ]
        candidates.sort(key=lambda r: (
            0 if room_no(r) in priority else 1 if room_no(r) in ctx.wanted_clean else 2,
            priority.index(room_no(r)) if room_no(r) in priority else 0,
            self.dirty_since.get(room_no(r), now),
            room_no(r),
        ))

        for room in candidates:
            if free <= 0:
                break
            number = room_no(room)
            if ctx.cooling(("clean", number)):
                continue
            result = ctx.client.post("/clean", {"room": number})
            if result.ok:
                self.requested[number] = now
                room["cleaner_inside"] = True
                free -= 1
                log("CLEANING", f"started room {number}"
                                + (" (safety priority)" if number in priority else ""))
            else:
                ctx.cool(("clean", number), 3 if result.transient else 10)
                break          # likely no free cleaner: do not hammer the API


# ===========================================================================
# 9. Repairs
# ===========================================================================
class RepairManager:
    def __init__(self, ctx):
        self.ctx = ctx
        self.intake = []           # reported problems whose room is not known yet
        self.seen_messages = set()
        self.queue = []            # {"room", "urgent", "since", "attempts"}
        self.active = None
        self.started_at = None     # hotel minutes

    def active_room(self):
        return self.active

    def request(self, data, urgent):
        message_id = str(data.get("message_id", ""))
        if message_id in self.seen_messages:
            return
        self.seen_messages.add(message_id)
        self.intake.append({
            "booking_id": str(data.get("booking_id", "") or ""),
            "room": str(data["room"]) if data.get("room") else None,
            "text": message_text(data),
            "urgent": urgent,
            "attempts": 0,
        })

    def on_finished(self, room):
        if self.active is not None and str(room) == self.active:
            log("REPAIR", f"finished room {self.active}")
            self.active = None
            self.started_at = None

    def _resolve_room(self, item):
        ctx = self.ctx
        if item["room"] and ctx.room(item["room"]):
            return item["room"]
        current = ctx.room_of(item["booking_id"]) if item["booking_id"] else None
        if current is not None:
            return room_no(current)
        match = re.search(r"\broom\s*(\d{3})\b", item["text"].lower())
        if match and ctx.room(match.group(1)):
            return match.group(1)
        booking = ctx.bookings.get(item["booking_id"], {})
        if booking.get("room") and ctx.room(booking["room"]):
            return str(booking["room"])
        return None

    def _enqueue(self, room, urgent):
        if room == self.active:
            return
        for job in self.queue:
            if job["room"] == room:
                job["urgent"] = job["urgent"] or urgent
                return
        self.queue.append({"room": room, "urgent": urgent,
                           "since": self.ctx.clock(), "attempts": 0})
        log("REPAIR", f"queued room {room}" + (" (urgent)" if urgent else ""))

    def step(self):
        ctx = self.ctx

        if ctx.rooms:
            for item in list(self.intake):
                room = self._resolve_room(item)
                if room:
                    self._enqueue(room, item["urgent"])
                    self.intake.remove(item)
                else:
                    item["attempts"] += 1
                    ctx.want_bookings = True
                    if item["attempts"] >= MAX_INTAKE_ATTEMPTS:
                        log("REPAIR", f"WARNING: cannot identify room for booking {item['booking_id']}")
                        self.intake.remove(item)

        # Safety net if a repair.finished event is ever missed.
        if self.active and ctx.now_min is not None and self.started_at is not None \
                and ctx.now_min >= self.started_at + REPAIR_MINUTES + 10:
            log("REPAIR", f"assuming room {self.active} finished (no event received)")
            self.active = None
            self.started_at = None

        if self.active is not None or not self.queue:
            return

        self.queue.sort(key=lambda j: (not j["urgent"], j["since"]))
        job = self.queue[0]
        if ctx.cooling(("repair", job["room"])):
            return

        result = ctx.client.post("/repair", {"room": job["room"]})
        if result.ok:
            self.queue.pop(0)
            self.active = job["room"]
            self.started_at = ctx.now_min
            log("REPAIR", f"started room {job['room']}")
        else:
            ctx.cool(("repair", job["room"]), 3 if result.transient else 10)
            if not result.transient:
                job["attempts"] += 1
                if job["attempts"] >= MAX_REPAIR_ATTEMPTS:
                    log("REPAIR", f"WARNING: dropping room {job['room']} after repeated errors")
                    self.queue.pop(0)


# ===========================================================================
# 10. Guest messages
# ===========================================================================
class MessageManager:
    def __init__(self, ctx, repairs):
        self.ctx = ctx
        self.repairs = repairs
        self.replied = set()
        self.failed = set()
        self.pending = {}          # message_id -> message data awaiting a reply

    def on_message(self, data):
        message_id = str(data.get("message_id", "") or "")
        if not message_id or message_id in self.replied \
                or message_id in self.failed or message_id in self.pending:
            return

        topics = classify_message(message_text(data))
        if "room_problem" in topics:
            self.repairs.request(data, urgent="safety" in topics)

        self.pending[message_id] = data
        self._reply(message_id)

    def _reply(self, message_id):
        ctx = self.ctx
        data = self.pending[message_id]
        topics = classify_message(message_text(data))
        escalate = "refund" in topics or "safety" in topics

        result = ctx.client.post("/reply", {
            "message_id": message_id,
            "text": build_reply(topics),
            "topics": topics,
            "escalate": escalate,
        }, expected=(409,))

        if result.ok:
            outcome = "replied"
        elif result.status == 409 and result.says("already has a reply"):
            outcome = "already replied"
        elif not result.transient:
            self.failed.add(message_id)         # permanent error: never retry
            self.pending.pop(message_id, None)
            log("MESSAGE", f"{message_id}: reply rejected ({result.status}), giving up")
            return
        else:
            ctx.cool(("reply", message_id), 3)
            return

        self.replied.add(message_id)
        self.pending.pop(message_id, None)
        log("MESSAGE", f"{message_id} {outcome} topics={topics} escalate={escalate}")

    def step(self):
        for message_id in list(self.pending):
            if not self.ctx.cooling(("reply", message_id)):
                self._reply(message_id)


# ===========================================================================
# 11. Scheduler
# ===========================================================================
class Runner:
    def __init__(self, client, clock=time.monotonic):
        self.ctx = Ctx(client, clock)
        self.client = client
        self.poller = EventPoller(client)
        self.bookings = BookingCache(self.ctx)
        self.arrivals = ArrivalManager(self.ctx)
        self.safety = SafetyManager(self.ctx)
        self.cleaning = CleaningManager(self.ctx)
        self.repairs = RepairManager(self.ctx)
        self.messages = MessageManager(self.ctx, self.repairs)
        self.cleaning.repair_room = self.repairs.active_room
        self.ctx.fetch_booking = self.bookings.fetch_one
        self.final_status = None

    # ---- events ----
    def handle_event(self, event):
        kind = str(event.get("type", "")).lower()
        data = event.get("data")
        if not isinstance(data, dict):
            data = event.get("payload") if isinstance(event.get("payload"), dict) else {}
        booking_id = str(data.get("booking_id", "") or "")

        if kind == "booking.created":
            self.bookings.merge(data)
            log("EVENT", f"booking created {booking_id}")
        elif kind == "booking.changed":
            self.bookings.merge(data)
            self.arrivals.on_changed(booking_id)
            log("EVENT", f"booking changed {booking_id}")
        elif kind == "booking.cancelled":
            self.ctx.cancelled.add(booking_id)
            self.arrivals.on_cancelled(booking_id)
            log("EVENT", f"booking cancelled {booking_id}")
        elif kind == "guest.arrived":
            self.arrivals.on_arrived(booking_id)
            log("EVENT", f"guest arrived {booking_id}")
        elif kind == "guest.checked_out":
            log("EVENT", f"checked out room {data.get('room')}")
        elif kind == "message.received":
            self.messages.on_message(data)
        elif kind == "cleaning.finished":
            self.cleaning.on_finished(data.get("room"))
            log("EVENT", f"cleaning finished room {data.get('room')}")
        elif kind == "repair.finished":
            self.repairs.on_finished(data.get("room"))
        elif "notice" in kind:
            text = message_text(data) or json.dumps(data)
            self.safety.on_notice(str(event.get("event_id", text)), text)
        else:
            log("EVENT", f"unhandled {kind}: {json.dumps(data)[:200]}")

    # ---- one scheduler pass ----
    def tick(self):
        """Returns False once the hotel day has finished."""
        ctx = self.ctx

        status = self.client.get("/status")
        if status.ok and isinstance(status.data, dict):
            body = status.data
            if "finished" not in body and isinstance(body.get("data"), dict):
                body = body["data"]
            if body.get("finished") is True:
                self.final_status = body
                return False
            minutes = parse_clock(body.get("hotel_time", ""))
            if minutes is not None:
                ctx.now_min = minutes
                HOTEL_TIME["now"] = minutes

        for event in self.poller.poll():
            try:
                self.handle_event(event)
            except Exception as error:      # one bad event must not stop the day
                log("ERROR", f"event {event.get('event_id')}: {type(error).__name__}: {error}")

        self.bookings.maybe_refresh()

        rooms = self.client.get("/rooms")
        if rooms.ok:
            ctx.rooms = [r for r in get_items(rooms.data, "rooms") if isinstance(r, dict)]

        self.messages.step()
        if ctx.rooms:
            self.safety.step()
            self.arrivals.step()
            self.cleaning.step()
        self.repairs.step()
        return True

    def run(self):
        log("START", "Azzurro hotel automation running (Ctrl+C to stop)")
        last = time.monotonic()
        ticks = 0
        while True:
            now = time.monotonic()
            if now - last > 20:
                log("STALL", f"program was blocked for {now - last:.0f}s - do not click inside "
                             "this terminal window while it runs")
            last = now
            ticks += 1
            if ticks % 40 == 0:
                log("HEARTBEAT", f"tick {ticks} cursor={self.poller.cursor} "
                                 f"pending_arrivals={len(self.arrivals.pending)} "
                                 f"requests={self.client.request_count}")
            try:
                if not self.tick():
                    log("DONE", "hotel day finished")
                    print(json.dumps(self.final_status, indent=2))
                    log("DONE", f"{self.client.request_count} API requests made")
                    return 0
            except KeyboardInterrupt:
                log("STOP", "stopped by user")
                return 0
            except Exception as error:
                log("ERROR", f"{type(error).__name__}: {error}")
            try:
                self.client.sleep(POLL_SECONDS)
            except KeyboardInterrupt:
                log("STOP", "stopped by user")
                return 0


def main():
    api_key = os.getenv("HOTEL_API_KEY")
    if not api_key:
        sys.exit("ERROR: HOTEL_API_KEY is not set.")
    return Runner(ApiClient(api_key)).run()


if __name__ == "__main__":
    sys.exit(main())