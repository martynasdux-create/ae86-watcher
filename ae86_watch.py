#!/usr/bin/env python3
"""
AE86 Watcher
============
Checks Kleinanzeigen, mobile.de, Marktplaats and 2dehands for Toyota Corolla AE86
(Corolla GT / GT-S / Levin / Sprinter Trueno, first registered 1983-1987) - complete
cars, project cars and shells, in every category - and sends each NEW match to your
phone with a photo and a link.

    python ae86_watch.py --loop 15        check every 15 minutes (leave it running)
    python ae86_watch.py                  check once (used by the GitHub schedule)
    python ae86_watch.py --dry-run        check once, print what would be sent
    python ae86_watch.py --test-notification

Setup steps are in README.md.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import random
import re
import sys
import time
from dataclasses import dataclass, field
from datetime import datetime, timezone
from html import escape, unescape
from pathlib import Path
from urllib.parse import quote, urlencode, urljoin

import requests
from bs4 import BeautifulSoup

try:  # browser-like connection fingerprint: far fewer blocks from Kleinanzeigen / mobile.de
    from curl_cffi import requests as cffi_requests
except ImportError:  # still works without it, just gets blocked more easily
    cffi_requests = None

try:
    from PIL import Image
except ImportError:
    Image = None


def load_settings_file() -> None:
    """Read KEY=value lines from settings.env next to this script (real env vars win)."""
    path = Path(__file__).with_name("settings.env")
    if not path.exists():
        return
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        key, value = line.split("=", 1)
        value = value.strip().strip('"').strip("'")
        if value:
            os.environ.setdefault(key.strip(), value)


load_settings_file()


# ═════════════════════════════════ SETTINGS ═════════════════════════════════
YEAR_MIN, YEAR_MAX = 1983, 1987

# Which kinds of listings to send you:
#   "car"     complete car (running, rusty, project - anything that is still a whole car)
#   "shell"   body shell, rolling chassis, stripped project, parts car
#   "part"    single parts (wheels, lights, panels, engines ...)
#   "unknown" the text doesn't say, e.g. "Corolla AE86 Teile" in a parts category that
#             really shows two shells - you get it so a shell is never missed
NOTIFY_TYPES = {"car", "shell", "unknown"}          # no "part": single parts are skipped

MAX_PRICE_EUR = 12000            # skip ads asking more than this. With no price on the ad,
                                 # the title and text are searched for one ("Vraagprijs 14.500")
KEEP_ADS_WITHOUT_PRICE = True    # ads that state no price anywhere ("Bieden", "VB") are still sent
SILENT_NOTIFICATIONS = True      # True = notifications just appear, no sound or vibration
PART_PRICE_BELOW = 300           # outside the cars category, ads cheaper than this are parts
                                 # (unless the text says shell / Karosse / project)
SUSPICIOUS_PRICE_EUR = 5000      # a "restored / rust-free" car below this gets a scam warning
INCLUDE_AE85 = False             # AE85 (1.3 l) has the identical body; True = include it
MIN_PHOTOS = 1                   # ads with fewer photos are skipped
NEW_SELLER_DAYS = 60             # seller account younger than this gets a warning
MAX_NOTIFICATIONS_PER_RUN = 20   # anything beyond this is sent on the next run
MAX_DETAIL_PAGES_PER_SITE = 40   # ad pages opened per site per run (be polite)
FIRST_RUN_PAGES = 3              # result pages per search on the very first run
PAGES_PER_RUN = 1                # afterwards (results are sorted newest first)
RUN_TIME_LIMIT_MIN = 12          # a check stops after this long and saves; the rest comes next run

KLEINANZEIGEN_SEARCHES = ["ae86", "ae 86", "corolla gt", "corolla levin", "trueno",
                          "hachiroku", "corolla coupe"]
MARKTPLAATS_SEARCHES = ["ae86", "ae 86", "corolla gt", "corolla levin", "trueno",
                        "corolla coupe"]          # also used for 2dehands.be
MOBILE_DE_MAKE_ID = "24100"      # Toyota. mobile.de has no keyword search, so the watcher
                                 # reads every Toyota first registered 1983-1987 and
                                 # picks the AE86s out by title and description.
# ════════════════════════════════════════════════════════════════════════════

STATE_FILE = Path(os.environ.get("AE86_STATE_FILE") or Path(__file__).with_name("seen.json"))
ALL_SITES = ["kleinanzeigen", "mobile.de", "marktplaats", "2dehands"]
SITE_DISPLAY = {"kleinanzeigen": "Kleinanzeigen", "mobile.de": "mobile.de",
                "marktplaats": "Marktplaats", "2dehands": "2dehands"}
KIND_LABEL = {"car": "Complete car", "shell": "Project / shell / body",
              "part": "Parts", "unknown": "Car or shell? The ad doesn't say - check the photos"}

if hasattr(sys.stdout, "reconfigure"):          # Windows consoles choke on some characters
    sys.stdout.reconfigure(errors="replace")


def log(msg: str) -> None:
    print(f"[{datetime.now():%Y-%m-%d %H:%M:%S}] {msg}", flush=True)


# ───────────────────────────────── listings ─────────────────────────────────
@dataclass
class Listing:
    site: str
    id: str
    url: str
    title: str
    description: str = ""
    price: str = ""
    price_eur: float | None = None
    location: str = ""
    year: int | None = None          # from the site's own data (first registration)
    category: str = ""               # "car" / "toy" when the site's category says so
    photos: list[str] = field(default_factory=list)
    photo_count: int | None = None
    seller_since_days: int | None = None
    reserved: bool = False

    @property
    def key(self) -> str:
        return f"{self.site}:{self.id}"


# ──────────────────────────────── text matching ─────────────────────────────
def norm(text: str | None) -> str:
    text = unescape(text or "").lower()
    text = re.sub(r"[‐-―−]", "-", text)
    return re.sub(r"\s+", " ", text).strip()


def words(*alternatives: str) -> re.Pattern:
    return re.compile(r"\b(?:" + "|".join(alternatives) + r")\b")


_CODE = r"8[56]" if INCLUDE_AE85 else r"86"
RE_STRONG = re.compile(r"\bae\s?[-_.]?\s?" + _CODE + r"\b|\bhachi[\s-]?roku\b")
RE_LEVIN_TRUENO = words("levin", "trueno")
RE_TOYOTA_CONTEXT = words("toyota", "corolla", "sprinter", r"ae\s?-?\d\d")
RE_COROLLA_GT = re.compile(r"\bcorolla\s+(?:1[.,]6\s*|1600\s*)?gt(?:[\s-]?s)?\b(?![\s-]?i\b)")
RE_COROLLA_WEAK = re.compile(
    r"\bcorolla\b.{0,40}?\b(?:coup[eé]|liftback|twin\s?cam|e8\d?)\b|\btoyota sprinter\b")
RE_COROLLA = words("corolla")
# Things only the rear-wheel-drive coupe/liftback has (or that sellers mention for it)
RE_AE86_HINTS = words("heckantrieb", "hinterradantrieb", "rwd", "achterwielaandrijving",
                      r"4a-?ge", r"twin ?cam", "16v", "klappscheinwerfer", "schlafaugen",
                      r"pop-?ups?", "klapkoplampen", r"coup[eé]", "liftback", "t50", "drift")

RE_MODERN_86 = re.compile(r"\b(?:gt|gr)\s?-?\s?86\b|\bbrz\b|\bzn[68]\b|\bfr-?s\b|\bscion\b|\btoyota 86\b")
_other = [r"ae8[0-4]", r"ae8[7-9]", r"ae9\d", r"ae1[01]\d", r"ee9\d", r"ee1[01]\d", r"ke7\d",
          r"te7\d", r"ce8\d", r"ce9\d", r"ce1[01]\d", r"aw1\d", r"zzw\d\d"]
if not INCLUDE_AE85:
    _other.append(r"ae85")
RE_OTHER_CHASSIS = words(*_other)
RE_WEAK_CONFLICT = words("compact", "fx", r"fx-?16", "gti", "gt-i", "limousine", "limo", "kombi",
                         "sedan", "stufenheck", "diesel", "hybrid", "verso", "touring",
                         r"e9\d?", r"e1[0-2]\d?", "d-4d", r"vvt-?i", "auris")

RE_WANTED = re.compile(
    r"^\W*(?:suche|ich suche|wir suchen|gesuch|wtb|looking for|gezocht|ik zoek|zoek|zoeken|"
    r"wanted|ankauf|kaufe|we buy|wij kopen|inkoop)\b|\b(?:gesucht|gezocht|wanted|ankauf|gesuch)\b")

RE_TOY = re.compile(
    r"\b1\s?[:/]\s?(?:8|10|12|14|16|18|24|25|28|32|43|64|87)\b|\b(?:"
    r"modell?autos?|modellbau|modelauto'?s?|miniatuur|schaalmodel|diecast|die-cast|hot ?wheels|"
    r"matchbox|tamiya|kyosho|tomica|aoshima|fujimi|revell|hasegawa|bburago|burago|maisto|"
    r"minichamps|autoart|mini ?gt|inno ?64|tarmac works|jada|welly|majorette|lego|rc|"
    r"ferngesteuert|spielzeug|speelgoed|poster|aufkleber|stickers?|decals?|t-?shirt|shirt|"
    r"hoodie|pullover|tasse|mok|keychain|schl[üu]sselanh[äa]nger|sleutelhanger|manga|anime|"
    r"figur|figuren|figuur|plakat|blechschild|puzzle|bausatz|bouwpakket|playstation|ps[2-5]|"
    r"xbox|nintendo|gran turismo|forza|dvd|blu-?ray|prospekt|brochure|folder|katalog|"
    r"catalogus|werkstatthandbuch|reparaturanleitung|handbuch|duftbaum|"
    r"lufterfrischer|slotcar|carrera)\b")

RE_PART = words(
    # German
    "scheinwerfer", r"r[üu]ckleuchten?", r"r[üu]cklichter?", "blinker", "felgen?", "reifen",
    r"r[äa]der", "radkappen?", r"motorhauben?", "haube", r"kotfl[üu]gel", r"sto[ßs]stangen?",
    "spoiler", "frontlippe", "lippe", r"t[üu]re? (?:links|rechts|vorne?|hinten)", "spiegel",
    "sitze?", "lenkrad", "getriebe", "differential", "differenzial", "sperre", "lsd",
    "hinterachse", "achse", "auspuff", r"kr[üu]mmer", "fahrwerk", "gewindefahrwerk", "federn",
    r"sto[ßs]d[äa]mpfer", "bremsen?", r"bremss[äa]ttel", r"k[üu]hler", r"k[üu]hlergrill",
    "grill", "tacho", "armaturenbrett", "emblem", "schriftzug", "heckklappe",
    "kofferraumdeckel", "scheiben?", "windschutzscheibe", "verteiler", "vergaser",
    "drosselklappen?", r"ansaugbr[üu]cke", "nockenwellen?", "kolben", "zylinderkopf",
    "lichtmaschine", "anlasser", "kupplung", "schwungrad", "kardanwelle", "antriebswellen?",
    "querlenker", "stabi", "stabilisator", "domstrebe", "bodykit", "schweller",
    "verbreiterungen?", "zierleisten?", "dichtungen?", "motor",
    r"steuerger[äa]t", "kabelbaum", "pedale?", "schalthebel", "schaltknauf", "verkleidung",
    "fensterheber", "wischer", "radlager", "kurbelwelle", r"4a-?ge", r"4a-?gze", "t50",
    # Dutch
    "koplampen?", "achterlichten?", "velgen", "banden", "wielen", "motorkap", "spatborden?",
    "bumpers?", r"deur (?:links|rechts|voor|achter)", "spiegels?", "stoelen?", "stuur",
    "versnellingsbak", "uitlaat", "schokdempers?", "remklauwen?", "remmen", "radiateur",
    "embleem", "achterklep", "carburateur", "schroefset", "stabilisatorstang",
    "stabilisatiestang", "dorpels?", "grille",
    # English
    "headlights?", "taillights?", "wheels", "rims", "hood", "bonnet", "fenders?",
    r"door (?:left|right|front|rear)", "mirrors?", "seats?", "steering wheel", "gearbox",
    "transmission", "diff", "exhaust", "coilovers?", "suspension", "brakes?", "radiator",
    "tailgate", "swaybar", "intake", "manifold", "engine")

# "Teile" / "onderdelen" / "parts" alone says nothing: sellers list whole shells that way
# (e.g. "Corolla AE86 Teile" showing two body shells), so those go to the photos.
RE_GENERIC_PARTS = words("teile", "ersatzteile", "autoteile", "onderdelen", "parts",
                         "konvolut", "teilepaket", "sammlung", "lot")

RE_SHELL = words(
    "karossen?", "rohkarossen?", "karosserien?", "rohbau", "projekt", "projektauto",
    "projektfahrzeug", "restaurationsobjekt", "restaurierungsobjekt", "restaurationsprojekt",
    r"restaurations?fahrzeug", "scheunenfund", r"teiletr[äa]ger", "teilespender",
    "schlachtfest", "ausschlachten", "schlachten", r"schrauber(?:auto|fahrzeug|projekt)?",
    r"bastler(?:fahrzeug|auto)?", "unfallwagen", "unfallfahrzeug", "motorschaden",
    "ohne motor", "ohne papiere", "ohne brief", "rolling chassis", r"body ?shell", "shell",
    "chassis", r"barn ?find", "project", "project car", "parts car", "casco",
    "kale carrosserie", "carrosserie", r"restauratie(?:project|object)?", r"project(?:auto)?",
    "schuurvondst", "opknapper", "voor onderdelen", "sloopauto", "donorauto", "donor",
    "restoration", "resto")

RE_CAR = words(       # words that suggest a whole car (stops "part" guesses, when unsure we send)
    r"t[üu]v", r"h-?kennzeichen", "oldtimer", "youngtimer", "fahrbereit", "zugelassen",
    "angemeldet", "abgemeldet", "km", "kilometer", "erstzulassung", "ez", "baujahr", "bj",
    "apk", "kenteken", "rijklaar", r"km-?stand", "kilometerstand", r"coup[eé]", "liftback",
    "hatchback", "fahrzeug", "pkw", "bouwjaar", r"komplett(?:es)? (?:auto|fahrzeug)",
    "als ganzes", "im ganzen", "complete car", "in zijn geheel")

# Paperwork / road-legal words: in a description these mean a whole car is being sold
RE_CAR_PAPERS = words(
    r"t[üu]v", r"h-?kennzeichen", "fahrbereit", "zugelassen", "angemeldet", "abgemeldet",
    "erstzulassung", "baujahr", "apk", "kenteken", "kentekenbewijs", "rijklaar", "papiere",
    "fahrzeugbrief", r"kfz-?brief", "zulassungsbescheinigung", r"fahrgestell(?:nummer)?",
    r"komplett(?:es)? (?:auto|fahrzeug)", "als ganzes", "im ganzen", "complete car",
    "in zijn geheel")

# Pickup only: typical for big things (cars, shells), rare for small parts
RE_PICKUP = re.compile(r"nur (?:an )?(?:selbst)?abholung|nur abholen|kein versand|"
                       r"alleen ophalen|ophalen only|niet verzenden|pickup only|collection only")

RE_GOOD_CONDITION = words(
    "restauriert", "vollrestauriert", r"top ?-?zustand", "neuwertig", "rostfrei", "kein rost",
    "keinerlei rost", r"perfekte[rn]? zustand", "sammlerzustand", "garagenfahrzeug",
    "gerestaureerd", "roestvrij", "geen roest", "nieuwstaat", "concours", "rust free",
    "fully restored", "no rust")

RE_SCAM = re.compile("|".join([
    r"(?:bin|befinde mich|wohne|lebe|arbeite) (?:\w+ ){0,3}im ausland",
    r"nur (?:per |[üu]ber |via )?e-?mail", r"western union", r"moneygram", r"treuhand",
    r"\bkaution\b", r"\banzahlung", r"paypal (?:freunde|friends)", r"in het buitenland",
    r"alleen (?:via |per )?e-?mail", r"\baanbetaling", r"\bdeposit\b", r"\bliving abroad\b",
    r"[\w.+-]+@(?:gmail|googlemail|yahoo|hotmail|outlook|live|gmx|web|icloud)\.[a-z]{2,3}\b",
    r"nur (?:per |[üu]ber |via )?whats ?app", r"alleen (?:via |per )?whats ?app",
    r"kostenlose? (?:lieferung|zustellung)", r"lieferung (?:ist )?(?:inklusive|kostenlos)",
    r"free delivery", r"gratis (?:bezorgd|bezorging|levering)",
    r"\+(?:44|34|39|33|351|48|40|7|234|233|90|1)[\s\d]{7,}",       # foreign phone number
]))

RE_YEAR_CONTEXT = re.compile(
    r"(?:\bez\b|erstzulassung|baujahr|\bbj\.?|bouwjaar|first registration|registered|"
    r"model ?year|modelljahr)\s*:?\s*(?:\d{1,2}\s*[./-]\s*)?((?:19[5-9]|20[0-3])\d)")


def year_in_text(text: str) -> int | None:
    m = RE_YEAR_CONTEXT.search(norm(text))
    return int(m.group(1)) if m else None


def in_range(year: int | None) -> bool:
    return year is not None and YEAR_MIN <= year <= YEAR_MAX


def evaluate(l: Listing) -> tuple[bool, str, str]:
    """Is this an AE86 listing?  Returns (ok, reason, strength)."""
    t = norm(l.title)
    full = t + " \n " + norm(l.description)

    if RE_WANTED.search(t):
        return False, "wanted ad", ""
    if l.category == "toy" or RE_TOY.search(t):
        return False, "model car / merchandise", ""

    strong_title = bool(RE_STRONG.search(t))
    if RE_STRONG.search(full):
        strength = "strong"
    elif RE_LEVIN_TRUENO.search(full) and RE_TOYOTA_CONTEXT.search(full):
        strength = "medium"
    elif RE_COROLLA_GT.search(full):
        strength = "medium"
    elif RE_COROLLA_WEAK.search(full) or (RE_COROLLA.search(full) and RE_AE86_HINTS.search(full)):
        strength = "weak"              # e.g. "Toyota Corolla 1985, Heckantrieb, 4A-GE"
    else:
        return False, "no AE86 keyword", ""

    if RE_MODERN_86.search(t) and not strong_title:
        return False, "modern GT86 / GR86 / BRZ", strength
    if strength != "strong":
        # with a confirmed 1983-87 year, a mention like "AE92 engine fitted" in the text is fine
        scope = t if in_range(l.year) else full
        if RE_OTHER_CHASSIS.search(scope):
            return False, "different Corolla generation", strength
        if RE_MODERN_86.search(scope):
            return False, "modern GT86 / GR86 / BRZ", strength
        if RE_WEAK_CONFLICT.search(t):
            return False, "different Corolla model", strength

    year = l.year
    if year is not None and not in_range(year):
        return False, f"year {year} is outside {YEAR_MIN}-{YEAR_MAX}", strength
    if year is None and strength != "strong":
        text_year = year_in_text(full)
        if text_year is not None and not in_range(text_year):
            return False, f"year {text_year} is outside {YEAR_MIN}-{YEAR_MAX}", strength
        year = text_year
    if strength == "weak" and year is None:
        return False, "generic Corolla without a 1983-1987 year", strength
    return True, "match", strength


def looks_like_part(title: str) -> bool:
    t = norm(title)
    return bool(RE_PART.search(t)) and not RE_SHELL.search(t) and not RE_CAR.search(t)


def classify(l: Listing) -> str:
    """car / shell / part / unknown - when the text leaves it open, 'unknown' (= gets sent)."""
    t, d = norm(l.title), norm(l.description)
    if RE_SHELL.search(t):
        return "shell"
    if l.category == "car":                                  # listed in the cars category
        return "shell" if RE_SHELL.search(d) else "car"
    if RE_PART.search(t) and not RE_CAR.search(t):           # "AE86 Scheinwerfer links"
        return "part"
    if RE_SHELL.search(d):                                   # "Teile" ad: "zwei Karossen ..."
        return "shell"
    if l.price_eur and 0 < l.price_eur < PART_PRICE_BELOW:   # nobody sells a shell for 80 EUR
        return "part"
    if l.year is not None or RE_CAR_PAPERS.search(t + " " + d):
        return "car"
    if RE_PART.search(d) and not RE_CAR.search(d) and not RE_PICKUP.search(d):
        return "part"                                        # description is a list of parts
    if RE_CAR.search(t) and not RE_GENERIC_PARTS.search(t):
        return "car"
    if RE_CAR.search(d) and not RE_PART.search(d) and not RE_GENERIC_PARTS.search(t):
        return "car"                                         # "Coupe, 145.000 km"
    return "unknown"


def too_expensive(l: Listing) -> bool:
    return bool(MAX_PRICE_EUR and l.price_eur and l.price_eur > MAX_PRICE_EUR)


def prefilter(l: Listing) -> str:
    """Quick decision from the search-result card: 'detail' (open the ad) or 'reject:<why>'."""
    t = norm(l.title)
    if l.site == "mobile.de" and not re.search(
            r"corolla|sprinter|levin|trueno|ae\s?8|hachi|andere|other|\bgt", t):
        return "reject:other Toyota model"
    if too_expensive(l):
        return f"reject:price over {MAX_PRICE_EUR} EUR"
    ok, reason, _ = evaluate(l)
    if not ok and reason != "no AE86 keyword":       # the keyword may be in the full text
        return "reject:" + reason
    if "part" not in NOTIFY_TYPES and l.year is None and looks_like_part(l.title):
        return "reject:parts listing"
    return "detail"


def parse_price(text: str) -> float | None:
    m = re.search(r"(\d{1,3}(?:[.\s]\d{3})+|\d+)(?:,\d{1,2})?\s*(?:€|eur)", (text or "").lower())
    if not m:
        m = re.search(r"€\s*(\d{1,3}(?:[.\s]\d{3})+|\d+)", text or "")
    if not m:
        return None
    return float(re.sub(r"[.\s]", "", m.group(1)))


_AMOUNT = r"(\d{1,3}(?:[. ]\d{3})+|\d{3,6})(?!\d|[. ]\d{3}\b)"
# "Preis: 9.500", "Vraagprijs 14500", "VB 8000" - but not "Neupreis" / "nieuwprijs" / "new price"
RE_PRICE_WORD = re.compile(
    r"(?<!neu )(?<!new )(?<!nieuw )\b(?:vraagprijs|prijs|preis|festpreis|verkaufspreis|kaufpreis|"
    r"price|asking|prix|vb|verhandlungsbasis)\b\s*[:=]?\s*(?:€|eur(?:o)?\b)?\s*" + _AMOUNT, re.I)
# "AE86 Trueno 8.500€" / "€ 8500" in the title
RE_EURO_AMOUNT = re.compile(r"(?:€|\beur(?:o)?\b)\s*" + _AMOUNT + r"|\b" + _AMOUNT +
                            r"(?:,-|,00)?\s*(?:€|eur(?:o)?\b)", re.I)


def price_from_text(title: str, description: str) -> float | None:
    """A price written in the title or text, for ads without one in the price field."""
    def amount(s: str) -> float:
        return float(re.sub(r"[.\s]", "", s))
    for m in RE_EURO_AMOUNT.finditer(title or ""):
        raw = m.group(1) or m.group(2)
        v = amount(raw)
        if m.group(2) and re.fullmatch(r"19[5-9]\d|20[0-3]\d", raw):   # "1985 Euro" is a year
            continue
        if v >= 50:
            return v
    for text in (title or "", description or ""):
        m = RE_PRICE_WORD.search(text)
        if m and amount(m.group(1)) >= 50:
            return amount(m.group(1))
    return None


def fill_price_from_text(l: Listing) -> None:
    if l.price_eur is not None:
        return
    v = price_from_text(l.title, l.description)
    if v is not None:
        l.price_eur = v
        shown = f"€ {v:,.0f}".replace(",", ".")
        l.price = f"{l.price} - text says {shown}" if l.price else f"{shown} (from the ad text)"


def scam_warnings(l: Listing, kind: str) -> list[str]:
    out = []
    text = norm(l.title) + " \n " + norm(l.description)
    good = RE_GOOD_CONDITION.search(text)
    if (kind == "car" and good and l.price_eur and 0 < l.price_eur < SUSPICIOUS_PRICE_EUR
            and not RE_SHELL.search(text)):
        out.append(f'Says "{good.group(0)}" but asks only {l.price} - a common fake-ad pattern')
    m = RE_SCAM.search(norm(l.description))
    if m:
        out.append(f'Scam-style phrase in the ad: "{m.group(0).strip()}"')
    if l.seller_since_days is not None and l.seller_since_days < NEW_SELLER_DAYS:
        out.append(f"Seller account is only {l.seller_since_days} days old")
    if l.photo_count is not None and 0 < l.photo_count < 3:
        out.append(f"Only {l.photo_count} photo(s)")
    if l.reserved:
        out.append("Marked as reserved")
    return out


# ───────────────────────────────── fetching ─────────────────────────────────
class Blocked(Exception):
    pass


RE_BLOCK_PAGE = re.compile(
    r"zugriff verweigert|access denied|ip-bereich vor[üu]bergehend gesperrt|px-captcha|"
    r"_incapsula_resource|captcha-delivery\.com|/cdn-cgi/challenge-platform", re.I)
BROWSER_UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
              "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36")


class Fetcher:
    def __init__(self) -> None:
        if cffi_requests is not None:
            self.session = cffi_requests.Session(impersonate="chrome")
        else:
            self.session = requests.Session()
            self.session.headers["User-Agent"] = BROWSER_UA
        self.session.headers.update({"Accept-Language": "de-DE,de;q=0.9,nl;q=0.8,en;q=0.7"})
        self._last: dict[str, float] = {}

    def _pause(self, key: str, low: float, high: float) -> None:
        wait = self._last.get(key, 0) + random.uniform(low, high) - time.time()
        if wait > 0:
            time.sleep(wait)

    def get(self, url: str, site: str, accept: str = "text/html,application/xhtml+xml,*/*;q=0.8"):
        """Returns the response, None for 404/410, raises Blocked when the site refuses."""
        self._pause(site, 1.5, 3.5)
        try:
            r = self.session.get(url, headers={"Accept": accept}, timeout=30)
        finally:
            self._last[site] = time.time()
        if r.status_code in (404, 410):
            return None
        if r.status_code in (401, 403, 429, 503) or RE_BLOCK_PAGE.search(r.text[:6000]):
            raise Blocked(f"{site} refused the request (HTTP {r.status_code})")
        r.raise_for_status()
        return r

    def get_bytes(self, url: str) -> bytes | None:
        self._pause("images", 0.3, 0.8)
        try:
            r = self.session.get(url, headers={"Accept": "image/avif,image/webp,image/*,*/*;q=0.8"},
                                 timeout=30)
            self._last["images"] = time.time()
            if r.status_code == 200 and len(r.content) > 500:
                return r.content
        except Exception as e:  # noqa: BLE001
            log(f"  photo download failed: {e}")
        return None


def json_after(html: str, marker: str):
    """Decode the JSON value that follows `marker` (e.g. 'window.__CONFIG__ =')."""
    i = html.find(marker)
    if i < 0:
        return None
    i = html.find("{", i + len(marker))
    if i < 0:
        return None
    try:
        value, _ = json.JSONDecoder().raw_decode(html, i)
        return value
    except ValueError:
        return None


def days_since(day: int, month: int, year: int) -> int | None:
    try:
        then = datetime(year, month, day, tzinfo=timezone.utc)
    except ValueError:
        return None
    return max(0, (datetime.now(timezone.utc) - then).days)


def unique_by_path(urls: list[str]) -> list[str]:
    seen, out = set(), []
    for u in urls:
        u = unescape(u).strip()
        if u.startswith("//"):
            u = "https:" + u
        base = u.split("?")[0]
        if base not in seen:
            seen.add(base)
            out.append(u)
    return out


# ─────────────────────────────── Kleinanzeigen ──────────────────────────────
KA_BASE = "https://www.kleinanzeigen.de"
RE_KA_IMG = re.compile(r"https://img\.kleinanzeigen\.de/api/v1/prod-ads/images/[^\"'\s<>)\\]+")


def good_title(text: str | None) -> bool:
    """A real ad title - not empty and not just the photo counter ("8") of the card."""
    t = (text or "").strip()
    return len(t) >= 3 and not re.fullmatch(r"[\d\s/+.,|•·-]*", t)


def title_from_url(href: str) -> str:
    """/s-anzeige/toyota-corolla-ae-86/3594211367-223-294 -> 'toyota corolla ae 86'"""
    m = re.search(r"/s-anzeige/([^/?#]+)/\d", href or "")
    return m.group(1).replace("-", " ").strip() if m else ""


def ka_card_title(art, href: str) -> str:
    # one selector at a time: a combined selector returns whichever comes first on the page,
    # which on the current cards is the photo link showing only the photo count
    for sel in ("h2 a", "h2", "h3 a", "h3", ".text-module-begin a", "a.ellipsis",
                "[class*=title] a", "[class*=title]"):
        el = art.select_one(sel)
        if el and good_title(el.get_text(" ", strip=True)):
            return el.get_text(" ", strip=True)
    texts = [a.get_text(" ", strip=True) for a in art.find_all("a", href=re.compile(r"/s-anzeige/"))]
    texts = [t for t in texts if good_title(t)]
    if texts:
        return max(texts, key=len)
    slug = title_from_url(href)
    slug_words = set(slug.split())
    for im in art.find_all("img", alt=True):
        alt = im["alt"].strip()
        if good_title(alt) and slug_words & set(norm(alt).split()):
            return alt
    return slug


def parse_kleinanzeigen_search(html: str) -> list[Listing]:
    soup = BeautifulSoup(html, "html.parser")
    out, seen = [], set()
    for art in soup.find_all(attrs={"data-adid": True}):
        adid = str(art.get("data-adid", "")).strip()
        if not adid.isdigit() or adid in seen:
            continue
        link = art.find("a", href=re.compile(r"/s-anzeige/"))
        href = art.get("data-href") or (link.get("href") if link else "")
        if not href:
            continue
        seen.add(adid)
        title = ka_card_title(art, href)
        desc_el = art.select_one(".aditem-main--middle--description")
        price_el = (art.select_one(".aditem-main--middle--price-shipping--price, .aditem-main--middle--price")
                    or art.select_one("[class*=price]"))
        loc_el = art.select_one(".aditem-main--top--left")
        tags = " ".join(x.get_text(" ", strip=True) for x in
                        art.select(".simpletag, .aditem-main--bottom span, .text-module-end span"))
        m = re.search(r"\bEZ\s*(?:\d{1,2}\s*/\s*)?((?:19|20)\d{2})", tags)
        img = None
        box = art.select_one("[data-imgsrc]")
        if box:
            img = box.get("data-imgsrc")
        if not img:
            for im in art.find_all("img"):
                cand = im.get("src") or ""
                if not cand.startswith("http") and im.get("srcset"):
                    cand = im["srcset"].split()[0]
                if cand.startswith("http"):
                    img = cand
                    break
        counter = art.select_one(".galleryimage--counter")
        count = int(counter.get_text(strip=True)) if counter and counter.get_text(strip=True).isdigit() else None
        price = price_el.get_text(" ", strip=True) if price_el else ""
        out.append(Listing(
            site="kleinanzeigen", id=adid, url=urljoin(KA_BASE, href), title=title,
            description=desc_el.get_text(" ", strip=True) if desc_el else "",
            price=price, price_eur=parse_price(price),
            location=loc_el.get_text(" ", strip=True) if loc_el else "",
            year=int(m.group(1)) if m else None, photos=[img] if img else [], photo_count=count,
            reserved=title.lower().startswith("reserviert")))
    return out


def parse_kleinanzeigen_detail(html: str, l: Listing) -> None:
    soup = BeautifulSoup(html, "html.parser")
    desc = soup.select_one("#viewad-description-text")
    if desc:
        l.description = desc.get_text("\n", strip=True)
    price = soup.select_one("#viewad-price") or soup.select_one("[class*=boxedarticle--price]")
    if price and price.get_text(strip=True):
        l.price = price.get_text(" ", strip=True)
        l.price_eur = parse_price(l.price)
    elif not l.price_eur:
        meta = soup.select_one("meta[itemprop=price]")
        if meta and re.fullmatch(r"\d+(?:\.\d+)?", meta.get("content") or ""):
            l.price_eur = float(meta["content"]) or None
            l.price = f"€ {l.price_eur:,.0f}".replace(",", ".") if l.price_eur else l.price
    loc = soup.select_one("#viewad-locality")
    if loc and loc.get_text(strip=True):
        l.location = loc.get_text(" ", strip=True)
    title_el = soup.select_one("#viewad-title") or soup.select_one("h1")
    if title_el:
        title = title_el.get_text(" ", strip=True)
        if "reserviert" in title.lower():
            l.reserved = True
        title = re.sub(r"^(?:\s*(?:reserviert|gel[öo]scht)\s*[•·|:-]?\s*)+", "", title, flags=re.I)
        if good_title(title):
            l.title = title

    crumbs = norm(" ".join(a.get_text(" ", strip=True) for a in
                           soup.select("#vap-brdcrmb a, .breadcrump-link, .breadcrumb a")))
    if re.search(r"\bautos\b", crumbs) and "autoteile" not in crumbs:
        l.category = "car"
    if re.search(r"modellbau|spielzeug|b[üu]cher|film|musik|sammeln", crumbs):
        l.category = "toy"

    details = " ".join(x.get_text(" ", strip=True) for x in soup.select(".addetailslist--detail"))
    m = re.search(r"erstzulassung\w*\s*:?\s*(?:[a-zäöü]+\s+|\d{1,2}\s*[/.]\s*)?((?:19|20)\d{2})",
                  details, re.I)
    if m and l.year is None:
        l.year = int(m.group(1))

    imgs = []
    for im in soup.select(".galleryimage-element img, #viewad-image, .galleryimage-element [data-imgsrc]"):
        for attr in ("src", "data-src", "data-imgsrc"):
            v = im.get(attr) or ""
            if RE_KA_IMG.match(v):
                imgs.append(v)
    if not imgs:
        og = soup.find("meta", property="og:image")
        if og and og.get("content"):
            imgs.append(og["content"])
        cut = html.find('id="viewad-description')
        imgs += RE_KA_IMG.findall(html[:cut] if cut > 0 else html)
    imgs = unique_by_path(imgs)
    if imgs:
        l.photos = imgs
        l.photo_count = len(imgs)
    elif l.photos:
        l.photo_count = l.photo_count or len(l.photos)
    else:
        l.photo_count = 0

    m = re.search(r"Aktiv seit\s*(\d{2})\.(\d{2})\.(\d{4})", html)
    if m:
        l.seller_since_days = days_since(int(m.group(1)), int(m.group(2)), int(m.group(3)))


class Kleinanzeigen:
    name = "kleinanzeigen"
    queries = KLEINANZEIGEN_SEARCHES
    full_page = 20

    def search(self, f: Fetcher, query: str, page: int) -> list[Listing]:
        slug = quote(re.sub(r"\s+", "-", query.strip().lower()))
        seite = f"seite:{page}/" if page > 1 else ""
        form = urlencode({"keywords": query, "categoryId": "", "locationStr": "", "locationId": "",
                          "radius": 0, "sortingField": "SORTING_DATE", "adType": "",
                          "posterType": "", "pageNum": page, "action": "find",
                          "maxPrice": "", "minPrice": ""})
        for url in (f"{KA_BASE}/s-sortierung:neuste/{seite}{slug}/k0",
                    f"{KA_BASE}/s-suchanfrage.html?{form}"):
            r = f.get(url, self.name)
            if r is None:
                continue
            items = parse_kleinanzeigen_search(r.text)
            if items:
                return items
        return []

    def details(self, f: Fetcher, l: Listing) -> bool:
        r = f.get(l.url, self.name)
        if r is None:
            return False
        parse_kleinanzeigen_detail(r.text, l)
        return True


# ───────────────────────────── Marktplaats / 2dehands ───────────────────────
RE_MP_IMG = re.compile(
    r"(?:https:)?//images\.(?:marktplaats\.com|2dehands\.com|2ememain\.com)"
    r"/api/v1/listing-[a-z0-9-]+/images/[^\"'\s<>\\]+")
MP_PRICE_TYPES = {"SEE_DESCRIPTION": "See description", "NOTK": "Make an offer",
                  "FAST_BID": "Bidding", "RESERVED": "Reserved", "FREE": "Free",
                  "EXCHANGE": "Swap", "ON_REQUEST": "On request"}


def mp_price(info: dict) -> tuple[str, float | None]:
    cents, ptype = info.get("priceCents"), info.get("priceType") or ""
    eur = cents / 100 if isinstance(cents, (int, float)) and cents > 0 else None
    amount = f"€ {eur:,.0f}".replace(",", ".") if eur else ""
    if ptype == "FIXED" and amount:
        return amount, eur
    if ptype == "MIN_BID" and amount:                # "Bieden vanaf" counts for the price limit
        return f"Bids from {amount}", eur
    return MP_PRICE_TYPES.get(ptype, amount or ptype.title()), None


def parse_mp_listing(x: dict, site: str, base: str) -> Listing | None:
    item_id = str(x.get("itemId") or "")
    if not item_id:
        return None
    vip = x.get("vipUrl") or ""
    price, eur = mp_price(x.get("priceInfo") or {})
    loc = x.get("location") or {}
    photos = []
    for p in x.get("pictures") or []:
        u = p.get("extraExtraLargeUrl") or p.get("largeUrl") or p.get("mediumUrl") or p.get("url")
        if u:
            photos.append(u)
    photos += [u for u in (x.get("imageUrls") or []) if isinstance(u, str)]
    year = None
    for a in (x.get("attributes") or []) + (x.get("extendedAttributes") or []):
        if str(a.get("key", "")).lower() in ("constructionyear", "year", "bouwjaar"):
            m = re.search(r"(19|20)\d{2}", str(a.get("value", "")))
            if m:
                year = int(m.group(0))
    category = ""
    if re.match(r"/v/auto-?s/", vip):
        category = "car"
    elif re.search(r"/v/(?:hobby-en-vrije-tijd|verzamelen|speelgoed|boeken|kinderen-en-baby|"
                   r"kleding|cd-s-en-dvd|games)", vip) or "modelauto" in vip:
        category = "toy"
    photos = unique_by_path(photos)
    return Listing(
        site=site, id=item_id, url=urljoin(base, vip) if vip else f"{base}/v/{item_id}",
        title=x.get("title") or "", description=x.get("description") or
        x.get("categorySpecificDescription") or "", price=price, price_eur=eur,
        location=", ".join(v for v in (loc.get("cityName"), loc.get("countryAbbreviation")) if v),
        year=year, category=category, photos=photos,
        reserved=(x.get("priceInfo") or {}).get("priceType") == "RESERVED")


def parse_mp_detail(html: str, l: Listing) -> None:
    soup = BeautifulSoup(html, "html.parser")
    config = json_after(html, "window.__CONFIG__")
    listing = config.get("listing") if isinstance(config, dict) else None
    imgs: list[str] = []
    if isinstance(listing, dict):
        if isinstance(listing.get("description"), str) and len(listing["description"]) > len(l.description):
            l.description = BeautifulSoup(listing["description"], "html.parser").get_text("\n", strip=True)
        gallery = listing.get("gallery") or {}
        imgs = RE_MP_IMG.findall(json.dumps(gallery))
    if not imgs:
        og = soup.find("meta", property="og:image")
        if og and og.get("content"):
            imgs.append(og["content"])
        imgs += RE_MP_IMG.findall(html)[:24]
    if len(l.description) < 300:
        og = soup.find("meta", property="og:description")
        if og and og.get("content") and len(og["content"]) > len(l.description):
            l.description = og["content"]
    imgs = unique_by_path(imgs)
    if imgs:
        l.photos = imgs
    l.photo_count = len(l.photos)
    m = re.search(r"(\d+)\s+(dag|dagen|week|weken|maand|maanden|jaar)\s+actief op\s+(?:marktplaats|2dehands)",
                  soup.get_text(" ", strip=True), re.I)
    if m:
        n, unit = int(m.group(1)), m.group(2).lower()
        l.seller_since_days = n * {"dag": 1, "dagen": 1, "week": 7, "weken": 7,
                                   "maand": 30, "maanden": 30, "jaar": 365}[unit]


class Marktplaats:
    queries = MARKTPLAATS_SEARCHES
    full_page = 30

    def __init__(self, name: str = "marktplaats", base: str = "https://www.marktplaats.nl"):
        self.name, self.base = name, base

    def search(self, f: Fetcher, query: str, page: int) -> list[Listing]:
        params = {"query": query, "limit": 30, "offset": (page - 1) * 30, "sortBy": "SORT_INDEX",
                  "sortOrder": "DECREASING", "viewOptions": "list-view"}
        r = f.get(f"{self.base}/lrp/api/search?{urlencode(params)}", self.name,
                  accept="application/json")
        if r is None:
            return []
        data = r.json()
        return [l for l in (parse_mp_listing(x, self.name, self.base)
                            for x in data.get("listings") or []) if l]

    def details(self, f: Fetcher, l: Listing) -> bool:
        r = f.get(l.url, self.name)
        if r is None:
            return False
        parse_mp_detail(r.text, l)
        return True


# ───────────────────────────────── mobile.de ────────────────────────────────
MD_BASE = "https://suchen.mobile.de"
RE_MD_IMG = re.compile(r"(?:https:)?//img\.classistatic\.de/api/v1/mo-prod/images/[^\"'\s?\\<>]+")


def _walk_ads(obj):
    if isinstance(obj, dict):
        if "id" in obj and ("relativeUrl" in obj or ("title" in obj and ("price" in obj or "attr" in obj))):
            yield obj
            return
        for v in obj.values():
            yield from _walk_ads(v)
    elif isinstance(obj, list):
        for v in obj:
            yield from _walk_ads(v)


def mobile_item_to_listing(d: dict) -> Listing | None:
    ad_id = str(d.get("id") or "").strip()
    if not ad_id.isdigit():
        return None
    parts = []
    for k in ("title", "subTitle", "shortTitle", "modelDescription"):
        v = d.get(k)
        if isinstance(v, str) and v.strip() and v.strip() not in " ".join(parts):
            parts.append(v.strip())
    price_text, eur = "", None
    p = d.get("price")
    if isinstance(p, dict):
        amount = p.get("grossAmount") or p.get("amount")
        if isinstance(amount, (int, float)) and amount > 0:
            eur = float(amount)
            price_text = f"{eur:,.0f} €".replace(",", ".")
        elif isinstance(p.get("gross"), str):
            price_text = p["gross"]
            eur = parse_price(price_text)
    attr = d.get("attr") if isinstance(d.get("attr"), dict) else {}
    fr = str(attr.get("fr") or d.get("firstRegistration") or "")
    m = re.search(r"(19|20)\d{2}", fr)
    img = d.get("previewImage")
    if isinstance(img, dict):
        img = img.get("src") or img.get("url")
    loc = ""
    ci = d.get("contactInfo")
    if isinstance(ci, dict):
        loc = str(ci.get("location") or "")
    loc = loc or str(attr.get("z") or "")
    photos = unique_by_path([img]) if isinstance(img, str) and img else []
    n = d.get("numImages")
    return Listing(site="mobile.de", id=ad_id, url=f"{MD_BASE}/fahrzeuge/details.html?id={ad_id}",
                   title=" ".join(parts), price=price_text, price_eur=eur, location=loc,
                   year=int(m.group(0)) if m else None, category="car", photos=photos,
                   photo_count=n if isinstance(n, int) else None)


def parse_mobile_search_json(data) -> list[Listing]:
    out, seen = [], set()
    for d in _walk_ads(data):
        l = mobile_item_to_listing(d)
        if l and l.id not in seen:
            seen.add(l.id)
            out.append(l)
    return out


def parse_mobile_search_html(html: str) -> list[Listing]:
    for marker in ("window.__INITIAL_STATE__", "__INITIAL_STATE__"):
        data = json_after(html, marker)
        if data:
            items = parse_mobile_search_json(data)
            if items:
                return items
    soup = BeautifulSoup(html, "html.parser")
    out, seen = [], set()
    for a in soup.find_all("a", href=re.compile(r"details\.html\?id=\d+")):
        ad_id = re.search(r"id=(\d+)", a["href"]).group(1)
        if ad_id in seen:
            continue
        seen.add(ad_id)
        text = a.get_text(" ", strip=True)
        m = re.search(r"\b(?:EZ|FR)\s*(?:\d{1,2}/)?((?:19|20)\d{2})", text)
        im = a.find("img")
        out.append(Listing(site="mobile.de", id=ad_id,
                           url=f"{MD_BASE}/fahrzeuge/details.html?id={ad_id}", title=text[:160],
                           price=(re.search(r"[\d.]+\s*€", text) or [""])[0],
                           price_eur=parse_price(text), year=int(m.group(1)) if m else None,
                           category="car", photos=[im["src"]] if im and im.get("src", "").startswith("http") else []))
    return out


def parse_mobile_detail(data_or_html, l: Listing) -> None:
    if isinstance(data_or_html, dict):
        ad = data_or_html.get("ad") if isinstance(data_or_html.get("ad"), dict) else data_or_html
        desc = ad.get("htmlDescription") or ad.get("description") or ""
        if desc:
            l.description = BeautifulSoup(desc, "html.parser").get_text("\n", strip=True)
        blob = json.dumps(ad.get("galleryImages") or ad)
    else:
        soup = BeautifulSoup(data_or_html, "html.parser")
        el = soup.select_one('[data-testid*="description"], .description-text, #description')
        if el:
            l.description = el.get_text("\n", strip=True)
        else:
            og = soup.find("meta", property="og:description")
            if og and og.get("content"):
                l.description = og["content"]
        blob = data_or_html
    imgs = [u.split("?")[0] + "?rule=mo-1024w" for u in unique_by_path(RE_MD_IMG.findall(blob))]
    if imgs:
        l.photos = imgs[:30]
    l.photo_count = len(imgs) if imgs else (l.photo_count if l.photo_count is not None else len(l.photos))


class MobileDe:
    name = "mobile.de"
    queries = ["Toyota first registered 1983-1987"]   # one listing feed, filtered locally
    full_page = 20

    @staticmethod
    def search_path(page: int) -> str:
        params = {"isSearchRequest": "true", "s": "Car", "vc": "Car", "ms": MOBILE_DE_MAKE_ID,
                  "fr": f"{YEAR_MIN}:{YEAR_MAX}", "sb": "doc", "od": "down", "pageNumber": page}
        if MAX_PRICE_EUR:
            params["p"] = f":{MAX_PRICE_EUR}"
        return "/fahrzeuge/search.html?" + urlencode(params)

    def search(self, f: Fetcher, query: str, page: int) -> list[Listing]:
        path = self.search_path(page)
        blocked = None
        try:
            r = f.get(f"{MD_BASE}/consumer/api/search/srp?{urlencode({'url': path})}", self.name,
                      accept="application/json")
            if r is not None:
                items = parse_mobile_search_json(r.json())
                if items:
                    return items
        except Blocked as e:
            blocked = e
        except Exception:  # noqa: BLE001 - fall back to the normal web page
            pass
        try:
            r = f.get(MD_BASE + path, self.name)
        except Blocked:
            raise blocked or Blocked("mobile.de refused the request")
        return parse_mobile_search_html(r.text) if r is not None else []

    def details(self, f: Fetcher, l: Listing) -> bool:
        path = f"/fahrzeuge/details.html?id={l.id}"
        try:
            r = f.get(f"{MD_BASE}/consumer/api/search/vip?{urlencode({'url': path})}", self.name,
                      accept="application/json")
            if r is not None:
                parse_mobile_detail(r.json(), l)
                return True
        except Exception:  # noqa: BLE001 - fall back to the normal web page
            pass
        r = f.get(MD_BASE + path, self.name)
        if r is None:
            return False
        parse_mobile_detail(r.text, l)
        return True


def make_sites(names: list[str]):
    factory = {"kleinanzeigen": Kleinanzeigen, "mobile.de": MobileDe,
               "marktplaats": lambda: Marktplaats("marktplaats", "https://www.marktplaats.nl"),
               "2dehands": lambda: Marktplaats("2dehands", "https://www.2dehands.be")}
    return [factory[n]() for n in names]


# ─────────────────────────────── photo checks ───────────────────────────────
def dhash(image_bytes: bytes) -> str | None:
    """64-bit difference hash: the same photo re-used in another ad gives (almost) the same hash."""
    if Image is None:
        return None
    try:
        img = Image.open(io.BytesIO(image_bytes)).convert("L").resize((9, 8), Image.LANCZOS)
    except Exception:  # noqa: BLE001
        return None
    px = list(img.tobytes())
    if max(px) - min(px) < 20:          # blank / placeholder image
        return None
    bits = 0
    for row in range(8):
        for col in range(8):
            bits = (bits << 1) | int(px[row * 9 + col] > px[row * 9 + col + 1])
    return f"{bits:016x}"


def hamming(a: str, b: str) -> int:
    return bin(int(a, 16) ^ int(b, 16)).count("1")


def find_reused_photo(state: dict, h: str, own_key: str) -> str | None:
    for key, info in state.get("hashes", {}).items():
        if key != own_key and hamming(h, info["h"]) <= 4:
            return info.get("url") or key
    return None


RE_TEXT_FINGERPRINT_STRIP = re.compile(r"[^a-z0-9äöüß]+")


def text_fingerprint(description: str) -> str | None:
    """Same ad text in two different ads = cross-posted, or a scammer copying a real ad."""
    d = RE_TEXT_FINGERPRINT_STRIP.sub("", norm(description))
    if len(d) < 80:
        return None
    return hashlib.sha1(d[:400].encode()).hexdigest()[:16]


def find_copied_text(state: dict, fp: str, own_key: str) -> str | None:
    for key, info in state.get("texts", {}).items():
        if key != own_key and info["f"] == fp:
            return info.get("url") or key
    return None


# ─────────────────────────── already sent? (any site) ───────────────────────
def full_text_fingerprint(description: str) -> str | None:
    """Fingerprint of the WHOLE text: cross-posted copies match, two cars from one dealer don't."""
    d = RE_TEXT_FINGERPRINT_STRIP.sub("", norm(description))
    if len(d) < 80:
        return None
    return hashlib.sha1(d.encode()).hexdigest()[:16]


def title_key(title: str) -> str:
    t = re.sub(r"\s+", " ", re.sub(r"[^a-z0-9äöüß]+", " ", norm(title))).strip()
    return t if len(t.replace(" ", "")) >= 8 else ""


def find_already_sent(state: dict, l: Listing, text_fp: str | None, photo_hash: str | None) -> str | None:
    """The same ad was already sent from another site (Marktplaats + 2dehands copies) or under
    an older ad number (deleted and posted again). Returns the link of the earlier one."""
    tk = title_key(l.title)
    for key, info in state.get("sent", {}).items():
        if key == l.key:
            continue
        same_title = tk and info.get("t") == tk and info.get("p", "any") in ("any", l.price_eur)
        same_text = text_fp and info.get("F") == text_fp
        same_photo = photo_hash and info.get("h") and hamming(photo_hash, info["h"]) <= 3
        if same_title or same_text or same_photo:
            return info.get("url") or key
    return None


def remember_sent(state: dict, l: Listing, text_fp: str | None, photo_hash: str | None) -> None:
    state.setdefault("sent", {})[l.key] = {"t": title_key(l.title), "p": l.price_eur,
                                           "F": text_fp, "h": photo_hash, "url": l.url}


# ───────────────────────────────── notifying ────────────────────────────────
@dataclass
class Alert:
    listing: Listing
    kind: str
    strength: str
    warnings: list[str] = field(default_factory=list)
    photo: bytes | None = None
    text_fp: str | None = None
    photo_hash: str | None = None


def build_message(a: Alert) -> tuple[str, str]:
    l = a.listing
    title = f"AE86 on {SITE_DISPLAY.get(l.site, l.site)}: {l.title}"[:180]
    facts = [x for x in (f"💶 {l.price or 'no price stated'}", l.year and f"📅 {l.year}",
                         l.location and f"📍 {l.location}") if x]
    lines = [" · ".join(facts)] if facts else []
    lines.append(f"Type: {KIND_LABEL.get(a.kind, a.kind)}")
    if a.strength == "medium":
        lines.append("ℹ️ Named as Corolla GT / Levin / Trueno, not 'AE86' - check it's the RWD coupe or liftback")
    elif a.strength == "weak":
        lines.append("ℹ️ The ad doesn't name the AE86 - matched on Corolla + year + coupe/RWD hints")
    lines += [f"⚠️ {w}" for w in a.warnings]
    if not a.warnings:
        lines.append("✔️ No scam signs found in the text")
    return title, "\n".join(lines)


class Notifier:
    def __init__(self, dry_run: bool = False) -> None:
        self.dry_run = dry_run
        self.ntfy_topic = os.environ.get("NTFY_TOPIC", "").strip()
        self.ntfy_server = os.environ.get("NTFY_SERVER", "https://ntfy.sh").strip().rstrip("/")
        self.ntfy_token = os.environ.get("NTFY_TOKEN", "").strip()
        self.tg_token = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
        self.tg_chat = os.environ.get("TELEGRAM_CHAT_ID", "").strip()

    @property
    def configured(self) -> bool:
        return bool(self.ntfy_topic or (self.tg_token and self.tg_chat))

    def send(self, title: str, body: str, url: str | None = None, image_url: str | None = None,
             image_bytes: bytes | None = None, priority: int | None = None) -> bool:
        if priority is None:            # ntfy: 2 = shows up quietly, 4 = sound + vibration
            priority = 2 if SILENT_NOTIFICATIONS else 4
        if self.dry_run or not self.configured:
            print(f"\n----- {'would send' if self.dry_run else 'NOTIFICATION (no phone set up)'} -----"
                  f"\n{title}\n{body}\n{url or ''}\n{'-' * 40}\n", flush=True)
            return True
        ok = False
        if self.ntfy_topic:
            ok |= self._ntfy(title, body, url, image_url, priority)
        if self.tg_token and self.tg_chat:
            ok |= self._telegram(title, body, url, image_url, image_bytes)
        return ok

    def recent_links(self) -> set[str]:
        """Ad links already pushed to your ntfy topic (ntfy.sh keeps the last ~12 hours).
        A second memory next to seen.json: even if saving seen.json ever fails, an ad
        that already reached your phone is not sent again."""
        if self.dry_run or not self.ntfy_topic:
            return set()
        headers = {"Authorization": f"Bearer {self.ntfy_token}"} if self.ntfy_token else {}
        try:
            r = requests.get(f"{self.ntfy_server}/{self.ntfy_topic}/json",
                             params={"poll": "1", "since": "48h"}, headers=headers, timeout=20)
            r.raise_for_status()
        except Exception as e:  # noqa: BLE001
            log(f"Couldn't read the ntfy history ({e}) - relying on seen.json")
            return set()
        links = set()
        for line in r.text.splitlines():
            try:
                msg = json.loads(line)
            except ValueError:
                continue
            if msg.get("event") == "message" and msg.get("click"):
                links.add(msg["click"])
        return links

    def _ntfy(self, title, body, url, image_url, priority) -> bool:
        payload = {"topic": self.ntfy_topic, "title": title, "message": body or title,
                   "priority": priority, "tags": ["red_car"]}
        if url:
            payload["click"] = url
            payload["actions"] = [{"action": "view", "label": "Open ad", "url": url}]
        if image_url:
            payload["attach"] = image_url
        headers = {"Authorization": f"Bearer {self.ntfy_token}"} if self.ntfy_token else {}
        try:
            r = requests.post(self.ntfy_server, json=payload, headers=headers, timeout=20)
            r.raise_for_status()
            return True
        except Exception as e:  # noqa: BLE001
            log(f"  ntfy failed: {e}")
            return False

    def _telegram(self, title, body, url, image_url, image_bytes) -> bool:
        api = f"https://api.telegram.org/bot{self.tg_token}"
        text = f"<b>{escape(title)}</b>\n{escape(body)}"
        if url:
            text += f'\n<a href="{escape(url)}">Open ad</a>'
        quiet = {"disable_notification": "true"} if SILENT_NOTIFICATIONS else {}
        try:
            if (image_bytes or image_url) and len(text) <= 1024:
                data = {"chat_id": self.tg_chat, "caption": text, "parse_mode": "HTML", **quiet}
                if image_bytes:
                    r = requests.post(f"{api}/sendPhoto", data=data, timeout=30,
                                      files={"photo": ("photo.jpg", image_bytes)})
                else:
                    r = requests.post(f"{api}/sendPhoto", data={**data, "photo": image_url}, timeout=30)
                if r.ok:
                    return True
            r = requests.post(f"{api}/sendMessage", timeout=20, data={
                "chat_id": self.tg_chat, "text": text[:4000], "parse_mode": "HTML", **quiet})
            r.raise_for_status()
            return True
        except Exception as e:  # noqa: BLE001
            log(f"  Telegram failed: {e}")
            return False


# ─────────────────────────────────── state ──────────────────────────────────
def load_state() -> dict:
    try:
        state = json.loads(STATE_FILE.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        state = {}
    state.setdefault("seen", {})
    state.setdefault("hashes", {})
    state.setdefault("texts", {})
    state.setdefault("health", {})
    state.setdefault("sent", {})
    if state.get("version", 1) < 2:
        upgrade_state(state)
    return state


def upgrade_state(state: dict) -> None:
    """seen.json from the first version: Kleinanzeigen titles were misread (saved as "8", "5"),
    so real AE86 ads may have been skipped as "no AE86 keyword" - look at those once more.
    Ads that were already sent stay sent, and go into the any-site memory."""
    for key, v in list(state["seen"].items()):
        if (key.startswith("kleinanzeigen:") and v.get("status", "").startswith("reject:")
                and not good_title(v.get("title"))):
            del state["seen"][key]
    for key, v in state["seen"].items():
        if v.get("status") == "notified" and key not in state["sent"]:
            title = v.get("title") if good_title(v.get("title")) else ""
            state["sent"][key] = {"t": title_key(title or ""), "p": "any", "F": None,
                                  "h": (state["hashes"].get(key) or {}).get("h"), "url": v.get("url")}
    state["version"] = 2


def save_state(state: dict) -> None:
    cutoff = time.time() - 400 * 86400
    state["seen"] = {k: v for k, v in state["seen"].items() if v.get("ts", 0) >= cutoff}
    state["hashes"] = {k: v for k, v in state["hashes"].items() if k in state["seen"]}
    state["texts"] = {k: v for k, v in state.get("texts", {}).items() if k in state["seen"]}
    state["sent"] = {k: v for k, v in state.get("sent", {}).items() if k in state["seen"]}
    tmp = STATE_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps(state, ensure_ascii=False, indent=1, sort_keys=True), encoding="utf-8")
    tmp.replace(STATE_FILE)


def mark(state: dict, l: Listing, status: str) -> None:
    state["seen"][l.key] = {"ts": int(time.time()), "status": status,
                            "title": l.title[:120], "url": l.url}


def record_health(state: dict, site: str, ok: bool, detail: str, notifier: Notifier) -> None:
    h = state["health"].setdefault(site, {"fails": 0, "alerted": False})
    if ok:
        h.update(fails=0, alerted=False)
        return
    h["fails"] += 1
    log(f"{site}: check failed ({detail}), {h['fails']} in a row")
    if h["fails"] >= 3 and not h["alerted"]:
        if site == "mobile.de":
            hint = ("mobile.de refuses connections from cloud servers. Run the watcher on your "
                    "own computer, or switch mobile.de off (see README).")
        else:
            hint = ("The site may be blocking this connection or has changed its pages. "
                    "The other sites are still being checked.")
        notifier.send(f"AE86 watcher: {SITE_DISPLAY.get(site, site)} not working",
                      f"The last 3 checks failed ({detail}).\n{hint}")
        h["alerted"] = True


# ──────────────────────────────────── run ───────────────────────────────────
def assess(l: Listing, f: Fetcher, state: dict) -> tuple[Alert | None, str]:
    ok, reason, strength = evaluate(l)
    if not ok:
        return None, reason
    fill_price_from_text(l)
    if too_expensive(l):
        return None, f"price over {MAX_PRICE_EUR} EUR"
    if l.price_eur is None and not KEEP_ADS_WITHOUT_PRICE:
        return None, "no price stated"
    n_photos = l.photo_count if l.photo_count is not None else len(l.photos)
    if n_photos < MIN_PHOTOS:
        return None, "no photos"
    kind = classify(l)
    if kind not in NOTIFY_TYPES:
        return None, f"{kind} listing"

    photo = f.get_bytes(l.photos[0]) if l.photos else None   # for Telegram + reused-photo check
    h = dhash(photo) if photo else None
    full_fp = full_text_fingerprint(l.description)
    earlier = find_already_sent(state, l, full_fp, h)
    if earlier:
        return None, f"same ad as one already sent ({earlier})"

    alert = Alert(l, kind, strength, photo=photo, text_fp=full_fp, photo_hash=h)
    alert.warnings = scam_warnings(l, kind)
    fp = text_fingerprint(l.description)
    if fp:
        copied = find_copied_text(state, fp, l.key)
        if copied:
            alert.warnings.append(f"Same ad text as another ad ({copied}) - same car cross-posted, or a copied ad")
        state["texts"][l.key] = {"f": fp, "url": l.url}
    if h:
        reused = find_reused_photo(state, h, l.key)
        if reused:
            alert.warnings.append(f"Same photo as another ad ({reused}) - same car cross-posted, or a copied ad")
        state["hashes"][l.key] = {"h": h, "url": l.url}
    return alert, "ok"


def run_once(state: dict, notifier: Notifier, site_names: list[str], seed: bool = False,
             save=None) -> int:
    """One check of every site. `save` is called after each notification, so an ad that
    reached your phone is written to seen.json at once, even if the run is cut short later."""
    fetcher = Fetcher()
    first = not state.get("initialized")
    pages = FIRST_RUN_PAGES if first else PAGES_PER_RUN
    deadline = time.time() + RUN_TIME_LIMIT_MIN * 60
    sent = 0
    state.setdefault("sent", {})
    already_on_phone = set() if seed else notifier.recent_links()
    if first:
        log("First run: reading a few pages per search to catch what's already listed")
    for site in make_sites(site_names):
        if time.time() > deadline:
            log("Time limit for this check reached; the other sites come next run")
            break
        found: dict[str, Listing] = {}
        got_results, problems, out_of_time = False, [], False
        for query in site.queries:
            if time.time() > deadline:
                out_of_time = True
                break
            stop_site = False
            for page in range(1, pages + 1):
                try:
                    items = site.search(fetcher, query, page)
                except Blocked as e:
                    problems.append(str(e))
                    stop_site = True
                    break
                except Exception as e:  # noqa: BLE001
                    problems.append(f"'{query}': {type(e).__name__}: {e}")
                    break
                got_results |= bool(items)
                for it in items:
                    found.setdefault(it.key, it)
                if len(items) < site.full_page:
                    break
            if stop_site:
                break
        if not (out_of_time and not got_results):
            record_health(state, site.name, got_results, "; ".join(problems)[:300] or "no results", notifier)

        new = [l for k, l in found.items() if k not in state["seen"]]
        log(f"{site.name}: {len(found)} results, {len(new)} new")
        if seed:
            for l in new:
                mark(state, l, "seeded")
            continue

        budget = MAX_DETAIL_PAGES_PER_SITE
        for l in new:
            if sent >= MAX_NOTIFICATIONS_PER_RUN:
                log("Notification limit for this run reached; the rest comes next run")
                break
            if time.time() > deadline:
                log("Time limit for this check reached; the rest comes next run")
                break
            if l.url in already_on_phone:            # sent before, but seen.json missed it
                mark(state, l, "notified")
                log(f"  already sent earlier: {l.url}")
                continue
            pre = prefilter(l)
            if pre.startswith("reject:"):
                mark(state, l, pre)
                continue
            if budget <= 0:
                log(f"{site.name}: ad-page limit reached; the rest is checked next run")
                break
            budget -= 1
            try:
                if site.details(fetcher, l) is False:
                    mark(state, l, "reject:ad removed")
                    continue
            except Blocked as e:
                log(f"{site.name}: {e} while opening ads; continuing next run")
                break
            except Exception as e:  # noqa: BLE001
                log(f"  couldn't open {l.url} ({type(e).__name__}); using the search-result data")

            alert, why = assess(l, fetcher, state)
            if alert is None:
                log(f"  skip  {l.title[:70]!r}: {why}")
                mark(state, l, "reject:" + why)
                continue
            title, body = build_message(alert)
            image_url = l.photos[0] if l.photos else None
            if notifier.send(title, body, l.url, image_url, alert.photo):
                sent += 1
                mark(state, l, "notified")
                remember_sent(state, l, alert.text_fp, alert.photo_hash)
                already_on_phone.add(l.url)
                log(f"  SENT  [{alert.kind}, {l.price or 'no price'}] {l.title[:70]!r} -> {l.url}")
                if save:
                    save()
            else:                                     # not sent: retry next run
                state["hashes"].pop(l.key, None)
                state["texts"].pop(l.key, None)
    state["initialized"] = True
    return sent


def active_sites(arg: str | None) -> list[str]:
    names = [s.strip().lower() for s in arg.split(",")] if arg else list(ALL_SITES)
    disabled = {s.strip().lower() for s in os.environ.get("AE86_DISABLED_SITES", "").split(",") if s.strip()}
    unknown = [n for n in names if n not in ALL_SITES]
    if unknown:
        sys.exit(f"Unknown site(s): {', '.join(unknown)}. Choose from: {', '.join(ALL_SITES)}")
    return [n for n in names if n not in disabled]


def telegram_chat_id() -> None:
    token = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
    if not token:
        sys.exit("Set TELEGRAM_BOT_TOKEN first (see README).")
    r = requests.get(f"https://api.telegram.org/bot{token}/getUpdates", timeout=20)
    chats = {}
    for upd in r.json().get("result", []):
        msg = upd.get("message") or upd.get("channel_post") or {}
        chat = msg.get("chat") or {}
        if chat.get("id"):
            chats[chat["id"]] = chat.get("first_name") or chat.get("title") or ""
    if not chats:
        print("No messages yet. Open your bot in Telegram, send it any message, then run this again.")
    for cid, name in chats.items():
        print(f"TELEGRAM_CHAT_ID = {cid}   ({name})")


def main() -> None:
    ap = argparse.ArgumentParser(description="Get a phone notification for every new AE86 listing.")
    ap.add_argument("--loop", type=float, metavar="MINUTES",
                    help="keep running and check every MINUTES (e.g. 15)")
    ap.add_argument("--dry-run", action="store_true",
                    help="check once and print what would be sent; nothing is sent or saved")
    ap.add_argument("--seed", action="store_true",
                    help="mark everything listed right now as seen, without notifications")
    ap.add_argument("--sites", help=f"comma-separated subset of: {', '.join(ALL_SITES)}")
    ap.add_argument("--test-notification", action="store_true", help="send a test notification and exit")
    ap.add_argument("--telegram-chat-id", action="store_true", help="show your Telegram chat id and exit")
    args = ap.parse_args()

    if args.telegram_chat_id:
        return telegram_chat_id()
    notifier = Notifier(dry_run=args.dry_run)
    if args.test_notification:
        if not notifier.configured:
            sys.exit("No phone notifications set up yet: set NTFY_TOPIC or TELEGRAM_BOT_TOKEN + "
                     "TELEGRAM_CHAT_ID (see README).")
        ok = notifier.send("AE86 watcher test", "Notifications work. You'll get new AE86 ads here.",
                           "https://www.kleinanzeigen.de/s-ae86/k0")
        sys.exit(0 if ok else 1)
    if not notifier.configured and not args.dry_run:
        log("No phone notifications set up - matches are printed here only (see README).")
    if not cffi_requests:
        log("Tip: 'pip install curl_cffi' makes Kleinanzeigen and mobile.de block the watcher less.")

    sites = active_sites(args.sites)
    log(f"Checking: {', '.join(sites)}")
    while True:
        state = load_state()
        try:
            sent = run_once(state, notifier, sites, seed=args.seed,
                            save=None if args.dry_run else (lambda: save_state(state)))
            log(f"Done - {sent} notification(s) sent")
        except KeyboardInterrupt:
            raise
        except Exception as e:  # noqa: BLE001 - keep the loop alive whatever happens
            log(f"Run failed: {type(e).__name__}: {e}")
        if not args.dry_run:
            save_state(state)
        if not args.loop or args.seed or args.dry_run:
            break
        wait = max(5.0, args.loop) * 60 * random.uniform(0.9, 1.1)
        log(f"Next check in {wait / 60:.0f} minutes (Ctrl+C to stop)")
        time.sleep(wait)


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        print("\nStopped.")
