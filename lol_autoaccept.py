#!/usr/bin/env python3
"""
Fritz Autopilot (LoL Auto-Accept + Auto-Ban + Auto-Pick + Auto-Runes)
--------------------------------------------------------------------
1. Accepteert automatisch de "Match gevonden"-popup.
2. In champ select van Ranked Solo/Duo:
   - bant automatisch de eerste beschikbare champion uit je banlijst;
   - hovert (na 2 seconden) automatisch de eerste beschikbare champion uit je
     voorkeurslijst (standaard Sion > Galio > Malzahar);
   - lockt die champion pas als er bij jouw pick-beurt minder dan
     10 seconden over zijn.
3. Na champ select: schat wie je lane-tegenstander is (op basis van hoe vaak
   elke champion in elke rol gespeeld wordt) en zet een runepagina die past bij
   het type tegenstander, op een eigen pagina 'AutoRunes'.

Werkt via de lokale API van de League-client (LCU API).

Gebruik:
    Dubbelklik op start-autoaccept.bat. Het dashboard opent als eigen venster.
    python lol_autoaccept.py                 (met dashboard)
    python lol_autoaccept.py --console       (zonder dashboard, alleen tekst)
    python lol_autoaccept.py "E:\\Games\\Riot Games\\League of Legends"   (eigen installatiemap)

Stoppen: klik 'Stop app' in het dashboard, of sluit het (geminimaliseerde) zwarte venster.
Alleen de standaardbibliotheek van Python is nodig.

Veiligheidsregels in champ select:
- Wordt een champion gebanned, door iemand anders gekozen of heb je hem niet,
  dan schakelt de app over naar de volgende in de lijst. Zijn ze allemaal
  onbeschikbaar, dan doet de app niets meer en kies je zelf.
- Hover je zelf een andere champion, dan blijft de app de rest van die
  champ select van je pick af (ook geen lock).
- Bans: de app bant de eerste beschikbare champion uit de banlijst van jouw rol.
  Champions die een teamgenoot al bant of wil spelen worden overgeslagen.
  Hover je zelf een ban, dan blijft de app van je ban af.
"""

import base64
import hashlib
import json
import shutil
import math
import random
import os
import re
import secrets
import ssl
import subprocess
import sys
import threading
import time
import traceback
import urllib.error
import urllib.request
import webbrowser
from collections import OrderedDict
from datetime import date, datetime, timedelta
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from itertools import permutations
from pathlib import Path
from urllib.parse import parse_qs, quote

# ---- Taal --------------------------------------------------------------------
# Fritz is geschreven in het Nederlands; vertalingen staan in I18N (onderaan het script).
LANGUAGES = [("nl", "Nederlands"), ("en", "English")]
LANG = "nl"
I18N = {}                 # taal -> {Nederlandse tekst: vertaling}


def tr(text, **kw):
    """Vertaalt een tekst (met {p0}-invulplekken) naar de gekozen taal. Ontbreekt een vertaling: Nederlands."""
    table = I18N.get(LANG) or {}
    out = table.get(text, text)
    if not kw:
        return out
    if table:   # invulwaarden die zelf een bekende tekst zijn (bijv. 'gebanned') ook vertalen
        kw = {k: (table.get(v, v) if isinstance(v, str) else v) for k, v in kw.items()}
    try:
        return out.format(**kw)
    except (KeyError, IndexError, ValueError):
        return text.format(**kw)

# ---- Instellingen -----------------------------------------------------------
POLL_INTERVAL = 1.0          # hoe vaak (s) de client gecontroleerd wordt buiten champ select
CHAMP_SELECT_POLL = 0.25     # hoe vaak (s) gecontroleerd wordt tijdens champ select
ACCEPT_DELAY = 0.5           # korte wachttijd voordat een match geaccepteerd wordt
RECONNECT_INTERVAL = 3.0
APP_VERSION = "3.78"          # staat ook in het dashboard ("Vibecode beta v3.78")
UI_PORT = 8765               # poort van het dashboard (http://127.0.0.1:8765)
# Champions in het design van het dashboard (iconen + splash-art uit je eigen client).
# Derde waarde = welk deel van de splash-art zichtbaar is (0 = bovenkant, 100 = onderkant).
DESIGN_CHAMPIONS = [(14, "Sion", 22), (77, "Udyr", 6), (106, "Volibear", 8), (33, "Rammus", 38)]
ART_ROTATE_SECONDS = 10
VIDEOS_ENABLED = True      # geanimeerde splash art (alle champions) in de banner en in de Live-tab
SHOWCASE_ROTATE_SECONDS = 20   # zo lang blijft elke geanimeerde artwork in de banner staan
SHOWCASE_EXCLUDE = ["DJ Sona"] # skins (of stukjes van de naam) die nooit in de banner komen
SHOWCASE_POOL_SIZE = 30        # per dag een wisselende selectie van zoveel artworks (beperkt downloads)
CACHE_MAX_MB = 800             # maximale grootte van de map systeem\cache; de oudste bestanden gaan eruit
# ---- Mappen ----------------------------------------------------------------------
# In de hoofdmap staan alleen de dingen die je nodig hebt: het script, 'Fritz starten.bat', de uitleg en
# de mappen 'gegevens' (jouw instellingen en geschiedenis), 'eigen_art' (jouw artwork) en 'systeem'
# (cache en diagnose; mag weg, Fritz maakt dit vanzelf opnieuw).
APP_DIR = Path(__file__).resolve().parent
DATA_DIR = APP_DIR / "gegevens"
SYS_DIR = APP_DIR / "systeem"
DIAG_DIR = SYS_DIR / "diagnose"
# ---- Testomgeving ---------------------------------------------------------------
# Staat deze kopie in een map met "test" in de naam (bijv. C:\AutoAccept-test), of start je met --test,
# dan draait Fritz als testversie: eigen dashboard-poort, eigen taakbalk-groep, geen bureaublad-
# snelkoppeling en "TEST" in de titel. Zo kan een testversie de live-versie niet afsluiten of overnemen.
IS_TEST = "test" in APP_DIR.name.lower() or "--test" in sys.argv
if IS_TEST:
    UI_PORT = 8766
_LAYOUT_MOVES = [("dashboard_settings.json", DATA_DIR), ("fritz_games.json", DATA_DIR), ("fritz_lp.json", DATA_DIR),
                 ("champion_roles_cache.json", SYS_DIR), ("champion_roles_opgg.json", SYS_DIR),
                 ("fritz_autopilot.ico", SYS_DIR), ("fritz_cache", SYS_DIR / "cache"),
                 ("champselect_debug.json", DIAG_DIR), ("opgg_tools.json", DIAG_DIR),
                 ("opgg_laatste_antwoord.txt", DIAG_DIR), ("opgg_matchup_antwoord.txt", DIAG_DIR),
                 ("opgg_counters_antwoord.txt", DIAG_DIR), ("autopilot_fout.txt", DIAG_DIR)]


def _tidy_layout():
    """Eenmalig: bestanden uit de oude, platte mapindeling naar de nieuwe mappen verplaatsen."""
    for d in (DATA_DIR, SYS_DIR, DIAG_DIR):
        try:
            d.mkdir(parents=True, exist_ok=True)
        except OSError:
            pass
    for name, dest in _LAYOUT_MOVES:
        src = APP_DIR / name
        target = dest if dest.name == "cache" else dest / name
        try:
            if src.exists() and not target.exists():
                os.replace(src, target)
        except OSError:
            pass
    old_bat, new_bat = APP_DIR / "start-autoaccept.bat", APP_DIR / "Fritz starten.bat"
    try:
        if old_bat.exists() and not new_bat.exists():
            os.replace(old_bat, new_bat)
    except OSError:
        pass


_tidy_layout()
GUIDE_FILE = APP_DIR / "LEESMIJ - Fritz installeren en overzetten.txt"
GUIDE_TEXT = r"""FRITZ AUTOPILOT - installeren, gebruiken en overzetten
========================================================

Fritz is een hulpje naast de League of Legends-client: hij accepteert je match, bant en pickt
volgens jouw lijsten, zet runes, spells en een item set klaar en laat in een dashboard live
zien hoe je game ervoor staat. Fritz leest alleen wat de client zelf aanbiedt (geen geheugen,
niets in de game zelf).


WAT STAAT WAAR
--------------
  Fritz starten.bat      Dubbelklik hierop om Fritz te starten.
  lol_autoaccept.py      Fritz zelf (bij een update vervang je alleen dit bestand).
  LEESMIJ ... .txt       Deze uitleg.

  gegevens\             JOUW GEGEVENS - neem deze map altijd mee:
                           dashboard_settings.json  alle instellingen (picks, bans, runes,
                                                    playstyles, Discord, taal, ...)
                           fritz_games.json         je gespeelde games (voor statistieken,
                                                    je profiel en leren)
                           fritz_lp.json            je LP-verloop
  eigen_art\            Jouw eigen afbeeldingen en video's voor de banners (optioneel).
  systeem\              Cache (splash art, video's) en diagnose-bestanden.
                         Mag je gerust weggooien: Fritz maakt dit vanzelf opnieuw.


INSTALLEREN OP EEN (NIEUWE) COMPUTER
------------------------------------
Nodig: Windows 10 of 11, League of Legends en Python (gratis).

1. Python installeren
   - Ga naar https://www.python.org/downloads/ en download de nieuwste versie
     (3.10 of nieuwer).
   - Zet in het eerste scherm van de installatie een vinkje bij
     "Add python.exe to PATH" en klik op "Install Now".
   - Extra pakketten zijn niet nodig.

2. Fritz neerzetten
   - Zet de map AutoAccept ergens neer, bijvoorbeeld C:\AutoAccept.
     Een andere plek mag ook.

3. Starten
   - Dubbelklik op "Fritz starten.bat".
   - Zegt Windows "Windows heeft uw pc beschermd"? Klik op "Meer info" en dan op
     "Toch uitvoeren". Dat hoeft maar één keer.
   - Fritz zet zelf een snelkoppeling "Fritz Autopilot" (met bliksem-icoon) op je
     bureaublad. Daarmee start je Fritz voortaan. Je kunt hem ook aan je taakbalk vastzetten.
   - Het dashboard opent vanzelf als eigen venster. Gebeurt dat niet, open dan in je
     browser: http://127.0.0.1:8765

4. League starten
   - Start de League-client (in elke volgorde). Fritz verbindt vanzelf; rechtsboven in het
     dashboard staat dan "Verbonden met League".
   - Fritz stoppen: knop "Stop app" rechtsboven, of het dashboardvenster sluiten.


EERSTE KEER INSTELLEN (optioneel)
---------------------------------
  Instellingen > Algemeen     Pick- en banlijst per rol, summoner spells, Discord-meldingen.
  Instellingen > Champions    Rune pages en playstyles per champion en rol.
  Overzicht                   Snelle schakelaars (accept, bans, picks, runes, build,
                              Discord) en je queue starten met je twee rollen.
  Taalknop (rechtsboven)      Nederlands of English.


FRITZ OVERZETTEN NAAR EEN NIEUWE COMPUTER
-----------------------------------------
1. Op de oude computer: stop Fritz (knop "Stop app").
2. Kopieer de hele map AutoAccept naar een USB-stick, OneDrive, Google Drive of iets
   dergelijks. Wil je het klein houden? Dan heb je alleen dit nodig:
      Fritz starten.bat, lol_autoaccept.py, de map gegevens en (als je die gebruikt)
      de map eigen_art.
   De map systeem hoef je niet mee te nemen.
3. Op de nieuwe computer: installeer Python (zie hierboven, stap 1), zet de map neer en
   dubbelklik op "Fritz starten.bat". Al je instellingen, games en LP zijn er
   meteen weer. De snelkoppeling op het bureaublad maakt Fritz vanzelf opnieuw.
   Discord-meldingen werken ook meteen weer: de webhook staat in je instellingen.


UPDATEN
-------
Vervang alleen lol_autoaccept.py door de nieuwe versie (eerst Fritz stoppen) en start
Fritz opnieuw. Je gegevens blijven gewoon staan.


BACK-UP
-------
Kopieer af en toe de map gegevens naar een veilige plek. Daar staat alles wat van jou is.


PROBLEMEN?
----------
- Er gebeurt niets als je op "Fritz starten.bat" klikt:
  Python ontbreekt of staat niet in PATH. Installeer Python opnieuw met het vinkje
  "Add python.exe to PATH". Werkt het daarna nog niet: open een opdrachtprompt in deze map
  en typ:  py lol_autoaccept.py   Dan zie je de foutmelding.
- Er staat een foutmelding in systeem\diagnose\autopilot_fout.txt? Stuur die mee als je hulp vraagt.
- Het dashboard blijft leeg of grijs: ga naar http://127.0.0.1:8765 in je browser.
- Splash art of video's laden niet: gooi de map systeem weg en start Fritz opnieuw.
- Fritz "ziet" League niet: start de League-client opnieuw. Fritz zoekt elke paar seconden
  opnieuw.
"""


def write_guide():
    """De uitleg in de hoofdmap aanmaken of bijwerken."""
    try:
        if not GUIDE_FILE.exists() or GUIDE_FILE.read_text(encoding="utf-8", errors="replace") != GUIDE_TEXT:
            GUIDE_FILE.write_text(GUIDE_TEXT, encoding="utf-8")
    except OSError:
        pass


write_guide()
SETTINGS_FILE = DATA_DIR / "dashboard_settings.json"     # hoe vaak opnieuw gezocht wordt als de client niet draait

AUTO_ACCEPT_ENABLED = True
AUTO_PICK_ENABLED = True
# Voorkeurslijst: de eerste beschikbare champion wordt gekozen.
# (champion-id, naam). Zijn ze allemaal onbeschikbaar, dan doet de app niets.
# Picklijst per rol: de eerste beschikbare champion wordt gekozen.
SION, GALIO, MALZAHAR = (14, "Sion"), (3, "Galio"), (90, "Malzahar")
UDYR, RAMMUS, VOLIBEAR = (77, "Udyr"), (33, "Rammus"), (106, "Volibear")
PICK_PRIORITY = {
    "TOP":     [SION, GALIO, MALZAHAR],
    "MIDDLE":  [SION, GALIO, MALZAHAR],
    "JUNGLE":  [UDYR, RAMMUS, SION],
    "BOTTOM":  [SION, UDYR],
    "UTILITY": [SION, VOLIBEAR, UDYR],
}


def pick_list(role):
    return PICK_PRIORITY[role] if role in PICK_PRIORITY else PICK_PRIORITY["MIDDLE"]
# ---- Summoner spells ----
# Flash altijd op D (spell1), de tweede spell op F (spell2).
AUTO_SPELLS_ENABLED = True
SPELL_NAMES = {4: "Flash", 12: "Teleport", 11: "Smite", 14: "Ignite", 7: "Heal",
               3: "Exhaust", 6: "Ghost", 21: "Barrier", 1: "Cleanse"}
FLASH = 4
SECOND_SPELL_BY_ROLE = {"TOP": 12, "MIDDLE": 12, "JUNGLE": 11, "BOTTOM": 7, "UTILITY": 14}
FIRST_SPELL_BY_ROLE = {r: FLASH for r in SECOND_SPELL_BY_ROLE}   # D-toets: standaard Flash (aan te passen)
SECOND_SPELL_OVERRIDES = {(14, "MIDDLE"): 12}     # Sion mid: altijd Teleport


SMITE = 11


def spells_for(champ, role):
    """(D, F) voor deze champion in deze rol: wat je bij Instellingen > Champions koos, anders de
    standaard van de rol. In de jungle staat Smite altijd op D of F (standaard op F)."""
    prof = profile_for(champ, role) if champ else None
    d = (prof or {}).get("spell_d") or FIRST_SPELL_BY_ROLE.get(role, FLASH)
    f = (prof or {}).get("spell") or SECOND_SPELL_BY_ROLE.get(role, 12)
    if role == "JUNGLE" and SMITE not in (d, f):
        f = SMITE                                   # jungle zonder Smite kan niet
    if f == d:                                      # twee keer dezelfde spell kan niet
        if role == "JUNGLE" and d == SMITE:
            f = FLASH                               # Smite op D: Flash op F
        else:
            f = next(x for x in (SECOND_SPELL_BY_ROLE.get(role, 12), 12, FLASH, 14) if x != d)
    return d, f


# ---- Wisselverzoeken van teamgenoten ----
ACCEPT_PICK_ORDER_SWAPS = True       # wissels in champ select afhandelen (regels: Instellingen > Algemeen)
HANDLE_ROLE_SWAPS = True
ROLE_SWAP_DECLINE_DELAY = 6.0        # zo lang wacht Fritz voor hij een verzoek afwijst (jij kunt nog zelf kiezen)
ROLE_SWAP_ACCEPT_ROLES = {"MIDDLE"}  # standaard: rol-wissels naar mid accepteren
# Jouw regels: po = welke pick-plekken (#1-#5) je per rol accepteert, role = naar welke rollen je wilt ruilen
# per rol die je nu hebt. *_else: wat Fritz met de overige verzoeken doet ("ignore" = aan jou laten, "decline").
SWAP_RULES = {"po": {r: [1, 2, 3, 4, 5] for r in ("TOP", "JUNGLE", "MIDDLE", "BOTTOM", "UTILITY")}, "po_else": "ignore",
              "role": {r: ([] if r == "MIDDLE" else ["MIDDLE"]) for r in ("TOP", "JUNGLE", "MIDDLE", "BOTTOM", "UTILITY")},
              "role_else": "decline"}
# Picken per rol: "smart" = Fritz kiest uit je picklijst wie het best past bij wat er al bekend is (anders je #1),
# "order" = altijd de eerste die beschikbaar is.
PICK_MODE = {r: "smart" for r in ("TOP", "JUNGLE", "MIDDLE", "BOTTOM", "UTILITY")}

AUTO_PICK_QUEUE_IDS = {420}  # 420 = Ranked Solo/Duo
LOCK_WHEN_SECONDS_LEFT = 10.0  # pick locken zodra er minder dan dit aantal seconden over is
PICK_HOVER_DELAY = 2.0         # pick pas hoveren zoveel seconden nadat de app hem kan hoveren

AUTO_BAN_ENABLED = True
# Banlijst: de eerste beschikbare champion wordt gebanned.
# Banlijst per rol: de eerste beschikbare champion wordt gebanned.
_BOT_BANS = [(555, "Pyke"), (432, "Bard"), (53, "Blitzcrank"), (360, "Samira"), (89, "Leona")]
BAN_PRIORITY = {
    "MIDDLE":  [(893, "Aurora"), (777, "Yone"), (157, "Yasuo"), (112, "Viktor"),
                (200, "Bel'Veth"), (103, "Ahri")],
    "TOP":     [(122, "Darius"), (777, "Yone"), (24, "Jax"), (82, "Mordekaiser"), (98, "Shen")],
    "JUNGLE":  [(200, "Bel'Veth"), (120, "Hecarim"), (233, "Briar"), (59, "Jarvan IV"),
                (56, "Nocturne")],
    "BOTTOM":  _BOT_BANS,
    "UTILITY": _BOT_BANS,
}


BAN_SOURCE = "list"          # "list" = je banlijst, "personal" = je lastigste tegenstanders (Instellingen)


def ban_list(role):
    base = BAN_PRIORITY[role] if role in BAN_PRIORITY else BAN_PRIORITY["MIDDLE"]
    if BAN_SOURCE != "personal":
        return base
    try:
        own = [(c["id"], c["name"]) for c in personal_bans(role)]
    except Exception:
        own = []
    seen = {c for c, _ in own}
    return own + [(c, n) for c, n in base if c not in seen]     # te weinig persoonlijke bans? je banlijst vult aan
BAN_HOVER_WHEN_SECONDS_LEFT = 12.0  # ban pas hoveren als er nog zoveel seconden over zijn
BAN_LOCK_WHEN_SECONDS_LEFT = 10.0   # ban locken zodra er dit aantal seconden of minder over is

# Schrijft bij elke ban-beurt de champ select-gegevens naar champselect_debug.json
# (naast dit script). Handig als er iets niet werkt; zet op False om uit te zetten.
DEBUG_DUMP = True

# ---- Auto-runes ----
# Na champ select (als jij gelocked hebt en de tegenstanders bekend zijn) schat
# de app wie jouw lane-tegenstander is en zet een runepagina die past bij het
# type tegenstander. De app gebruikt een eigen pagina die begint met
# RUNE_PAGE_PREFIX; je andere runepagina's blijven onaangeraakt.
AUTO_RUNES_ENABLED = True
RUNE_PAGE_PREFIX = "AutoRunes"
RUNE_DELAY_AFTER_LOCK = 2.0  # even wachten na je lock, zodat de client eerst zijn eigen ding doet
RUNE_GUARD_SECONDS = 10.0
# Online runes (OP.GG): voor elke champion BEHALVE Sion en Udyr haalt de app de beste
# runes voor jouw rol en tegenstander op bij OP.GG. Lukt dat niet, dan gebruikt de app
# de ingebouwde pagina's hieronder (als die er zijn).
ONLINE_RUNES_ENABLED = True
ONLINE_RUNES_EXCLUDE = {14, 77}         # Sion en Udyr: altijd de eigen pagina's
CH_REMOVED = set()                      # champions die je bij Instellingen > Champions verwijderde (ook Sion/Udyr)
OPGG_MCP_URL = "https://mcp-api.op.gg/mcp"
ONLINE_RUNES_MAX_SECONDS = 25           # langer wachten op OP.GG heeft geen zin
# Zijn al je runepagina's bezet? Dan maakt de app van één bestaande pagina de
# AutoRunes-pagina (de runes op die pagina gaan dan verloren). Standaard kiest hij de
# pagina die het langst niet is aangepast en niet actief is. Wil je zelf bepalen welke,
# zet dan de naam van die pagina bij RUNE_OVERWRITE_PAGE_NAME, bijv. "Oude Ahri".
RUNE_OVERWRITE_WHEN_FULL = True
RUNE_OVERWRITE_PAGE_NAME = ""    # zo lang na het zetten controleren of de client de pagina niet terugzet
DEFAULT_ROLE = "MIDDLE"      # als de client geen rol geeft (bijv. blind pick)

# Rune-id's (gecontroleerd op patch 16.23). Volgorde "perks": keystone + 3 runes
# uit de primaire boom. "sub": 2 runes uit de secundaire boom. "shards": per rij.
# Bomen: 8000 Precision, 8100 Domination, 8200 Sorcery, 8300 Inspiration, 8400 Resolve
#  8437 Grasp of the Undying   8439 Aftershock     8446 Demolish     8463 Font of Life
#  8444 Second Wind            8473 Bone Plating   8451 Overgrowth   8242 Unflinching
#  8345 Biscuit Delivery       8347 Cosmic Insight 8410 Approach Velocity
#  8010 Conqueror   9111 Triumph   9105 Legend: Haste   8299 Last Stand
#  8017 Cut Down    8014 Coup de Grace   8143 Sudden Impact   8105 Relentless Hunter
SHARD_IDS = {
    "adaptive": 5008, "attack_speed": 5005, "ability_haste": 5007,
    "move_speed": 5010, "health_scaling": 5001, "health": 5011, "tenacity": 5013,
}
SION_LANE_PAGES = {
    # Tegen ranged AP-mages (poke): Second Wind tegen poke, Cosmic Insight voor cooldowns
    "poke_mage": {"primary": 8400, "perks": [8437, 8446, 8444, 8451],
                  "secondary": 8300, "sub": [8345, 8347],
                  "shards": ["ability_haste", "health_scaling", "health"]},
    # Tegen assassins (burst): Bone Plating tegen all-ins
    "assassin": {"primary": 8400, "perks": [8437, 8446, 8473, 8451],
                 "secondary": 8300, "sub": [8345, 8347],
                 "shards": ["ability_haste", "health_scaling", "health"]},
    # Tegen melee fighters (Yasuo, Yone, Irelia...): Bone Plating + tenacity
    "melee_fighter": {"primary": 8400, "perks": [8437, 8446, 8473, 8451],
                      "secondary": 8300, "sub": [8345, 8410],
                      "shards": ["ability_haste", "health_scaling", "tenacity"]},
    # Tegen ranged AD (marksmen mid/top): Second Wind + Approach Velocity
    "ranged_ad": {"primary": 8400, "perks": [8437, 8446, 8444, 8451],
                  "secondary": 8300, "sub": [8345, 8410],
                  "shards": ["ability_haste", "health_scaling", "health"]},
    # Tegen tanks: rustige lane, scalen
    "tank": {"primary": 8400, "perks": [8437, 8446, 8444, 8451],
             "secondary": 8300, "sub": [8345, 8347],
             "shards": ["ability_haste", "health_scaling", "health"]},
    "default": {"primary": 8400, "perks": [8437, 8446, 8444, 8451],
                "secondary": 8300, "sub": [8345, 8347],
                "shards": ["ability_haste", "health_scaling", "health"]},
}
# Sion MID: altijd tank met Grasp. Alleen tegen artillery-mages die je van grote afstand
# bestoken (daar is Grasp bijna niet te activeren) wordt het Aftershock.
SION_ARTILLERY = {101: "Xerath", 161: "Vel'Koz", 115: "Ziggs", 99: "Lux", 910: "Hwei",
                  142: "Zoe", 126: "Jayce"}
SION_MID_PAGES = dict(SION_LANE_PAGES, artillery={
    "primary": 8400, "perks": [8439, 8446, 8444, 8451],      # Aftershock, Demolish, Second Wind, Overgrowth
    "secondary": 8300, "sub": [8345, 8347],                  # Biscuit Delivery, Cosmic Insight
    "shards": ["ability_haste", "health_scaling", "health"]})

# Support (tank): tegenstander = vijandelijke support
SION_SUPPORT_PAGES = {
    # Tegen engage-supports (Leona, Nautilus, Thresh...): Bone Plating + tenacity
    "melee_fighter": {"primary": 8400, "perks": [8439, 8463, 8473, 8242],
                      "secondary": 8300, "sub": [8345, 8347],
                      "shards": ["ability_haste", "health_scaling", "tenacity"]},
    "tank": {"primary": 8400, "perks": [8439, 8463, 8473, 8242],
             "secondary": 8300, "sub": [8345, 8347],
             "shards": ["ability_haste", "health_scaling", "tenacity"]},
    # Tegen poke/enchanters (Lux, Karma, Lulu...): Second Wind tegen poke
    "poke_mage": {"primary": 8400, "perks": [8439, 8463, 8444, 8242],
                  "secondary": 8300, "sub": [8345, 8347],
                  "shards": ["ability_haste", "health_scaling", "health"]},
    "default": {"primary": 8400, "perks": [8439, 8463, 8473, 8242],
                "secondary": 8300, "sub": [8345, 8347],
                "shards": ["ability_haste", "health_scaling", "health"]},
}
# Jungle (DAMAGE): AD Sion in de stijl van Thebausffs.
# Sorcery: Stormraider's Surge, Manaflow Band, Absolute Focus, Gathering Storm
# Resolve (secundair): Demolish + Conditioning. Tegenstander = vijandelijke jungler.
#  8230 Stormraider's Surge  8226 Manaflow Band  8233 Absolute Focus  8236 Gathering Storm
#  8446 Demolish  8429 Conditioning  8473 Bone Plating  8444 Second Wind
_AD_SION = {"primary": 8200, "perks": [8230, 8226, 8233, 8236], "secondary": 8400}
SION_JUNGLE_PAGES = {
    # Standaard (Thebausffs): Demolish + Conditioning, attack speed / adaptive / HP
    "default": dict(_AD_SION, sub=[8446, 8429], shards=["attack_speed", "adaptive", "health"]),
    "tank": dict(_AD_SION, sub=[8446, 8429], shards=["attack_speed", "adaptive", "health"]),
    # Tegen assassins (Kha'Zix, Rengar, Evelynn...): Bone Plating tegen burst
    "assassin": dict(_AD_SION, sub=[8446, 8473], shards=["attack_speed", "adaptive", "health"]),
    # Tegen fighters met veel CC (Lee Sin, Vi, Xin Zhao...): tenacity-shard
    "melee_fighter": dict(_AD_SION, sub=[8446, 8429], shards=["attack_speed", "adaptive", "tenacity"]),
    # Tegen poke/ranged junglers (Lillia, Karthus, Kindred...): Second Wind
    "poke_mage": dict(_AD_SION, sub=[8446, 8444], shards=["attack_speed", "adaptive", "health"]),
    "ranged_ad": dict(_AD_SION, sub=[8446, 8444], shards=["attack_speed", "adaptive", "health"]),
}
# ---- Overige champions -------------------------------------------------------
# Hulpfunctie: een basispagina + aanpassingen per type tegenstander.
PROFILES = ("poke_mage", "assassin", "melee_fighter", "ranged_ad", "tank", "default")


def rune_page(primary, perks, secondary, sub, shards):
    return {"primary": primary, "perks": perks, "secondary": secondary, "sub": sub, "shards": shards}


def per_opponent(base, **changes):
    """Zelfde pagina voor elk type tegenstander, behalve de opgegeven aanpassingen."""
    return {p: dict(base, **changes.get(p, {})) for p in PROFILES}


#  8401 Shield Bash  8463 Font of Life  8242 Unflinching  8275 Nimbus Cloak  8210 Transcendence
#  8992 Deathfire Touch  8237 Scorch  8304 Magical Footwear  9104 Legend: Alacrity
#  8009 Presence of Mind  9103 Legend: Bloodline
_BONE_SHIELD = [8439, 8401, 8473, 8451]   # Aftershock, Shield Bash, Bone Plating, Overgrowth

# Galio mid (tank): Aftershock, Demolish, Second Wind, Overgrowth + Nimbus Cloak, Transcendence
GALIO_MID_PAGES = per_opponent(
    rune_page(8400, [8439, 8446, 8444, 8451], 8200, [8275, 8210], ["ability_haste", "health_scaling", "health"]),
    assassin={"perks": _BONE_SHIELD},
    melee_fighter={"perks": _BONE_SHIELD, "shards": ["ability_haste", "health_scaling", "tenacity"]},
)
# Galio top (tank): Aftershock, Demolish, Conditioning, Overgrowth + Manaflow Band, Transcendence
GALIO_TOP_PAGES = per_opponent(
    rune_page(8400, [8439, 8446, 8429, 8451], 8200, [8226, 8210], ["ability_haste", "health_scaling", "health"]),
    poke_mage={"perks": [8439, 8446, 8444, 8451]},
    assassin={"perks": _BONE_SHIELD},
    melee_fighter={"perks": _BONE_SHIELD, "shards": ["ability_haste", "health_scaling", "tenacity"]},
)
# Malzahar (mage): Deathfire Touch, Manaflow Band, Transcendence, Scorch + Magical Footwear, Cosmic Insight
# Tegen assassins/fighters: Resolve als tweede boom (Bone Plating + Overgrowth) om te overleven.
MALZAHAR_PAGES = per_opponent(
    rune_page(8200, [8992, 8226, 8210, 8237], 8300, [8304, 8347], ["ability_haste", "adaptive", "health"]),
    assassin={"secondary": 8400, "sub": [8473, 8451]},
    melee_fighter={"secondary": 8400, "sub": [8473, 8451], "shards": ["ability_haste", "adaptive", "tenacity"]},
)
# Udyr jungle: NOOIT tank. De app kiest per game tussen bruiser, AD en AP (zie udyr_style()).
#  8005 Press the Attack  8313 Triple Tonic  8229 Arcane Comet
# Bruiser: Conqueror, Triumph, Legend: Haste, Last Stand + Magical Footwear, Approach Velocity
UDYR_JUNGLE_PAGES = per_opponent(
    rune_page(8000, [8010, 9111, 9105, 8299], 8300, [8304, 8410], ["attack_speed", "adaptive", "health"]),
    tank={"perks": [8010, 9111, 9105, 8017]},            # Cut Down tegen tanks
    assassin={"perks": [8010, 9111, 9105, 8014]},        # Coup de Grace tegen squishies
    poke_mage={"perks": [8010, 9111, 9105, 8014]},
    ranged_ad={"perks": [8010, 9111, 9105, 8014]},
    melee_fighter={"shards": ["attack_speed", "adaptive", "tenacity"]},
)
# AD: Press the Attack, Triumph, Legend: Haste, Coup de Grace + Magical Footwear, Triple Tonic
UDYR_AD_PAGES = per_opponent(
    rune_page(8000, [8005, 9111, 9105, 8014], 8300, [8304, 8313], ["attack_speed", "adaptive", "health"]),
    tank={"perks": [8005, 9111, 9105, 8017]},             # Cut Down tegen tanks
    melee_fighter={"shards": ["attack_speed", "adaptive", "tenacity"]},
)
# AP (jouw eigen pagina, altijd dezelfde):
# Sorcery: Stormraider's Surge, Axiom Arcanist, Celerity, Gathering Storm
# Domination: Cheap Shot, Ultimate Hunter  |  Shards: Adaptive, Adaptive, Health Scaling
#  8230 Stormraider's Surge  8224 Axiom Arcanist  8234 Celerity  8236 Gathering Storm
#  8126 Cheap Shot  8106 Ultimate Hunter
UDYR_AP_PAGES = per_opponent(
    rune_page(8200, [8230, 8224, 8234, 8236], 8100, [8126, 8106], ["adaptive", "adaptive", "health_scaling"]),
)
UDYR_STYLES = {"bruiser": UDYR_JUNGLE_PAGES, "ad": UDYR_AD_PAGES, "ap": UDYR_AP_PAGES}
UDYR_STYLE_NL = {"bruiser": "bruiser", "ad": "AD damage", "ap": "AP magic damage"}

# Rammus jungle: Aftershock, Font of Life, Conditioning, Unflinching + Triumph, Legend: Alacrity
# (Rammus doet schade met zijn armor, dus tank-runes zijn hier ook zijn damage-runes)
RAMMUS_JUNGLE_PAGES = per_opponent(
    rune_page(8400, [8439, 8463, 8429, 8242], 8000, [9111, 9104], ["attack_speed", "health_scaling", "health"]),
    assassin={"perks": [8439, 8463, 8473, 8242]},
    poke_mage={"perks": [8439, 8463, 8444, 8242]},
    melee_fighter={"shards": ["attack_speed", "health_scaling", "tenacity"]},
)
# Volibear support (tank): Grasp, Demolish, Bone Plating, Overgrowth + Presence of Mind, Legend: Bloodline
VOLIBEAR_SUPPORT_PAGES = per_opponent(
    rune_page(8400, [8437, 8446, 8473, 8451], 8000, [8009, 9103], ["adaptive", "health_scaling", "health"]),
    poke_mage={"perks": [8437, 8446, 8444, 8451]},
    melee_fighter={"shards": ["adaptive", "health_scaling", "tenacity"]},
    tank={"shards": ["adaptive", "health_scaling", "tenacity"]},
)

# champion-id -> rol -> pagina's per type tegenstander.
# Tank in elke rol, behalve: jungle = damage, Malzahar = mage.
RUNE_PAGES = {
    14: {"TOP": SION_LANE_PAGES, "MIDDLE": SION_MID_PAGES, "BOTTOM": SION_LANE_PAGES,
         "UTILITY": SION_SUPPORT_PAGES, "JUNGLE": SION_JUNGLE_PAGES},
    3: {"TOP": GALIO_TOP_PAGES, "MIDDLE": GALIO_MID_PAGES},
    90: {"TOP": MALZAHAR_PAGES, "MIDDLE": MALZAHAR_PAGES},
    77: {"JUNGLE": UDYR_JUNGLE_PAGES, "BOTTOM": SION_LANE_PAGES, "UTILITY": SION_SUPPORT_PAGES},
    33: {"JUNGLE": RAMMUS_JUNGLE_PAGES},
    106: {"UTILITY": VOLIBEAR_SUPPORT_PAGES},
}
# Wat er in het dashboard bij de runes staat (standaard: tank)
RUNE_STYLE = {(14, "JUNGLE"): "damage (AD)", (77, "JUNGLE"): "damage",
              (33, "JUNGLE"): "tank", (90, "TOP"): "mage", (90, "MIDDLE"): "mage"}
# -----------------------------------------------------------------------------

DEFAULT_INSTALL_DIRS = [
    r"C:\Riot Games\League of Legends",
    r"D:\Riot Games\League of Legends",
    r"E:\Riot Games\League of Legends",
    r"C:\Program Files\Riot Games\League of Legends",
    r"C:\Program Files (x86)\Riot Games\League of Legends",
    "/Applications/League of Legends.app/Contents/LoL",
]

# De client gebruikt een zelfondertekend certificaat op localhost,
# daarom wordt de certificaatcontrole hier uitgeschakeld (alleen voor 127.0.0.1).
SSL_CTX = ssl.create_default_context()
SSL_CTX.check_hostname = False
SSL_CTX.verify_mode = ssl.CERT_NONE
try:
    SSL_CTX.set_ciphers("DEFAULT:@SECLEVEL=0")
except ssl.SSLError:
    pass

# Proxy/VPN-instellingen van Windows NIET gebruiken: de client draait op je
# eigen pc (127.0.0.1) en een proxy zou de verbinding laten mislukken.
OPENER = urllib.request.build_opener(
    urllib.request.ProxyHandler({}),
    urllib.request.HTTPSHandler(context=SSL_CTX),
)

OK = (200, 201, 204)


def log(msg: str, cat=None, kind=None, card=None) -> None:
    """Schrijft een melding naar het logboek.

    cat  = label in het logboek: accept, ban, pick, spells, runes, swap of system
    kind = kleur/status: success, error, warn, hl (belangrijk) of info
    card = dashboardkaart die de melding toont (standaard afgeleid van cat; "" = geen)
    """
    stamp = f"{datetime.now():%H:%M:%S}"
    try:
        print(f"[{stamp}] {msg}", flush=True)
    except (OSError, ValueError, UnicodeEncodeError):
        pass
    UI.add_log(stamp, msg, cat, kind, card)


# ---- Dashboard-status ----------------------------------------------------------

def classify_log(msg):
    low = msg.lower()
    if "✔" in msg:
        return "success"
    if any(w in low for w in ("mislukt", "fout", "verbroken", "niet gevonden", "lukt niet",
                              "lukt nog niet", "geef het op", "traceback")):
        return "error"
    if any(w in low for w in ("kies zelf", "blijf eraf", "bezet", "doet niets", "bant niets",
                              "staat nu uit", "laat het zo", "terug als actieve", "afgewezen",
                              "ik wijs het")):
        return "warn"
    if any(w in msg for w in ("Jouw", "Match gevonden", "Verbonden", "Champ select")):
        return "hl"
    return "info"


def log_category(msg):
    """Soort melding voor het logboek (bepaalt het gekleurde label)."""
    low = msg.lower()
    if low.startswith("champ select"):
        return "system"
    if "wissel" in low:
        return "swap"
    if low.startswith("runes") or "tegenstander" in low or "op.gg" in low or low.startswith("udyr"):
        return "runes"
    card = card_for_log(msg)
    if card in ("accept", "ban", "pick"):
        return card
    if low.startswith("summoners"):
        return "pick"
    return "system"


def card_for_log(msg):
    low = msg.lower()
    if low.startswith("champ select"):
        return None
    if "wissel" in low:
        return "pick"
    if "accept" in low or "match gevonden" in low:
        return "accept"
    if low.startswith("runes") or "tegenstander" in low:
        return "runes"
    if "(pick)" in low or "pick-beurt" in low or "-> pick:" in low or "gelocked" in low \
            or "kies zelf" in low or "je pick" in low:
        return "pick"
    if "ban" in low:
        return "ban"
    return None


class UIState:
    CARDS = ("accept", "ban", "pick", "runes")

    def __init__(self):
        self.lock = threading.Lock()
        self.logs = []
        self.next_id = 1
        self.creds = None
        self.stop_event = threading.Event()
        self.last_poll = 0.0
        self.closed_at = None
        self.browser = None
        self.bot = None               # de champ select-bot (voor hoveren vanuit het dashboard)
        self.s = {"connected": False, "conn_msg": "Zoeken naar de League-client...",
                  "port": None, "phase": None, "accepted": 0, "games": 0,
                  "started": time.time(), "queue": None,
                  "cards": {k: {"text": "", "kind": "info", "t": 0} for k in self.CARDS},
                  "ban_champ": None, "pick_champ": None, "runes": None, "role": None,
                  "cs": None, "live": None, "matchup": None, "suggest": None, "my_champ": None,
                  "report": None, "intel": None, "banadv": None, "gametips": None, "pickplan": None,
                  "post_state": None}

    def set(self, **kw):
        with self.lock:
            self.s.update(kw)

    def set_phase(self, phase):
        with self.lock:
            old = self.s["phase"]
            if phase == "InProgress" and old != "InProgress":
                self.s["games"] += 1
            if phase == "ChampSelect" and old != "ChampSelect":
                self.s.update(ban_champ=None, pick_champ=None, runes=None, role=None, cs=None, live=None,
                              matchup=None, suggest=None, my_champ=None, report=None, intel=None,
                              banadv=None, gametips=None, pickplan=None)
                for k in ("ban", "pick", "runes"):
                    self.s["cards"][k] = {"text": "", "kind": "info", "t": 0}
            self.s["phase"] = phase

    def add_log(self, stamp, msg, cat=None, kind=None, card=None):
        kind = kind or classify_log(msg)
        cat = cat or log_category(msg)
        if card is None:
            card = cat if cat in self.CARDS else ("pick" if cat == "swap" else None)
        with self.lock:
            self.logs.append({"id": self.next_id, "t": stamp, "msg": msg, "kind": kind, "cat": cat})
            self.next_id += 1
            del self.logs[:-500]
            if card:
                self.s["cards"][card] = {"text": msg.split("\n")[0], "kind": kind, "t": time.time()}

    def snapshot(self, since):
        with self.lock:
            data = json.loads(json.dumps(self.s))
            data["logs"] = [l for l in self.logs if l["id"] > since]
        data["now"] = time.time()
        data["store"] = dict(STORE_PROBLEM) if STORE_PROBLEM["msg"] else None
        data["features"] = {"accept": AUTO_ACCEPT_ENABLED, "ban": AUTO_BAN_ENABLED,
                            "pick": AUTO_PICK_ENABLED, "runes": AUTO_RUNES_ENABLED}
        pers = {}
        if BAN_SOURCE == "personal":
            for r in BAN_PRIORITY:
                try:
                    pers[r] = {c["id"] for c in personal_bans(r)}
                except Exception:
                    pers[r] = set()
        data["lists"] = {"ban_by_role": {r: [{"id": c, "name": n, "p": c in pers.get(r, ())} for c, n in ban_list(r)[:6]]
                                         for r in BAN_PRIORITY},
                         "spell_icons_by_role": {r: [SPELL_ICONS.get(x) for x in spells_for(lst[0][0] if lst else 0, r)]
                                                 for r, lst in PICK_PRIORITY.items()} if AUTO_SPELLS_ENABLED else {},
                         "pick_by_role": {r: [{"id": c, "name": n} for c, n in lst]
                                          for r, lst in PICK_PRIORITY.items()},
                         "spells_by_role": {r: [SPELL_NAMES.get(x, x) for x in spells_for(lst[0][0] if lst else 0, r)]
                                            for r, lst in PICK_PRIORITY.items()} if AUTO_SPELLS_ENABLED else {},
                         # overzicht: standaard D/F per rol (aan te passen) + champions met eigen spells
                         "role_spells": {r: list(spells_for(0, r)) for r in PICK_PRIORITY},
                         "spell_icons": {str(k): SPELL_ICONS.get(k) for k in SPELL_NAMES},
                         "spell_custom": {r: [n for c, n in lst if spells_for(c, r) != spells_for(0, r)][:6]
                                          for r, lst in PICK_PRIORITY.items()},
                         "squad": [{"id": c, "name": n, "y": art_y(c, y)} for c, n, y in DESIGN_CHAMPIONS]}
        data["accent"] = ACCENT_ENABLED
        data["queue_roles"] = queue_roles()
        data["items_on"] = ITEM_SETS_ENABLED
        data["ban_source"] = BAN_SOURCE
        data["pick_mode"] = dict(PICK_MODE)
        data["learn_mode"] = LEARN_MODE
        data["notify"] = notify_payload()
        data["art_rotate"] = ART_ROTATE_SECONDS
        data["videos"] = VIDEOS_ENABLED
        data["showcase_rotate"] = SHOWCASE_ROTATE_SECONDS
        data["settings"] = {"lock_at": LOCK_WHEN_SECONDS_LEFT, "ban_lock_at": BAN_LOCK_WHEN_SECONDS_LEFT,
                            "ban_hover_at": BAN_HOVER_WHEN_SECONDS_LEFT, "pick_delay": PICK_HOVER_DELAY}
        return data


UI = UIState()


# ---- Inloggegevens van de client vinden --------------------------------------

def creds_from_lockfile(install_dirs):
    """Leest 'lockfile' in de League-map: naam:pid:poort:wachtwoord:protocol"""
    for d in install_dirs:
        lockfile = Path(d) / "lockfile"
        try:
            parts = lockfile.read_text(encoding="utf-8").strip().split(":")
            if len(parts) >= 5:
                return {"port": parts[2], "password": parts[3]}
        except (OSError, UnicodeDecodeError):
            continue
    return None


def creds_from_process():
    """Leest poort en token uit de opstartparameters van LeagueClientUx."""
    try:
        if os.name == "nt":
            cmd = [
                "powershell", "-NoProfile", "-Command",
                "Get-CimInstance Win32_Process -Filter \"name='LeagueClientUx.exe'\" "
                "| Select-Object -ExpandProperty CommandLine",
            ]
            out = subprocess.run(
                cmd, capture_output=True, text=True, timeout=10,
                creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
            ).stdout
        else:
            out = subprocess.run(
                ["ps", "-A", "-o", "command"], capture_output=True, text=True, timeout=10
            ).stdout
    except (OSError, subprocess.SubprocessError):
        return None

    port = re.search(r"--app-port=(\d+)", out or "")
    token = re.search(r"--remoting-auth-token=([\w-]+)", out or "")
    if port and token:
        return {"port": port.group(1), "password": token.group(1)}
    return None


def find_credentials(install_dirs):
    """Geeft een lijst met mogelijke inloggegevens (proces en lockfile)."""
    found = []
    for c in (creds_from_process(), creds_from_lockfile(install_dirs)):
        if c and c not in found:
            found.append(c)
    return found


# ---- Praten met de client ---------------------------------------------------

def lcu_request(creds, method, path, body=None):
    """Geeft (statuscode, json-data) terug. Gooit ConnectionError als de client weg is."""
    url = f"https://127.0.0.1:{creds['port']}{path}"
    auth = base64.b64encode(f"riot:{creds['password']}".encode()).decode()
    headers = {"Authorization": f"Basic {auth}", "Accept": "application/json"}
    data = None
    if body is not None:
        data = json.dumps(body).encode()
        headers["Content-Type"] = "application/json"
    elif method in ("POST", "PUT", "PATCH"):
        data = b""
    req = urllib.request.Request(url, data=data, method=method, headers=headers)
    try:
        with OPENER.open(req, timeout=5) as resp:
            raw = resp.read()
            try:
                return resp.status, (json.loads(raw) if raw else None)
            except ValueError:
                return resp.status, None
    except urllib.error.HTTPError as e:
        return e.code, None
    except (urllib.error.URLError, OSError) as e:
        raise ConnectionError(str(e)) from e


def lcu_raw(creds, path):
    """Haalt ruwe bytes op (bijv. een champion-icoon). Geeft (status, bytes)."""
    url = f"https://127.0.0.1:{creds['port']}{path}"
    auth = base64.b64encode(f"riot:{creds['password']}".encode()).decode()
    req = urllib.request.Request(url, headers={"Authorization": f"Basic {auth}"})
    try:
        with OPENER.open(req, timeout=5) as resp:
            return resp.status, resp.read()
    except urllib.error.HTTPError as e:
        return e.code, b""
    except (urllib.error.URLError, OSError):
        return 0, b""


def connect(install_dirs):
    """Probeert alle gevonden gegevens; geeft (creds, None) of (None, foutmelding)."""
    candidates = find_credentials(install_dirs)
    if not candidates:
        return None, None
    last_error = None
    for c in candidates:
        try:
            status, _ = lcu_request(c, "GET", "/lol-gameflow/v1/gameflow-phase")
        except ConnectionError as e:
            last_error = f"poort {c['port']}: {e}"
            continue
        if status == 401:
            last_error = f"poort {c['port']}: wachtwoord geweigerd (401)"
            continue
        return c, None
    return None, last_error


def get_queue_id(creds):
    """Queue-id van de huidige game, of None als die (nog) niet bekend is."""
    status, data = lcu_request(creds, "GET", "/lol-gameflow/v1/session")
    if status == 200 and isinstance(data, dict):
        qid = (data.get("gameData") or {}).get("queue", {}).get("id")
        if isinstance(qid, int) and qid > 0:
            return qid
    status, data = lcu_request(creds, "GET", "/lol-lobby/v2/lobby")
    if status == 200 and isinstance(data, dict):
        qid = (data.get("gameConfig") or {}).get("queueId")
        if isinstance(qid, int) and qid > 0:
            return qid
    return None


# ---- Rollen & runes ---------------------------------------------------------

ROLES = ["TOP", "JUNGLE", "MIDDLE", "BOTTOM", "UTILITY"]
LCU_ROLE = {"top": "TOP", "jungle": "JUNGLE", "middle": "MIDDLE", "mid": "MIDDLE",
            "bottom": "BOTTOM", "utility": "UTILITY", "support": "UTILITY"}
ROLE_NL = {"TOP": "top", "JUNGLE": "jungle", "MIDDLE": "mid", "BOTTOM": "bot", "UTILITY": "support"}
PROFILE_NL = {"poke_mage": "ranged AP-mage", "assassin": "assassin",
              "melee_fighter": "melee fighter", "ranged_ad": "ranged AD", "tank": "tank",
              "default": "onbekend type", "artillery": "artillery-mage"}

ROLE_RATES_URL = "https://cdn.merakianalytics.com/riot/lol/resources/latest/en-US/championrates.json"
ROLE_CACHE = SYS_DIR / "champion_roles_cache.json"
ROLE_RATES = {}          # champion-id -> {ROL: kans 0..1}
class LRU:
    """Cache met een maximum (aantal en eventueel bytes). Vol? Dan gaat het langst ongebruikte eruit."""

    def __init__(self, max_items=100, max_bytes=None):
        self.d, self.max_items, self.max_bytes, self.bytes = OrderedDict(), max_items, max_bytes, 0
        self.lock = threading.Lock()

    @staticmethod
    def _size(v):
        return len(v) if isinstance(v, (bytes, bytearray)) else 0

    def get(self, k, default=None):
        with self.lock:
            if k not in self.d:
                return default
            self.d.move_to_end(k)
            return self.d[k]

    def __contains__(self, k):
        with self.lock:
            return k in self.d

    def __getitem__(self, k):
        v = self.get(k, _MISSING)
        if v is _MISSING:
            raise KeyError(k)
        return v

    def __setitem__(self, k, v):
        with self.lock:
            if k in self.d:
                self.bytes -= self._size(self.d.pop(k))
            self.d[k] = v
            self.bytes += self._size(v)
            while len(self.d) > 1 and (len(self.d) > self.max_items or
                                       (self.max_bytes and self.bytes > self.max_bytes)):
                _, old = self.d.popitem(last=False)
                self.bytes -= self._size(old)

    def __len__(self):
        return len(self.d)

    def clear(self):
        with self.lock:
            self.d.clear()
            self.bytes = 0


_MISSING = object()
CHAMP_INFO_CACHE = LRU(60)    # champion-id -> gegevens uit de client

# Schatting als er geen statistieken zijn: op basis van het champion-type uit de client.
TAG_ROLE_GUESS = {
    "marksman": {"BOTTOM": 0.8, "MIDDLE": 0.1, "TOP": 0.1},
    "support": {"UTILITY": 0.8, "MIDDLE": 0.1},
    "mage": {"MIDDLE": 0.6, "UTILITY": 0.25, "TOP": 0.1, "BOTTOM": 0.05},
    "assassin": {"MIDDLE": 0.55, "JUNGLE": 0.35, "TOP": 0.1},
    "fighter": {"TOP": 0.55, "JUNGLE": 0.35, "MIDDLE": 0.1},
    "tank": {"TOP": 0.45, "UTILITY": 0.3, "JUNGLE": 0.25},
}


def load_role_rates():
    """Laadt per champion hoe vaak die in elke rol gespeeld wordt (online, met cache)."""
    global ROLE_RATES
    data, source = None, None
    try:
        if ROLE_CACHE.exists() and time.time() - ROLE_CACHE.stat().st_mtime < 7 * 86400:
            data, source = json.loads(ROLE_CACHE.read_text(encoding="utf-8")), "cache"
    except (OSError, ValueError):
        data = None
    if data is None:
        try:
            # gewone internetverbinding (met je normale proxy/VPN-instellingen)
            with urllib.request.urlopen(ROLE_RATES_URL, timeout=8) as r:
                raw = r.read()
            data, source = json.loads(raw), "online"
            try:
                ROLE_CACHE.write_bytes(raw)
            except OSError:
                pass
        except Exception:
            try:
                data, source = json.loads(ROLE_CACHE.read_text(encoding="utf-8")), "oude cache"
            except (OSError, ValueError):
                data = None
    if not isinstance(data, dict):
        log(tr('Kon rol-statistieken niet laden -> ik schat rollen op basis van het champion-type.'), cat="runes", kind="warn", card="")
        return
    rates = {}
    for key, val in (data.get("data") or {}).items():
        try:
            cid = int(key)
            vals = {r: float(((val or {}).get(r) or {}).get("playRate") or 0) for r in ROLES}
        except (ValueError, TypeError, AttributeError):
            continue
        total = sum(vals.values())
        if total > 0:
            rates[cid] = {r: vals[r] / total for r in ROLES}
    ROLE_RATES = rates
    log(tr('Rol-statistieken geladen ({p0}, patch {p1}, {p2} champions).', p0=source, p1=data.get('patch', '?'), p2=len(rates)), cat="runes", kind="info", card="")


def champ_info(creds, cid):
    cached = CHAMP_INFO_CACHE.get(cid)
    if cached is not None:
        return cached
    info = {}
    st, data = lcu_request(creds, "GET", f"/lol-game-data/assets/v1/champions/{cid}.json")
    if st == 200 and isinstance(data, dict):
        info = data
        CHAMP_INFO_CACHE[cid] = info
    return info


# Actuele rolverdeling van OP.GG (role_rate = deel van de games van een champion in die rol).
# Gaat voor op de Meraki-lijst, die vaak een aantal patches achterloopt.
OPGG_LANES = {"top": "TOP", "jungle": "JUNGLE", "mid": "MIDDLE", "adc": "BOTTOM", "support": "UTILITY"}
OPGG_ROLE_CACHE = SYS_DIR / "champion_roles_opgg.json"
OPGG_ROLE_RATES = {}     # genormaliseerde championnaam of "#id" -> {ROL: kans 0..1}


def norm_name(v):
    return re.sub(r"[^a-z0-9]", "", str(v or "").lower())


def parse_lane_meta(body):
    """Haalt uit een OP.GG-antwoord (lol_list_lane_meta_champions) per champion de role_rate per rol."""
    found = None
    dec = json.JSONDecoder()
    for m in re.finditer(r"\{", body or ""):
        try:
            obj, _ = dec.raw_decode(body, m.start())
        except ValueError:
            continue
        pos = ((obj.get("data") or {}).get("positions") if isinstance(obj, dict) else None)
        if isinstance(pos, dict) and pos:
            found = pos
            break
    if not found:
        found = parse_compact_lanes(body)
    out = {}
    for lane, lst in (found or {}).items():
        role = OPGG_LANES.get(str(lane).lower())
        if not role or not isinstance(lst, list):
            continue
        for row in lst:
            if not isinstance(row, dict):
                continue
            ch = row.get("champion")
            keys = []
            if isinstance(ch, dict):
                if ch.get("id") is not None:
                    keys.append(f"#{ch['id']}")
                keys += [norm_name(ch.get(k)) for k in ("name", "key", "alias") if ch.get(k)]
            elif isinstance(ch, int):
                keys.append(f"#{ch}")
            elif ch:
                keys.append(norm_name(ch))
            try:
                rate = float(row.get("role_rate") or 0)
            except (TypeError, ValueError):
                continue
            if rate > 1.5:
                rate /= 100.0                   # voor het geval het als percentage komt
            for k in keys:
                if k:
                    out.setdefault(k, {})[role] = rate
    return out


def parse_compact_lanes(body):
    """OP.GG's compacte notatie, bijv.:
        class Positions: top,mid,jungle,adc,support
        class Top: champion,play,role_rate
        LolListLaneMetaChampions(Data(Positions([Top("Malphite",129361,0.8),...],[...],...)))
    Geeft {lane: [{champion, play, role_rate}, ...]}."""
    text = body or ""
    m = re.search(r"class Positions:\s*([\w,\s]+?)\s*$", text, re.M)
    if not m:
        return None
    lanes = [x.strip() for x in m.group(1).split(",") if x.strip()]
    fields = {}
    for cm in re.finditer(r"^class (\w+):\s*([\w,]+)\s*$", text, re.M):
        fields[cm.group(1)] = cm.group(2).split(",")
    start = text.find("Positions(", m.end())
    if start < 0:
        return None
    # de lijsten [ ... ] direct binnen Positions( ... ), in dezelfde volgorde als de lanes
    groups, depth, cur, in_str, esc = [], 0, None, False, False
    for i in range(start + len("Positions("), len(text)):
        ch = text[i]
        if in_str:
            esc = (ch == "\\" and not esc)
            if ch == '"' and not esc:
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch == "[":
            depth += 1
            if depth == 1:
                cur = i + 1
        elif ch == "]":
            depth -= 1
            if depth == 0 and cur is not None:
                groups.append(text[cur:i])
                cur = None
        elif ch == ")" and depth == 0:
            break
    item = re.compile(r'(\w+)\(((?:"(?:[^"\\]|\\.)*"|[^()])*)\)')
    value = re.compile(r'"((?:[^"\\]|\\.)*)"|([-\d.eE]+|True|False|None)')
    out = {}
    for lane, grp in zip(lanes, groups):
        rows = []
        for im in item.finditer(grp):
            names = fields.get(im.group(1)) or ["champion", "play", "role_rate"]
            vals = [v.group(1) if v.group(1) is not None else v.group(2) for v in value.finditer(im.group(2))]
            row = dict(zip(names, vals))
            if row.get("champion") is not None:
                rows.append(row)
        out[lane] = rows
    return out or None


def load_opgg_role_rates():
    """Haalt de actuele rolverdeling op bij OP.GG (cache 12 uur, anders de oude cache)."""
    global OPGG_ROLE_RATES
    data, source = None, None
    try:
        if OPGG_ROLE_CACHE.exists() and time.time() - OPGG_ROLE_CACHE.stat().st_mtime < 12 * 3600:
            data, source = json.loads(OPGG_ROLE_CACHE.read_text(encoding="utf-8")), "cache"
    except (OSError, ValueError):
        data = None
    if not data:
        try:
            OPGG.ensure()
            fields = [f"data.positions.{lane}[].{{champion,role_rate,play}}" for lane in OPGG_LANES]
            ok, body = OPGG.call("lol_list_lane_meta_champions",
                                 {"position": "all", "lang": "en_US", "desired_output_fields": fields,
                                  "client_app": f"FritzAutopilot/{APP_VERSION}"})
            data = parse_lane_meta(body) if ok else None
            if data:
                source = "online"
                try:
                    OPGG_ROLE_CACHE.write_text(json.dumps(data), encoding="utf-8")
                except OSError:
                    pass
        except Exception:
            data = None
        if not data:
            try:
                data, source = json.loads(OPGG_ROLE_CACHE.read_text(encoding="utf-8")), "oude cache"
            except (OSError, ValueError):
                data = None
    if data:
        OPGG_ROLE_RATES = data
        champs = len({k for k in data if not k.startswith("#")}) or len(data)
        log(tr('Actuele rol-statistieken van OP.GG geladen ({p0}, {p1} champions).', p0=source, p1=champs),
            cat="runes", kind="info", card="")
    else:
        log(tr('OP.GG-rolstatistieken niet beschikbaar -> ik gebruik de oudere lijst.'), cat="runes", kind="warn", card="")


def tag_guess(info):
    tags = [str(t).lower() for t in (info.get("roles") or [])]
    probs = {r: 0.02 for r in ROLES}
    for i, tag in enumerate(tags[:2]):              # hoofdtype telt zwaarder dan het tweede type
        for role, p in TAG_ROLE_GUESS.get(tag, {}).items():
            probs[role] += p * (1.0 if i == 0 else 0.5)
    total = sum(probs.values())
    return {r: probs[r] / total for r in ROLES}


def role_probs(cid, info):
    """Kans per rol voor een champion: OP.GG (actueel) > Meraki (ouder) > champion-type.
    Er gaat altijd een klein beetje 'type'-kans mee, zodat een champion nooit precies 0% krijgt
    voor een rol die bij hem past (bijv. een nieuwe jungle-pick die in oude cijfers ontbreekt)."""
    guess = tag_guess(info)
    op = OPGG_ROLE_RATES.get(f"#{cid}")
    for k in (info.get("alias"), info.get("name")):
        op = op or OPGG_ROLE_RATES.get(norm_name(k))
    if op and sum(op.values()) > 0:
        total = sum(op.values())
        return {r: 0.92 * op.get(r, 0) / total + 0.08 * guess[r] for r in ROLES}
    if cid in ROLE_RATES:
        return {r: 0.85 * ROLE_RATES[cid][r] + 0.15 * guess[r] for r in ROLES}
    return guess


# Zelf gekozen lane-tegenstander (Live-tabblad): die champion staat vast in jouw rol, de rest verdeelt Fritz.
OPP_PICK = {"cid": 0, "role": None, "v": 0}


def set_opp_pick(cid, role):
    OPP_PICK.update(cid=cid or 0, role=role if cid else None, v=OPP_PICK["v"] + 1)


def assign_roles_plain(champs, fixed):
    """Rolverdeling zonder zelf gekozen tegenstander (voor je eigen team)."""
    free_champs = [c for c in champs if c not in fixed]
    free_roles = [r for r in ROLES if r not in fixed.values()]
    best_score, best = None, {}
    for perm in permutations(free_roles, min(len(free_champs), len(free_roles))):
        score = sum(math.log(max((champs[c] or {}).get(r, 0), 1e-4)) for c, r in zip(free_champs, perm))
        if best_score is None or score > best_score:
            best_score, best = score, dict(zip(free_champs, perm))
    best.update(fixed)
    return best


def assign_roles(enemies, fixed):
    """enemies: {cid: kansen}. fixed: {cid: rol} (als de client de rol al geeft).
    Kiest de rolverdeling met de hoogste totale kans (alle combinaties geprobeerd)."""
    oc, orole = OPP_PICK["cid"], OPP_PICK["role"]
    if oc and orole and oc in enemies:
        fixed = {c: r for c, r in fixed.items() if r != orole}
        fixed[oc] = orole
    free_champs = [c for c in enemies if c not in fixed]
    free_roles = [r for r in ROLES if r not in fixed.values()]
    best_score, best = None, {}
    for perm in permutations(free_roles, min(len(free_champs), len(free_roles))):
        score = sum(math.log(max(enemies[c][r], 1e-4)) for c, r in zip(free_champs, perm))
        if best_score is None or score > best_score:
            best_score, best = score, dict(zip(free_champs, perm))
    best.update(fixed)
    return best


def classify(info):
    """Type tegenstander op basis van de champion-gegevens uit de client."""
    tags = [str(t).lower() for t in (info.get("roles") or [])]
    mapping = {"marksman": "ranged_ad", "assassin": "assassin", "mage": "poke_mage",
               "fighter": "melee_fighter", "tank": "tank"}
    for t in tags:              # eerste (hoofd)type telt het zwaarst
        if t in mapping:
            return mapping[t]
    return "default"


DEFAULT_SHARD_ROWS = [[5008, 5005, 5007], [5008, 5010, 5001], [5011, 5013, 5001]]


def build_perk_ids(page, styles):
    """Maakt de 9 rune-id's en controleert ze tegen de runebomen uit de client."""
    def ids(lst):
        return [x if isinstance(x, int) else (x or {}).get("id") for x in (lst or [])]

    shard_rows = DEFAULT_SHARD_ROWS
    by_id = {st.get("id"): st for st in styles or [] if isinstance(st, dict)}
    prim, sec = by_id.get(page["primary"]), by_id.get(page["secondary"])
    if prim and sec:
        p_slots = [ids(sl.get("perks")) for sl in prim.get("slots") or []
                   if "statmod" not in str(sl.get("type", "")).lower()]
        s_slots = [ids(sl.get("perks")) for sl in sec.get("slots") or []
                   if "statmod" not in str(sl.get("type", "")).lower()]
        stat_rows = [ids(sl.get("perks")) for sl in prim.get("slots") or []
                     if "statmod" in str(sl.get("type", "")).lower()]
        if len(p_slots) >= 4 and len(s_slots) >= 4:
            for i, perk in enumerate(page["perks"]):
                if perk not in p_slots[i]:
                    return None, f"rune {perk} past niet in rij {i + 1} van boom {page['primary']}"
            rows = [next((i for i in range(1, 4) if perk in s_slots[i]), None) for perk in page["sub"]]
            if None in rows or rows[0] == rows[1]:
                return None, f"secundaire runes {page['sub']} passen niet in boom {page['secondary']}"
        if len(stat_rows) == 3:
            shard_rows = stat_rows
    elif styles:
        return None, "runeboom bestaat niet in de client"

    shards = []
    for i, row in enumerate(shard_rows):
        if page.get("shard_ids") and len(page["shard_ids"]) == 3:
            want = page["shard_ids"][i]
        else:
            want = SHARD_IDS.get(page["shards"][i])
        shards.append(want if want in row else row[0])
    return page["perks"] + page["sub"] + shards, None


def choose_page_to_overwrite(editable):
    """Kiest welke bestaande pagina AutoRunes wordt als alles bezet is."""
    if not editable:
        return None
    if RUNE_OVERWRITE_PAGE_NAME:
        chosen = next((p for p in editable
                       if str(p.get("name", "")).strip().lower()
                       == RUNE_OVERWRITE_PAGE_NAME.strip().lower()), None)
        if chosen:
            return chosen
    not_active = [p for p in editable if not p.get("current")] or editable
    return min(not_active, key=lambda p: p.get("lastModified") or 0)


def apply_rune_page(creds, name, primary, secondary, perk_ids):
    """Zet een eigen 'AutoRunes'-pagina en maakt die actief. Geeft (gelukt, melding)."""
    body = {"name": name[:25], "primaryStyleId": primary, "subStyleId": secondary,
            "selectedPerkIds": perk_ids, "current": True}
    st, pages = lcu_request(creds, "GET", "/lol-perks/v1/pages")
    pages = [p for p in pages if isinstance(p, dict)] if isinstance(pages, list) else []
    own = next((p for p in pages if str(p.get("name", "")).startswith(RUNE_PAGE_PREFIX)
                and p.get("isEditable", True)), None)
    page_id = None
    if own:
        updated = dict(own)
        updated.update(body)
        st, _ = lcu_request(creds, "PUT", f"/lol-perks/v1/pages/{own.get('id')}", updated)
        if st in OK:
            page_id = own.get("id")
        else:
            lcu_request(creds, "DELETE", f"/lol-perks/v1/pages/{own.get('id')}")
    if page_id is None:
        st, inv = lcu_request(creds, "GET", "/lol-perks/v1/inventory")
        owned = inv.get("ownedPageCount") if isinstance(inv, dict) else None
        editable = [p for p in pages if p.get("isEditable") and not p.get("isTempAutoPage")
                    and p is not own]
        full = isinstance(owned, int) and len(editable) >= owned
        if not full:
            st, new = lcu_request(creds, "POST", "/lol-perks/v1/pages", body)
            if st in OK and isinstance(new, dict):
                page_id = new.get("id")
        if page_id is None:
            if not RUNE_OVERWRITE_WHEN_FULL:
                return False, (f"geen vrije runepagina. Hernoem één van je runepagina's zodat "
                               f"de naam begint met '{RUNE_PAGE_PREFIX}'."), None
            victim = choose_page_to_overwrite(editable)
            if victim is None:
                return False, "geen runepagina gevonden die de app mag aanpassen", None
            log(tr("Runes: alle runepagina's zijn bezet -> ik maak van je pagina '{p0}' de AutoRunes-pagina.", p0=victim.get('name')), cat="runes", kind="warn")
            updated = dict(victim)
            updated.update(body)
            st, _ = lcu_request(creds, "PUT", f"/lol-perks/v1/pages/{victim.get('id')}", updated)
            if st in OK:
                page_id = victim.get("id")
            else:
                lcu_request(creds, "DELETE", f"/lol-perks/v1/pages/{victim.get('id')}")
                st, new = lcu_request(creds, "POST", "/lol-perks/v1/pages", body)
                if st not in OK or not isinstance(new, dict):
                    return False, f"pagina '{victim.get('name')}' aanpassen mislukt (status {st})", None
                page_id = new.get("id")
    if page_id is not None:
        st_cur, _ = lcu_request(creds, "PUT", "/lol-perks/v1/currentpage", page_id)
        if st_cur not in OK:
            log(tr('Runes: actieve pagina wisselen gaf status {p0}.', p0=st_cur), cat="runes", kind="error")
    st, cur = lcu_request(creds, "GET", "/lol-perks/v1/currentpage")
    if st == 200 and isinstance(cur, dict) and cur.get("selectedPerkIds") == perk_ids:
        return True, None, cur.get("id", page_id)
    if st == 200 and isinstance(cur, dict):
        return False, (f"de pagina is opgeslagen, maar de actieve pagina is nog "
                       f"'{cur.get('name')}'"), page_id
    return True, None, page_id


# ---- Online runes via OP.GG -------------------------------------------------
# OP.GG biedt een openbare koppeling (MCP, https://mcp-api.op.gg/mcp). De app vraagt
# eerst op welke gegevens die verwacht en vult die zelf in; daarna zoekt de app in het
# antwoord een geldige runepagina en controleert die tegen de runebomen van je client.

ROLE_WORDS = {"TOP": ["top"], "JUNGLE": ["jungle", "jg"], "MIDDLE": ["mid", "middle"],
              "BOTTOM": ["adc", "bottom", "bot", "ad_carry"], "UTILITY": ["support", "utility", "sup"]}
OPP_WORDS = ("opponent", "enemy", "versus", "vs", "target", "counter", "against", "other")
DIAG_TOOLS = DIAG_DIR / "opgg_tools.json"
DIAG_RESPONSE = DIAG_DIR / "opgg_laatste_antwoord.txt"


def _norm(x):
    return re.sub(r"[^a-z0-9]", "", str(x).lower())


def _enum_pick(enum, wanted):
    by_norm = {_norm(e): e for e in enum}
    for w in wanted:
        if _norm(w) in by_norm:
            return by_norm[_norm(w)]
    for w in wanted:
        for k, e in by_norm.items():
            if _norm(w) and _norm(w) in k:
                return e
    return None


def champion_variants(info, cid):
    """Mogelijke schrijfwijzen van een championnaam (LEE_SIN, LEESIN, LeeSin, Lee Sin)."""
    alias, name = (info or {}).get("alias") or "", (info or {}).get("name") or ""
    out = []
    for v in (re.sub(r"[^A-Za-z0-9]+", "_", name).strip("_").upper(), alias.upper(), alias, name):
        if v and v not in out:
            out.append(v)
    return out or [str(cid)]


class OPGGClient:
    def __init__(self):
        self.session = None
        self.tools = None
        self.lock = threading.Lock()
        self.next_id = 1

    def _post(self, payload, timeout=10):
        headers = {"Content-Type": "application/json",
                   "Accept": "application/json, text/event-stream",
                   "MCP-Protocol-Version": "2025-06-18",
                   "User-Agent": f"LoL-Autopilot/{APP_VERSION}"}
        if self.session:
            headers["Mcp-Session-Id"] = self.session
        req = urllib.request.Request(OPGG_MCP_URL, data=json.dumps(payload).encode(),
                                     headers=headers, method="POST")
        with urllib.request.urlopen(req, timeout=timeout) as r:   # normale internetverbinding
            sid = r.headers.get("Mcp-Session-Id")
            if sid:
                self.session = sid
            ctype = r.headers.get("Content-Type") or ""
            raw = r.read().decode("utf-8", "replace")
        if not raw.strip():
            return None
        if "event-stream" in ctype or raw.lstrip().startswith(("event:", "data:", ":")):
            msgs = []
            for line in raw.splitlines():
                if line.startswith("data:") and line[5:].strip():
                    try:
                        msgs.append(json.loads(line[5:].strip()))
                    except ValueError:
                        pass
            for m in msgs:
                if isinstance(m, dict) and m.get("id") == payload.get("id"):
                    return m
            return msgs[-1] if msgs else None
        return json.loads(raw)

    def _rpc(self, method, params, timeout=10):
        self.next_id += 1
        return self._post({"jsonrpc": "2.0", "id": self.next_id, "method": method,
                           "params": params}, timeout)

    def ensure(self):
        with self.lock:
            if self.tools is not None:
                return
            init = self._rpc("initialize", {"protocolVersion": "2025-06-18", "capabilities": {},
                                            "clientInfo": {"name": "lol-autopilot",
                                                           "version": APP_VERSION}})
            if not isinstance(init, dict) or "result" not in init:
                raise RuntimeError(f"OP.GG-verbinding geweigerd: {str(init)[:200]}")
            try:
                self._post({"jsonrpc": "2.0", "method": "notifications/initialized"}, 5)
            except Exception:
                pass
            lst = self._rpc("tools/list", {})
            tools = ((lst or {}).get("result") or {}).get("tools") or []
            self.tools = {t.get("name"): t for t in tools if isinstance(t, dict)}
            try:
                DIAG_TOOLS.write_text(json.dumps(tools, indent=2), encoding="utf-8")
            except OSError:
                pass

    def call(self, name, args):
        resp = self._rpc("tools/call", {"name": name, "arguments": args}, timeout=15) or {}
        res = resp.get("result") or {}
        texts = [c.get("text", "") for c in res.get("content") or [] if isinstance(c, dict)]
        body = json.dumps(res.get("structuredContent") or {}) + "\n" + "\n".join(texts)
        if resp.get("error"):
            body = json.dumps(resp["error"]) + "\n" + body
        try:
            DIAG_RESPONSE.write_text(f"{name} {json.dumps(args)}\n\n{body[:300000]}", encoding="utf-8")
        except OSError:
            pass
        failed = bool(resp.get("error") or res.get("isError"))
        return (not failed), body

    def _find_tool(self, *words, exclude=()):
        for name, tool in (self.tools or {}).items():
            low = (name or "").lower().replace("-", "_")
            if all(w in low for w in words) and not any(x in low for x in exclude):
                return tool
        return None

    def _build_args(self, tool, champ_names, role, opp_names, fields):
        """Vult de parameters in die OP.GG zelf opgeeft. Geeft None als dat niet lukt."""
        schema = tool.get("inputSchema") or {}
        props, required = schema.get("properties") or {}, set(schema.get("required") or [])
        champ_keys = [k for k in props if "champ" in k.lower()]
        opp_keys = [k for k in champ_keys if any(w in k.lower() for w in OPP_WORDS)]
        mine_keys = [k for k in champ_keys if k not in opp_keys]
        if len(mine_keys) >= 2 and not opp_keys and opp_names:
            opp_keys = [mine_keys.pop()]
        args = {}
        for key, spec in props.items():
            low = key.lower()
            enum = spec.get("enum") or (spec.get("items") or {}).get("enum")
            typ = spec.get("type")
            if key in mine_keys or key in opp_keys:
                names = champ_names if key in mine_keys else opp_names
                if not names:
                    if key in required:
                        return None
                    continue
                if enum:
                    val = _enum_pick(enum, names)
                    if val is None:
                        return None
                    args[key] = val
                elif typ == "integer":
                    continue
                else:
                    args[key] = names[0]
            elif "desired_output" in low or "fields" in low:
                args[key] = fields if typ == "array" else ",".join(fields)
            elif any(w in low for w in ("position", "lane", "role")):
                args[key] = (_enum_pick(enum, ROLE_WORDS[role]) if enum else ROLE_WORDS[role][0])
                if args[key] is None:
                    return None
            elif "mode" in low or "queue" in low:
                args[key] = (_enum_pick(enum, ["ranked", "rank", "solo"]) or enum[0]) if enum else "ranked"
            elif "lang" in low or "locale" in low:
                args[key] = (_enum_pick(enum, ["en_US", "en"]) or enum[0]) if enum else "en_US"
            elif "region" in low:
                if enum:
                    args[key] = _enum_pick(enum, ["global", "all", "world", "kr"]) or enum[0]
                elif key in required:
                    args[key] = "global"
            elif "tier" in low or "rank" in low:
                if enum:
                    args[key] = _enum_pick(enum, ["emerald_plus", "platinum_plus", "all"]) or enum[0]
                elif key in required:
                    args[key] = "emerald_plus"
            elif key in required:
                if enum:
                    args[key] = enum[0]
                elif typ == "boolean":
                    args[key] = False
                else:
                    return None
        return args

    def best_runes(self, champ_info_, champ_id, role, opp_info, opp_id, styles):
        """Zoekt runes voor (champion, rol, tegenstander). Geeft (pagina, bron) of None."""
        self.ensure()
        champ_names = champion_variants(champ_info_, champ_id)
        opp_names = champion_variants(opp_info, opp_id) if opp_id else None
        plans = []
        matchup = self._find_tool("matchup")
        analysis = self._find_tool("champion", "analysis") or self._find_tool("champion_build")
        if matchup and opp_names:
            plans.append((matchup, True))
        if analysis:
            plans.append((analysis, False))
        if not plans:
            raise RuntimeError("OP.GG heeft geen tool voor champion-runes (zie opgg_tools.json)")
        for tool, is_matchup in plans:
            desc = json.dumps(tool.get("inputSchema") or {}) + (tool.get("description") or "")
            field_options = [m for m in re.findall(r"[\w.\[\]{},]*rune[\w.\[\]{},]*", desc)
                             if "." in m][:3]
            field_sets = ([field_options] if field_options else []) + [["data"]]
            variants = champ_names[:3]
            for fields in field_sets:
                for i, cname in enumerate(variants):
                    names = [cname] + [v for v in champ_names if v != cname]
                    opp = None
                    if opp_names:
                        opp = [opp_names[min(i, len(opp_names) - 1)]] + opp_names
                    args = self._build_args(tool, names, role, opp, fields)
                    if args is None:
                        break
                    ok, body = self.call(tool["name"], args)
                    page = find_rune_page(body, styles)
                    if page:
                        src = "OP.GG matchup" if is_matchup else "OP.GG"
                        return page, src
                    if ok:
                        break          # antwoord kwam binnen maar zonder runes: volgende tool
        return None


OPGG = OPGGClient()


def find_rune_page(text, styles):
    """Zoekt in een antwoord de eerste geldige runepagina (keystone, 3 runes, 2 secundair, 3 shards)."""
    pos, stat_rows = {}, []
    for st in styles or []:
        if not isinstance(st, dict):
            continue
        rows = [[x if isinstance(x, int) else (x or {}).get("id") for x in sl.get("perks") or []]
                for sl in st.get("slots") or []]
        types = [str(sl.get("type", "")).lower() for sl in st.get("slots") or []]
        normal = [r for r, t in zip(rows, types) if "statmod" not in t]
        if not stat_rows:
            stat_rows = [r for r, t in zip(rows, types) if "statmod" in t]
        for i, row in enumerate(normal):
            for perk in row:
                pos[perk] = (st.get("id"), i)
    if not pos:
        return None
    stat_rows = stat_rows if len(stat_rows) == 3 else DEFAULT_SHARD_ROWS
    nums = [int(n) for n in re.findall(r"(?<![\d.])\d{4}(?![\d.])", text or "")]
    for idx, first in enumerate(nums):
        if first not in pos or pos[first][1] != 0:
            continue                                  # zoek een keystone
        style = pos[first][0]
        prim, rows_p, sec, sec_style, rows_s, shards = [first], {0}, [], None, set(), []
        for n in nums[idx + 1: idx + 60]:
            if n in pos and pos[n][1] == 0:
                break                                 # volgende keystone: deze pagina is niet compleet
            if len(prim) < 4:
                if n in pos and pos[n][0] == style and pos[n][1] not in rows_p:
                    prim.append(n)
                    rows_p.add(pos[n][1])
                continue
            if len(sec) < 2:
                if n in pos and pos[n][0] != style and pos[n][1] > 0 and \
                        (sec_style in (None, pos[n][0])) and pos[n][1] not in rows_s:
                    sec.append(n)
                    sec_style = pos[n][0]
                    rows_s.add(pos[n][1])
                continue
            if len(shards) < 3 and n in stat_rows[len(shards)]:
                shards.append(n)
                if len(shards) == 3:
                    break
        if len(prim) == 4 and len(sec) == 2:
            page = {"primary": style, "perks": prim, "secondary": sec_style, "sub": sec,
                    "shards": ["adaptive", "adaptive", "health"]}
            if len(shards) == 3:
                page["shard_ids"] = shards
            return page
    return None


def warm_up_opgg():
    if ONLINE_RUNES_ENABLED:
        def run():
            try:
                OPGG.ensure()
            except Exception:
                pass
        threading.Thread(target=run, daemon=True).start()


def effective_tag(info):
    tags = [str(t).lower() for t in (info or {}).get("roles") or []]
    if not tags:
        return ""
    return tags[1] if tags[0] == "support" and len(tags) > 1 else tags[0]


def udyr_style(creds, s, me, enemy_infos):
    """Kiest bruiser / AD / AP voor Udyr jungle op basis van beide teams. Nooit tank."""
    phys = magic = 0.0
    for p in s.get("myTeam") or []:
        if not isinstance(p, dict) or p.get("cellId") == me or not p.get("championId"):
            continue
        dmg = (champ_info(creds, p["championId"]).get("tacticalInfo") or {}).get("damageType", "")
        if dmg == "kPhysical":
            phys += 1
        elif dmg == "kMagic":
            magic += 1
        elif dmg == "kMixed":
            phys += 0.5
            magic += 0.5
    tags = [effective_tag(i) for i in enemy_infos.values()]
    tanks = tags.count("tank")
    frontline = sum(t in ("tank", "fighter") for t in tags)
    squishy = sum(t in ("mage", "marksman", "assassin") for t in tags)
    if phys >= 3 and magic <= 1:
        return "ap", tr('je team heeft al {p0:g} AD-champions', p0=phys)
    if tanks >= 2 and magic <= 1.5:
        return "ap", tr("de tegenstanders hebben {p0} tanks (AP met Liandry's werkt goed tegen veel HP)", p0=tanks)
    if magic >= 3:
        if frontline >= 3:
            return "bruiser", tr('je team heeft al {p0:g} AP-champions en de tegenstanders veel frontline', p0=magic)
        return "ad", tr('je team heeft al {p0:g} AP-champions', p0=magic)
    if squishy >= 3:
        return "ad", tr('de tegenstanders hebben {p0} squishy champions', p0=squishy)
    if frontline >= 3:
        return "bruiser", tr('de tegenstanders hebben {p0} frontline-champions', p0=frontline)
    return "bruiser", tr("beide teams zijn gemengd")


# ---- Live-weergave: champ select en game -----------------------------------

CHAMP_SUMMARY = {}     # champion-id -> {"name", "alias"}
SPELL_ICONS = {}       # summoner spell-id -> icoonpad
NAME_CACHE = LRU(1000)  # summoner-id -> naam
ROLE_MEMORY = {}       # champion-id -> rol (uit champ select, voor de game-weergave)
LIVE_GAME_URL = "https://127.0.0.1:2999/liveclientdata/allgamedata"   # Riot Live Client Data API


def load_static(creds):
    if not CHAMP_SUMMARY:
        st, data = lcu_request(creds, "GET", "/lol-game-data/assets/v1/champion-summary.json")
        if st == 200 and isinstance(data, list):
            for c in data:
                cid, alias = (c.get("id") or -1, c.get("alias") or "") if isinstance(c, dict) else (-1, "")
                # Alleen echte champions. De lijst bevat ook speciale varianten met dezelfde naam
                # (bijv. "Jade_Udyr", id 60077) met een ander icoon; die slaan we over.
                if 0 < cid < 10000 and "_" not in alias:
                    CHAMP_SUMMARY[cid] = {"name": c.get("name") or "", "alias": alias}
    if not SPELL_ICONS:
        st, data = lcu_request(creds, "GET", "/lol-game-data/assets/v1/summoner-spells.json")
        if st == 200 and isinstance(data, list):
            for sp in data:
                if isinstance(sp, dict) and sp.get("iconPath"):
                    SPELL_ICONS[sp.get("id")] = sp["iconPath"]


def champ_display(cid):
    return (CHAMP_SUMMARY.get(cid) or {}).get("name") or ""


def member_name(creds, m, me_cell, fallback):
    name = m.get("gameName") or ""
    if name:
        return name
    sid = m.get("summonerId") or 0
    if m.get("cellId") == me_cell:
        sid = sid or "me"
    if sid in NAME_CACHE:
        return NAME_CACHE.get(sid) or fallback
    found = ""
    try:
        path = ("/lol-summoner/v1/current-summoner" if sid == "me" or m.get("cellId") == me_cell
                else f"/lol-summoner/v1/summoners/{sid}")
        if sid:
            st, data = lcu_request(creds, "GET", path)
            if st == 200 and isinstance(data, dict):
                found = data.get("gameName") or data.get("displayName") or ""
    except ConnectionError:
        raise
    except Exception:
        pass
    if sid:
        NAME_CACHE[sid] = found
    return found or fallback


def phase_seconds_left(timer):
    if not isinstance(timer, dict) or timer.get("isInfinite"):
        return None
    left = (timer.get("adjustedTimeLeftInPhase") or 0) / 1000.0
    internal = timer.get("internalNowInEpochMs")
    if isinstance(internal, (int, float)) and internal > 0:
        lag = time.time() - internal / 1000.0
        if 0 < lag < 30:
            left -= lag
    return max(0.0, left)


def build_cs_view(creds, s):
    """Maakt de champ select-weergave voor het dashboard (zoals in de client)."""
    load_static(creds)
    me = s.get("localPlayerCellId")
    actions = [a for g in (s.get("actions") or []) for a in g if isinstance(a, dict)]
    acting = {a.get("actorCellId"): a.get("type") for a in actions if a.get("isInProgress")}
    picks, bans = {}, {}
    for a in actions:
        if a.get("type") == "pick":
            picks[a.get("actorCellId")] = a
        elif a.get("type") == "ban" and a.get("championId"):
            bans[a.get("actorCellId")] = a

    mine = []
    for i, m in enumerate(p for p in s.get("myTeam") or [] if isinstance(p, dict)):
        cell, pa = m.get("cellId"), picks.get(m.get("cellId")) or {}
        if pa.get("completed") and pa.get("championId"):
            champ, state = pa["championId"], "locked"
        else:
            champ = pa.get("championId") or m.get("championPickIntent") or m.get("championId") or 0
            state = "hover" if champ else "none"
        ba = bans.get(cell) or {}
        mine.append({
            "cell": cell, "me": cell == me,
            "name": member_name(creds, m, me, tr("Jij") if cell == me else tr("Teamgenoot {p0}", p0=i + 1)),
            "role": LCU_ROLE.get(str(m.get("assignedPosition") or "").lower()),
            "champ": champ, "champ_name": champ_display(champ), "state": state,
            "skin": m.get("selectedSkinId") if champ and m.get("selectedSkinId") and
                    m.get("selectedSkinId") // 1000 == champ else champ * 1000,
            "acting": acting.get(cell),
            "spells": [SPELL_ICONS.get(m.get(k)) for k in ("spell1Id", "spell2Id") if SPELL_ICONS.get(m.get(k))],
            "ban": ba.get("championId"), "ban_state": "locked" if ba.get("completed") else "hover",
        })

    their_members = [p for p in s.get("theirTeam") or [] if isinstance(p, dict)]
    known = {p["championId"]: champ_info(creds, p["championId"]) for p in their_members if p.get("championId")}
    probs = {cid: role_probs(cid, info) for cid, info in known.items()}
    fixed = {p["championId"]: LCU_ROLE[str(p.get("assignedPosition")).lower()]
             for p in their_members if p.get("championId")
             and str(p.get("assignedPosition") or "").lower() in LCU_ROLE}
    est = assign_roles(probs, fixed) if probs else {}
    theirs = []
    for i, m in enumerate(their_members):
        champ = m.get("championId") or 0
        role = LCU_ROLE.get(str(m.get("assignedPosition") or "").lower()) or est.get(champ)
        picked = bool(champ) and champ == OPP_PICK["cid"] and role == OPP_PICK["role"]
        theirs.append({
            "cell": m.get("cellId"), "me": False, "name": tr("Tegenstander {p0}", p0=i + 1), "picked": picked,
            "role": role, "role_prob": 1.0 if picked else round(probs[champ][role], 2) if champ in probs and role else None,
            "champ": champ, "champ_name": champ_display(champ),
            "skin": m.get("selectedSkinId") if champ and m.get("selectedSkinId") and
                    m.get("selectedSkinId") // 1000 == champ else champ * 1000,
            "state": "locked" if champ else "none", "acting": acting.get(m.get("cellId")),
        })

    for p in mine:
        if p["champ"] and p["role"] and p["state"] == "locked":
            ROLE_MEMORY[p["champ"]] = p["role"]
    for p in theirs:
        if p["champ"] and p["role"]:
            ROLE_MEMORY[p["champ"]] = p["role"]

    # bans: lijst van de client + afgeronde ban-acties per team
    b = s.get("bans") or {}
    ally_cells = {p["cell"] for p in mine}

    def team_bans(listed, ours):
        out = [c for c in listed or [] if c]
        for a in actions:
            if a.get("type") == "ban" and a.get("completed") and a.get("championId") and \
                    ((a.get("actorCellId") in ally_cells) == ours) and a["championId"] not in out:
                out.append(a["championId"])
        return out
    timer = s.get("timer") or {}
    return {"phase": timer.get("phase"), "left": phase_seconds_left(timer),
            "my_turn": acting.get(me), "mine": mine, "theirs": theirs,
            "bans_mine": team_bans(b.get("myTeamBans"), True),
            "bans_theirs": team_bans(b.get("theirTeamBans"), False)}


# Support-items (World Atlas en alles wat daaruit groeit): wie dat heeft, is de support
SUPPORT_ITEMS = {3865, 3866, 3867, 3869, 3870, 3871, 3876, 3877}


def fetch_live_game(creds=None):
    """Scorebord tijdens de game via de Live Client Data API van Riot (alleen op je eigen pc)."""
    try:
        with OPENER.open(LIVE_GAME_URL, timeout=2) as r:
            data = json.loads(r.read())
    except Exception:
        return None
    players = [p for p in data.get("allPlayers") or [] if isinstance(p, dict)]
    if not players:
        return None
    active = data.get("activePlayer") or {}
    me_id = active.get("riotId") or active.get("summonerName") or ""
    def is_me(p):
        return bool(me_id) and me_id in (p.get("riotId"), p.get("summonerName"),
                                         f"{p.get('riotIdGameName')}#{p.get('riotIdTagLine')}")
    my_team = next((p.get("team") for p in players if is_me(p)), "ORDER")
    by_alias = {(v.get("alias") or "").lower(): k for k, v in CHAMP_SUMMARY.items()}
    by_name = {(v.get("name") or "").lower(): k for k, v in CHAMP_SUMMARY.items()}
    # goud per speler = waarde van zijn items (zoals het scorebord die toont); het goud op zak geeft League
    # alleen van jezelf, en de CS van iedereen alleen per 10
    try:
        db = item_db(creds) if creds else {}
    except Exception:
        db = {}

    def conv(p):
        raw = str(p.get("rawChampionName") or "").replace("game_character_displayname_", "")
        cid = by_alias.get(raw.lower()) or by_name.get(str(p.get("championName") or "").lower()) or 0
        sc = p.get("scores") or {}
        live_role = LCU_ROLE.get(str(p.get("position") or "").lower())
        sp = [(p.get("summonerSpells") or {}).get(k) or {} for k in ("summonerSpellOne", "summonerSpellTwo")]
        smite = any("smite" in (str(x.get("displayName") or "") + str(x.get("rawDisplayName") or "")).lower() for x in sp)
        items = [i.get("itemID") for i in p.get("items") or [] if isinstance(i, dict)]
        value = sum((db.get(i.get("itemID")) or {}).get("price", 0) * max(1, int(i.get("count") or 1))
                    for i in p.get("items") or [] if isinstance(i, dict))
        return {"gold": value,"live_role": live_role, "smite": smite, "sup_item": any(i in SUPPORT_ITEMS for i in items),
                "mem_role": ROLE_MEMORY.get(cid), "role": None,
                "name": p.get("riotIdGameName") or p.get("summonerName") or "?","name": p.get("riotIdGameName") or p.get("summonerName") or "?",
                "tag": str(p.get("riotIdTagLine") or "") if p.get("riotIdGameName") else "",
                "bot": bool(p.get("isBot")),
                "champ": cid, "champ_name": p.get("championName") or champ_display(cid),
                "skin": cid * 1000 + int(p.get("skinID") or 0) if cid else 0,
                "level": p.get("level") or 1,
                "k": sc.get("kills", 0), "d": sc.get("deaths", 0), "a": sc.get("assists", 0),
                "cs": sc.get("creepScore", 0), "dead": bool(p.get("isDead")),
                "respawn": round(p.get("respawnTimer") or 0), "me": is_me(p),
                "items": items, "sums": [str(x.get("displayName") or "") for x in sp]}
    order = {r: i for i, r in enumerate(ROLES)}
    def sort(lst):
        return sorted(lst, key=lambda x: order.get(x["role"], 9))
    mine = [conv(p) for p in players if p.get("team") == my_team]
    theirs = [conv(p) for p in players if p.get("team") != my_team]
    # Rollen in de game. Wat de game zelf zegt telt eerst; dan het bewijs uit de game (Smite = jungle,
    # support-item = support); voor je eigen team de rollen uit champ select; de rest schat Fritz.
    # Per speler (niet per champion): in custom games kan dezelfde champion twee keer in een team zitten.
    for team in (mine, theirs):
        fixed = {}
        for i, p in enumerate(team):
            if p["champ"] and p["live_role"] and p["live_role"] not in fixed.values():
                fixed[i] = p["live_role"]
        for flag, r in (("smite", "JUNGLE"), ("sup_item", "UTILITY")):
            cand = [i for i, p in enumerate(team) if p["champ"] and p[flag] and i not in fixed]
            if len(cand) == 1 and r not in fixed.values():
                fixed[cand[0]] = r
        if team is mine:
            for i, p in enumerate(team):
                if p["champ"] and i not in fixed and p["mem_role"] and p["mem_role"] not in fixed.values():
                    fixed[i] = p["mem_role"]
        todo = [i for i, p in enumerate(team) if p["champ"] and i not in fixed]
        est = dict(fixed)
        if todo:
            try:
                probs = {}
                for i in todo:
                    p = team[i]
                    pr = dict(role_probs(p["champ"], champ_info(creds, p["champ"]) if creds else {}))
                    if p["mem_role"] in pr and sum(1 for x in team if x["champ"] == p["champ"]) == 1:
                        pr[p["mem_role"]] = pr[p["mem_role"]] * 3      # schatting uit champ select telt extra mee
                    probs[i] = pr
                est = assign_roles_plain(probs, fixed)
            except Exception:
                pass
        for i, p in enumerate(team):
            p["role"] = est.get(i) or (p["mem_role"] if p["mem_role"] not in est.values() else None)
            if p["role"] and p["champ"] and sum(1 for x in team if x["champ"] == p["champ"]) == 1:
                ROLE_MEMORY[p["champ"]] = p["role"]
        for p in team:
            for k in ("live_role", "mem_role", "smite", "sup_item"):
                p.pop(k, None)
    mine = sort(mine)
    # zelf gekozen lane-tegenstander (Live-tabblad): die krijgt jouw rol, wie die rol had ruilt met hem
    oc = OPP_PICK["cid"]
    my_role = next((p["role"] for p in mine if p["me"]), None) or OPP_PICK["role"]
    tgt = next((p for p in theirs if oc and p["champ"] == oc), None)
    if tgt and my_role:
        if tgt["role"] != my_role:
            other = next((p for p in theirs if p["role"] == my_role), None)
            if other:
                other["role"] = tgt["role"]
            tgt["role"] = my_role
        tgt["picked"] = True
    theirs = sort(theirs)
    # objectives (zoals op het scorebord): wie welke drakes, heralds en barons pakte
    names_team = {}
    for p in players:
        for k in ("riotIdGameName", "summonerName", "riotId"):
            if p.get(k):
                names_team[str(p[k]).split("#")[0].lower()] = p.get("team") == my_team
    obj = {"drag": [0, 0], "baron": [0, 0], "herald": [0, 0]}
    evs = []
    for ev in ((data.get("events") or {}).get("Events") or []):
        name = ev.get("EventName")
        kind = {"DragonKill": "drag", "BaronKill": "baron", "HeraldKill": "herald"}.get(name)
        mine_ = names_team.get(str(ev.get("KillerName") or "").split("#")[0].lower())
        if kind and mine_ is not None:
            obj[kind][0 if mine_ else 1] += 1
        typ = {"DragonKill": "dragon", "BaronKill": "baron", "HeraldKill": "herald", "HordeKill": "grubs",
               "FirstBlood": "fb"}.get(name)
        if typ:
            who = ev.get("Recipient") if name == "FirstBlood" else ev.get("KillerName")
            m_ = names_team.get(str(who or "").split("#")[0].lower())
            if m_ is not None:
                evs.append({"m": round((ev.get("EventTime") or 0) / 60, 1), "type": typ, "mine": m_})
    gold = active.get("currentGold")
    return {"time": (data.get("gameData") or {}).get("gameTime") or 0,
            "gold": round(gold) if isinstance(gold, (int, float)) else None,
            "mine": mine, "theirs": theirs, "obj": obj, "evs": evs[:40],
            "kills_mine": sum(p["k"] for p in mine), "kills_theirs": sum(p["k"] for p in theirs)}


# ---- Champ select -----------------------------------------------------------

def pick_positions(s):
    """{cel: pick-plek 1-5} binnen je eigen team, uit de volgorde van de pick-acties."""
    allies = [p.get("cellId") for p in s.get("myTeam") or [] if isinstance(p, dict)]
    seq = []
    for g in s.get("actions") or []:
        for a in g if isinstance(g, list) else []:
            if isinstance(a, dict) and a.get("type") == "pick" and a.get("actorCellId") in allies \
                    and a.get("actorCellId") not in seq:
                seq.append(a.get("actorCellId"))
    for c in sorted(c for c in allies if c is not None):    # wie (nog) geen pick-actie heeft: op celvolgorde
        if c not in seq:
            seq.append(c)
    return {c: i + 1 for i, c in enumerate(seq)}


class Slot:
    """Status van één soort actie (pick of ban) binnen een champ select."""
    def __init__(self):
        self.done = False
        self.target = None
        self.we_set = set()           # champions die de app zelf gehoverd heeft
        self.hovered_logged = set()
        self.last_hover_try = 0.0
        self.hover_fail_logged = False
        self.turn_logged = False
        self.last_lock_try = 0.0
        self.lock_attempts = 0
        self.lock_left = None
        self.hover_fails = 0
        self.turn_started = None
        self.no_action_logged = False
        self.first_seen = None        # wanneer de app deze actie voor het eerst zag
        self.initial_current = 0      # wat er in het vakje stond toen je beurt begon


class ChampSelectBot:
    def __init__(self):
        self.reset()

    def reset(self):
        self.active = False
        self.queue_checks = 0
        self.queue_known = False
        self.is_target_queue = False
        self.done = False
        self.lists_checked = False
        self.pickable = None          # champion-id's die je mag kiezen
        self.bannable = None          # champion-id's die je mag bannen
        self.deadlines = {}           # actie-id -> lokale deadline (time.monotonic)
        self.pick = Slot()
        self.ban = Slot()
        self.ban.done = not AUTO_BAN_ENABLED
        self.pick.done = not AUTO_PICK_ENABLED
        self.runes_done = not AUTO_RUNES_ENABLED
        self.role = None
        self.online_job = None
        self.style_choice = None       # gekozen playstyle (stijl, reden)
        self.spells_done = not AUTO_SPELLS_ENABLED
        self.spells_set = None          # wat de app als laatste zette
        self.swaps_handled = set()
        self.swap_seen = {}
        self.rune_attempts = 0
        self.last_rune_try = 0.0
        self.rune_page_id = None      # pagina die de app gezet heeft
        self.rune_perks = None
        self.rune_set_at = None
        self.rune_reapplies = 0
        self.rune_wait_msg = None
        self.my_lock_seen_at = None
        self.error_logged = False
        self.items_done = not ITEM_SETS_ENABLED
        self.items_job = None
        self.learn_logged = False
        self.matchup_key = None         # (champion, rol, tegenstander, taal) van de matchup-kaart
        self.matchup_result = None
        self.matchup_logged = set()
        self.intel_key = None           # samenstelling van beide teams waarvoor het game-inzicht klopt
        self.intel_prev = None          # vorig game-inzicht: blijft staan tot de nieuwe gegevens binnen zijn
        self.ban_adv_key = None         # rol waarvoor het ban-advies al is opgehaald
        self.suggest_started = False
        self.manual_hover = None        # champion die je in het dashboard aanklikte
        self.opp_v = OPP_PICK["v"]      # versie van de zelf gekozen tegenstander waarmee de runes gezet zijn
        self.smart_job = None           # slim picken: berekening op de achtergrond
        self.smart_res = None
        self.smart_logged = None

    # ---- tijd ----
    def seconds_left(self, timer, action_id):
        """Resterende tijd van jouw beurt.

        De deadline wordt binnen één beurt nooit naar achteren geschoven: de
        client stuurt soms een verouderde 'adjustedTimeLeftInPhase' mee bij een
        nieuwe update, en dat zorgde ervoor dat het locken steeds uitgesteld werd.
        """
        if not isinstance(timer, dict) or timer.get("isInfinite"):
            return None
        left_ms = timer.get("adjustedTimeLeftInPhase")
        if not isinstance(left_ms, (int, float)):
            return None
        left = left_ms / 1000.0
        internal = timer.get("internalNowInEpochMs")
        if isinstance(internal, (int, float)) and internal > 0:
            lag = time.time() - internal / 1000.0
            if 0 < lag < 30:
                left -= lag
        candidate = time.monotonic() + left
        prev = self.deadlines.get(action_id)
        self.deadlines[action_id] = candidate if prev is None else min(prev, candidate)
        return self.deadlines[action_id] - time.monotonic()

    # ---- beschikbaarheid ----
    @staticmethod
    def banned_ids(session, all_actions):
        bans = session.get("bans") or {}
        ids = set((bans.get("myTeamBans") or []) + (bans.get("theirTeamBans") or []))
        ids |= {a.get("championId") for a in all_actions
                if a.get("type") == "ban" and a.get("completed")}
        ids.discard(0)
        return ids

    def pick_unavailable(self, cid, s, all_actions, my_action_id):
        if cid in self.banned_ids(s, all_actions):
            return "gebanned"
        if any(a.get("type") == "pick" and a.get("completed") and a.get("championId") == cid
               and a.get("id") != my_action_id for a in all_actions):
            return "al gekozen door iemand anders"
        if self.pickable and cid not in self.pickable:
            return "niet kiesbaar (niet in bezit?)"
        return None

    def ban_unavailable(self, cid, s, all_actions, my_action_id, me):
        if cid in self.banned_ids(s, all_actions):
            return "al gebanned"
        allies = {p.get("cellId") for p in (s.get("myTeam") or []) if isinstance(p, dict)}
        if any(a.get("type") == "ban" and a.get("championId") == cid
               and a.get("id") != my_action_id and a.get("actorCellId") in allies
               for a in all_actions):
            return "wordt al door een teamgenoot gebanned"
        for p in s.get("myTeam") or []:
            if isinstance(p, dict) and p.get("cellId") != me and \
                    cid in (p.get("championPickIntent"), p.get("championId")):
                return "wil een teamgenoot spelen"
        if any(a.get("type") == "pick" and a.get("completed") and a.get("championId") == cid
               for a in all_actions):
            return "is al gekozen"
        if cid in dict(pick_list(self.role)):
            return "staat in je eigen picklijst"
        if self.bannable and cid not in self.bannable:
            return "niet te bannen"
        return None

    @staticmethod
    def is_active(action, s):
        """Is deze actie nu aan de beurt? (isInProgress, met een terugval op de actiegroep)."""
        if action.get("isInProgress"):
            return True
        if (s.get("timer") or {}).get("phase") != "BAN_PICK":
            return False
        for group in s.get("actions") or []:
            group = [a for a in group if isinstance(a, dict)]
            if any(not a.get("completed") for a in group):
                return any(a.get("id") == action.get("id") for a in group)
        return False

    @staticmethod
    def dump(s, reason):
        if not DEBUG_DUMP:
            return
        try:
            path = DIAG_DIR / "champselect_debug.json"
            path.write_text(json.dumps({"reden": reason, "tijd": datetime.now().isoformat(),
                                        "session": s}, indent=2), encoding="utf-8")
        except Exception:
            pass

    # ---- acties ----
    def hover(self, creds, slot, action_id, cid):
        st, _ = lcu_request(creds, "PATCH", f"/lol-champ-select/v1/session/actions/{action_id}",
                            {"championId": cid})
        slot.last_hover_status = st
        if st in OK:
            slot.we_set.add(cid)
            return True
        slot.hover_fails += 1
        return False

    def send_lock(self, creds, slot, action_id, cid, left):
        """Probeert te locken; wisselt tussen twee methodes tot de client het bevestigt."""
        if time.monotonic() - slot.last_lock_try < 0.4:
            return
        slot.last_lock_try = time.monotonic()
        slot.lock_left = left
        if slot.lock_attempts % 2 == 0:
            st, _ = lcu_request(creds, "PATCH", f"/lol-champ-select/v1/session/actions/{action_id}",
                                {"championId": cid, "completed": True})
        else:
            st, _ = lcu_request(creds, "POST",
                                f"/lol-champ-select/v1/session/actions/{action_id}/complete")
        slot.lock_attempts += 1
        if st not in OK and slot.lock_attempts in (1, 2, 6, 12):
            log(tr('Locken nog niet gelukt (status {p0}), ik blijf het proberen...', p0=st), cat="pick" if slot is self.pick else "ban", kind="warn")

    def handle(self, creds, s, all_actions, me, kind):
        slot = self.pick if kind == "pick" else self.ban
        if slot.done:
            return
        prio = pick_list(self.role) if kind == "pick" else ban_list(self.role)
        names = dict(prio)
        lock_at = LOCK_WHEN_SECONDS_LEFT if kind == "pick" else BAN_LOCK_WHEN_SECONDS_LEFT
        word = "pick" if kind == "pick" else "ban"

        mine = [a for a in all_actions if a.get("actorCellId") == me and a.get("type") == kind]
        if not mine:
            if kind == "ban" and not slot.no_action_logged and \
                    (s.get("timer") or {}).get("phase") == "BAN_PICK":
                slot.no_action_logged = True
                log(tr('Geen ban-actie voor jou gevonden in deze champ select.'), cat="ban", kind="warn")
                self.dump(s, "geen ban-actie gevonden")
            return
        action = next((a for a in mine if not a.get("completed")), None)

        # Al klaar?
        if action is None:
            slot.done = True
            done_id = mine[-1].get("championId")
            UI.set(**{f"{kind}_champ": done_id})
            extra = (tr(" met nog {p0:.1f} s over", p0=slot.lock_left)
                     if slot.lock_left is not None and slot.lock_left >= 0 else "")
            verb = tr("gelocked") if kind == "pick" else tr("gebanned")
            if done_id in names and done_id in slot.we_set and slot.lock_left is not None:
                log(f"{names[done_id]} {verb}{extra} ✔", cat=kind, kind="success")
            elif done_id in names and done_id in slot.we_set:
                log(tr('{p0} {p1} (door de client, toen de timer afliep).', p0=names[done_id], p1=verb), cat=kind, kind="success")
            else:
                log(tr('Je hebt zelf je {p0} gelocked.', p0=word), cat=kind, kind="info")
            return

        active = action.get("isInProgress") or (kind == "ban" and self.is_active(action, s))

        # Bans pas aanraken als het jouw ban-beurt is
        if kind == "ban" and not active:
            return

        action_id = action.get("id")
        current = action.get("championId") or 0

        if kind == "ban" and slot.turn_started is None:
            slot.turn_started = time.monotonic()
            slot.initial_current = current
            if current:
                log(tr('Ban-beurt gestart (het ban-vakje stond al op champion-id {p0}).', p0=current), cat="ban", kind="info")
            self.dump(s, "start ban-beurt")
            st, ids = lcu_request(creds, "GET", "/lol-champ-select/v1/bannable-champion-ids")
            if st == 200 and isinstance(ids, list) and len(ids) > 50:
                self.bannable = set(ids)
            else:
                self.bannable = None

        # Zelf iets anders gehoverd? Dan blijven we eraf.
        # (Bij bans pas nadat de app zelf iets gehoverd heeft: de client kan het
        #  ban-vakje bij de start van je beurt al met een champion vullen.)
        # Omdat we bij bans pas laat hoveren: een andere champion dan bij de start = jij zelf.
        if current != 0 and current not in slot.we_set and \
                (kind == "pick" or slot.we_set or current != slot.initial_current):
            slot.done = True
            log(tr('Je hebt zelf een {p0} gehoverd -> ik blijf eraf deze champ select.', p0=word), cat=kind, kind="warn")
            return

        # Eerste beschikbare champion uit de lijst (picks: alle beschikbare, voor slim kiezen)
        target, skipped, avail = None, [], []
        for cid, name in prio:
            if kind == "pick":
                reason = self.pick_unavailable(cid, s, all_actions, action_id)
            else:
                reason = self.ban_unavailable(cid, s, all_actions, action_id, me)
            if reason is None:
                avail.append(cid)
                if target is None:
                    target = cid
                if kind == "ban":
                    break
            elif target is None:
                skipped.append(tr("{p0} {p1}", p0=name, p1=reason) if kind == "ban" else tr("{p0} is {p1}", p0=name, p1=reason))
        if kind == "pick" and len(avail) > 1 and PICK_MODE.get(self.role) == "smart":
            target = self.smart_target(creds, s, me, avail)

        if target is None:
            slot.done = True
            if kind == "pick":
                log("; ".join(skipped) + tr(' -> geen enkele voorkeur beschikbaar, de app doet niets. Kies zelf!'), cat="pick", kind="warn")
                start_suggest(self, creds, s, all_actions, me)
            else:
                log("; ".join(skipped) + tr(' -> geen ban beschikbaar, de app bant niets.'), cat="ban", kind="warn")
            return

        if target != slot.target:
            if skipped:
                log(f"{'; '.join(skipped)} -> {word}: {names[target]}.", cat=kind, kind="info")
            slot.target = target
            slot.last_hover_try = 0.0
            slot.hover_fail_logged = False

        timer = s.get("timer") or {}
        my_turn = active and timer.get("phase") == "BAN_PICK"
        left = self.seconds_left(timer, action_id) if my_turn else None
        if my_turn and not slot.turn_logged:
            slot.turn_logged = True
            left_txt = tr(" (nog {p0:.0f} s)", p0=left) if left is not None else ""
            if kind == "ban":
                log(tr('Jouw ban-beurt{p0}! Ik hover {p1} bij {p2:g} s en ban bij {p3:g} s.', p0=left_txt, p1=names[target], p2=BAN_HOVER_WHEN_SECONDS_LEFT, p3=lock_at), cat="ban", kind="hl")
            else:
                log(tr('Jouw pick-beurt{p0}! Ik lock {p1} zodra er minder dan {p2:g} seconden over zijn.', p0=left_txt, p1=names[target], p2=lock_at), cat="pick", kind="hl")

        # Wanneer mag er gehoverd worden?
        if slot.first_seen is None:
            slot.first_seen = time.monotonic()
        if kind == "pick":
            may_hover = time.monotonic() - slot.first_seen >= PICK_HOVER_DELAY
        elif not my_turn:
            # Nog geen echte ban-fase (bijv. de planningsfase ervoor, waarin de client
            # je ban-actie soms al als 'bezig' markeert): nog niets hoveren.
            may_hover = False
        elif left is not None:
            may_hover = left <= BAN_HOVER_WHEN_SECONDS_LEFT
        else:
            # Geen bruikbare timer: pas vlak voor het locken (na 3 s) hoveren.
            may_hover = time.monotonic() - (slot.turn_started or time.monotonic()) >= 2
        if not may_hover:
            return

        # Hoveren
        if current != target and time.monotonic() - slot.last_hover_try > 1.0:
            slot.last_hover_try = time.monotonic()
            if self.hover(creds, slot, action_id, target):
                current = target
            elif slot.hover_fails in (1, 3, 10):
                log(tr('Hoveren van {p0} ({p1}) lukt nog niet (status {p2}), ik probeer het opnieuw.', p0=names[target], p1=word, p2=getattr(slot, 'last_hover_status', '?')), cat=kind, kind="warn")
        if current == target and target not in slot.hovered_logged:
            slot.hovered_logged.add(target)
            left_txt = tr(", nog {p0:.0f} s", p0=left) if kind == "ban" and left is not None else ""
            log(tr('{p0} gehoverd ({p1}{p2}).', p0=names[target], p1=word, p2=left_txt), cat=kind, kind="info")

        # Locken: alleen tijdens jouw beurt en met minder dan X seconden over
        if not my_turn:
            return
        if left is None:
            # Geen bruikbare timer: bans na 3 seconden locken, picks niet.
            if kind != "ban" or time.monotonic() - (slot.turn_started or time.monotonic()) < 3:
                return
            left = -1.0
        elif (left >= lock_at) if kind == "pick" else (left > lock_at):
            return

        if current != target and not self.hover(creds, slot, action_id, target):
            return
        self.send_lock(creds, slot, action_id, target, left)

    def smart_target(self, creds, s, me, avail):
        """Slim picken: Fritz rekent op de achtergrond; tot er een uitkomst is geldt je comfort-volgorde."""
        ctx = smart_context(creds, s, me, self.role)
        key = (tuple(avail), tuple(sorted(ctx["allies"].items())), tuple(sorted(ctx["enemy_roles"].items())), ctx["opp"])
        job = self.smart_job
        if job is None or job["key"] != key:
            job = {"key": key, "done": False, "res": None}
            self.smart_job = job
            role = self.role

            def run():
                try:
                    job["res"] = smart_pick_eval(creds, role, avail, ctx)
                except Exception:
                    job["res"] = None
                job["done"] = True
            threading.Thread(target=run, daemon=True).start()
        if job["done"] and job["res"]:
            self.smart_res = job["res"]
        res = self.smart_res
        choice = res["choice"] if res and res["choice"] in avail else avail[0]
        if res and job["done"] and (choice, res.get("why")) != self.smart_logged:
            first = self.smart_logged is None
            self.smart_logged = (choice, res.get("why"))
            if choice != avail[0]:
                log(tr("Slim picken: {p0} in plaats van {p1}: {p2}.", p0=champ_name(choice), p1=champ_name(avail[0]),
                       p2=res["why"]), cat="pick", kind="hl")
            elif res.get("comfort"):
                if first:
                    log(tr("Slim picken: {p0} ({p1}).", p0=champ_name(choice), p1=res["why"]), cat="pick", kind="info")
            else:
                log(tr("Slim picken: {p0} blijft de beste keuze ({p1}).", p0=champ_name(choice), p1=res["why"]),
                    cat="pick", kind="info")
            UI.set(pickplan={"role": self.role, "choice": choice, "comfort": avail[0], "why": res.get("why"),
                             "scores": res.get("scores") or []})
        return choice

    def rune_wait(self, msg):
        if msg != self.rune_wait_msg:
            self.rune_wait_msg = msg
            log(tr('Runes: {p0}', p0=msg), cat="runes", kind="info")

    def online_runes(self, creds, s, champ, role, opponent, infos, styles):
        """Haalt runes bij OP.GG op de achtergrond. Geeft 'wait', None of (pagina, bron)."""
        job = self.online_job
        if job is None:
            job = {"done": False, "result": None, "error": None, "started": time.monotonic()}
            self.online_job = job
            mine, theirs = champ_info(creds, champ), infos.get(opponent, {}) if opponent else {}
            vs = f" vs {theirs.get('name')}" if theirs.get("name") else ""
            log(tr('Runes: ik zoek bij OP.GG de beste runes voor {p0} {p1}{p2}...', p0=mine.get('name') or champ, p1=ROLE_NL[role], p2=vs), cat="runes", kind="info")

            def run():
                try:
                    build = champion_build(mine, champ, role)
                    page = build.get("page") if build else None
                    if page and not build_perk_ids(page, styles)[1]:
                        job["result"] = (page, "OP.GG")
                    else:
                        job["result"] = OPGG.best_runes(mine, champ, role, theirs, opponent, styles)
                except Exception as e:
                    job["error"] = str(e) or e.__class__.__name__
                job["done"] = True
            threading.Thread(target=run, daemon=True).start()
            return "wait"
        if job["done"]:
            if not job.get("reported"):
                job["reported"] = True
                if not job["result"]:
                    why = job["error"] or "geen geldige runepagina in het antwoord"
                    log(tr('Runes: OP.GG lukte niet ({p0}) -> ik gebruik de ingebouwde runes.', p0=why[:160]), cat="runes", kind="warn")
            return job["result"]
        timer = s.get("timer") or {}
        left = self.seconds_left(timer, "final") if timer.get("phase") == "FINALIZATION" else None
        if time.monotonic() - job["started"] > ONLINE_RUNES_MAX_SECONDS or (left is not None and left < 8):
            if not job.get("reported"):
                job["reported"] = True
                log(tr('Runes: OP.GG reageert te traag -> ik gebruik de ingebouwde runes.'), cat="runes", kind="warn")
            return None
        return "wait"

    def guard_runes(self, creds):
        """Controleert na het zetten of de client niet zelf een andere pagina terugzet."""
        if time.monotonic() - self.rune_set_at > RUNE_GUARD_SECONDS:
            self.runes_done = True
            return
        if time.monotonic() - self.last_rune_try < 1.0:
            return
        self.last_rune_try = time.monotonic()
        st, cur = lcu_request(creds, "GET", "/lol-perks/v1/currentpage")
        if st != 200 or not isinstance(cur, dict):
            return
        if cur.get("id") == self.rune_page_id and cur.get("selectedPerkIds") == self.rune_perks:
            return
        if self.rune_reapplies >= 3:
            self.runes_done = True
            log(tr("Runes: de client blijft '{p0}' terugzetten; ik laat het zo.", p0=cur.get('name')), cat="runes", kind="warn")
            return
        self.rune_reapplies += 1
        log(tr("Runes: de client zette '{p0}' terug als actieve pagina -> ik zet AutoRunes opnieuw.", p0=cur.get('name')), cat="runes", kind="warn")
        lcu_request(creds, "PUT", "/lol-perks/v1/currentpage", self.rune_page_id)

    def handle_runes(self, creds, s, me, all_actions):
        if self.runes_done:
            return
        if self.rune_page_id is not None:
            self.guard_runes(creds)
            return
        my_picks = [a for a in all_actions if a.get("actorCellId") == me and a.get("type") == "pick"]
        if not my_picks or any(not a.get("completed") for a in my_picks):
            return                                   # eerst moet jouw champion gelocked zijn
        if self.my_lock_seen_at is None:
            self.my_lock_seen_at = time.monotonic()
        if time.monotonic() - self.my_lock_seen_at < RUNE_DELAY_AFTER_LOCK:
            return
        my_champ = my_picks[-1].get("championId")
        me_info = next((p for p in s.get("myTeam") or []
                        if isinstance(p, dict) and p.get("cellId") == me), {})
        my_role = LCU_ROLE.get(str(me_info.get("assignedPosition") or "").lower(), DEFAULT_ROLE)

        prof = profile_for(my_champ, my_role)
        pstyles = champ_styles(my_champ, my_role)
        mode = "smart" if prof["runes"] == "fritz" else prof["runes"]
        role_pages = effective_pages(my_champ, my_role, pstyles[0]["id"] if pstyles else "")
        if prof["runes"] == "off":
            self.runes_done = True
            log(tr('Runes: staan uit voor {p0} {p1} (Instellingen) -> je runes blijven zoals ze zijn.', p0=champ_name(my_champ), p1=ROLE_NL[my_role]), cat="runes", kind="info")
            return
        # Automatisch = OP.GG, behalve voor Sion/Udyr en als je zelf pagina's hebt gemaakt/aangepast
        use_online = ONLINE_RUNES_ENABLED and (mode == "online" or
                                               (mode == "auto" and (my_champ not in ONLINE_RUNES_EXCLUDE or my_champ in CH_REMOVED)
                                                and not has_own_pages(my_champ, my_role)))
        has_pref = bool(prof.get("keystone")) or prof.get("style") in ("tank", "damage")
        if not role_pages and not use_online and not has_pref:
            self.runes_done = True
            log(tr('Geen runepagina ingesteld voor deze champion als {p0} -> je runes blijven zoals ze zijn.', p0=ROLE_NL[my_role]), cat="runes", kind="warn")
            return

        their = [p for p in s.get("theirTeam") or [] if isinstance(p, dict)]
        known = [p for p in their if p.get("championId")]
        finalization = (s.get("timer") or {}).get("phase") == "FINALIZATION"
        if not finalization and (not their or len(known) < len(their)):
            self.rune_wait(tr("wachten tot alle tegenstanders gelocked zijn ({p0}/{p1} bekend)...",
                              p0=len(known), p1=len(their) or 5))
            return

        if time.monotonic() - self.last_rune_try < 1.5:
            return
        self.last_rune_try = time.monotonic()

        infos = {p["championId"]: champ_info(creds, p["championId"]) for p in known}
        enemies = {cid: role_probs(cid, info) for cid, info in infos.items()}
        fixed = {p["championId"]: LCU_ROLE[str(p.get("assignedPosition")).lower()]
                 for p in known if str(p.get("assignedPosition") or "").lower() in LCU_ROLE}
        roles = assign_roles(enemies, fixed)

        def nm(cid):
            return infos.get(cid, {}).get("name") or f"champion {cid}"

        if self.rune_attempts == 0 and self.online_job is None and roles:
            overview = ", ".join(f"{nm(c)} {ROLE_NL[r]} ({enemies[c][r]:.0%})"
                                 for c, r in sorted(roles.items(), key=lambda x: ROLES.index(x[1])))
            log(tr('Tegenstanders (geschatte rollen): {p0}', p0=overview), cat="runes", kind="info")

        opponent = next((c for c, r in roles.items() if r == my_role), None)
        profile = classify(infos.get(opponent, {})) if opponent is not None else "default"
        vs = (tr("{p0} ({p1:.0%} kans {p2})", p0=nm(opponent), p1=enemies[opponent][my_role], p2=ROLE_NL[my_role])
              if opponent is not None else tr("onbekend"))
        st, styles = lcu_request(creds, "GET", "/lol-perks/v1/styles")
        styles = styles if isinstance(styles, list) else None
        style = RUNE_STYLE.get((my_champ, my_role), "tank")
        source = "ingebouwd"
        page = None

        # Playstyle kiezen (bijv. Udyr jungle: bruiser / AD / AP; of jouw eigen Tank / AP voor Sion)
        if pstyles and not use_online:
            if self.style_choice is None:
                fixed = next((st for st in pstyles if st["id"] == prof.get("fixed")), None) if mode == "fixed" else None
                facts = ""
                if fixed:
                    self.style_choice = (fixed, tr("je hebt 'Altijd dezelfde' ingesteld"))
                elif len(pstyles) > 1:
                    st_, why_, facts = choose_style(creds, s, me, infos, profile, pstyles)
                    self.style_choice = (st_, why_)
                else:
                    self.style_choice = (pstyles[0], tr("dit is je enige playstyle"))
                # uitleg in het logboek: wat gekozen is, waarom, wat Fritz bekeek en waaruit hij koos
                log(tr("Playstyle {p0} voor {p1}: {p2}.", p0=self.style_choice[0]["name"], p1=champ_name(my_champ),
                       p2=self.style_choice[1]), cat="runes", kind="hl")
                if facts:
                    log(tr("Bekeken: {p0}. Keuze uit: {p1}.", p0=facts, p1=", ".join(x["name"] for x in pstyles)),
                        cat="runes", kind="info")
            role_pages = effective_pages(my_champ, my_role, self.style_choice[0]["id"])
            style = self.style_choice[0]["name"]

        # Sion mid: altijd tank; Grasp, behalve tegen artillery-mages
        if my_champ == 14 and my_role == "MIDDLE" and opponent in SION_ARTILLERY:
            profile = "artillery"

        # Alle andere champions: online bij OP.GG (rol + tegenstander)
        if use_online:
            result = self.online_runes(creds, s, my_champ, my_role, opponent, infos, styles)
            if result == "wait":
                return
            if result:
                page, source = result
        self.rune_attempts += 1

        if page is None and role_pages:
            if profile not in role_pages:
                profile = "default"
            page = role_pages[profile]
        mine = champ_info(creds, my_champ)
        if page is None and has_pref:
            ks = prof.get("keystone") or (8437 if prof.get("style") == "tank" else damage_keystone(mine.get("roles")))
            page, source = template_page(ks, prof.get("style"), styles, mine.get("roles")), "samengesteld"
        if page is None:
            self.runes_done = True
            log(tr('Runes: geen online runes gevonden en geen ingebouwde pagina voor deze champion -> je runes blijven zoals ze zijn.'), cat="runes", kind="warn")
            return
        # je voorkeur uit Instellingen (vaste keystone, alleen tank/damage)
        rune_styles(creds)                             # runenamen voor de meldingen
        page, why = enforce_profile(page, prof, role_pages, profile, styles, mine.get("roles"))
        if why and not self.learn_logged:
            pref = " + ".join(x for x in (perk_name(prof["keystone"]) if prof.get("keystone") else "",
                                          {"tank": tr("alleen tank"), "damage": tr("alleen damage")}.get(prof.get("style"), ""))
                              if x)
            log(tr('Runes: voorkeur {p0} -> {p1}.', p0=pref, p1=why), cat="runes", kind="info")
            if "samengesteld" in why or why == tr("zelf samengesteld rond {p0}", p0=perk_name(prof.get("keystone") or 0)):
                source = "samengesteld"
        # leren van je eigen games
        if LEARN_MODE != "off" and not self.learn_logged:
            best, cur = learned_advice(my_champ, my_role, prof, page)
            if best and pstyles and mode in ("smart", "fixed"):
                # je hebt eigen playstyles: leren mag alleen kiezen tussen die pagina's, nooit iets anders
                allowed = {page_sig(pg) for st_ in pstyles for pg in (effective_pages(my_champ, my_role, st_["id"]) or {}).values()}
                if best["sig"] not in allowed:
                    best = None
            if best:
                txt = tr("{p0} ({p1} van {p2} gewonnen)", p0=page_label(best['page']), p1=best['wins'], p2=best['games'])
                now_txt = tr("; deze keuze: {p0} van {p1}", p0=cur['wins'], p1=cur['games']) if cur else ""
                if LEARN_MODE == "auto":
                    page, source = best["page"], "jouw eigen games"
                    log(tr('Runes: met {p0} win je vaker als {p1} {p2}{p3} -> die gebruik ik.', p0=txt, p1=champ_name(my_champ), p2=ROLE_NL[my_role], p3=now_txt), cat="runes", kind="hl")
                else:
                    log(tr("Tip: als {p0} {p1} won je het vaakst met {p2}{p3}. Zet 'Leren' in Instellingen op automatisch om die zelf te laten kiezen.", p0=champ_name(my_champ), p1=ROLE_NL[my_role], p2=txt, p3=now_txt), cat="runes", kind="info")
        self.learn_logged = True

        perk_ids, err = build_perk_ids(page, styles)
        if err:
            self.runes_done = True
            log(tr('Runes niet ingesteld: {p0}. Controleer deze rune page in Instellingen > Champions.', p0=err), cat="runes", kind="error")
            return

        page_name = f"{RUNE_PAGE_PREFIX} vs {nm(opponent)}" if opponent else RUNE_PAGE_PREFIX
        ok, msg, page_id = apply_rune_page(creds, page_name, page["primary"], page["secondary"],
                                           perk_ids)
        if ok:
            self.rune_page_id, self.rune_perks = page_id, perk_ids
            self.rune_set_at = time.monotonic()
            st, perks = lcu_request(creds, "GET", "/lol-perks/v1/perks")
            names = {p.get("id"): p.get("name") for p in perks if isinstance(p, dict)}                 if isinstance(perks, list) else {}
            runes_txt = ", ".join(str(names.get(i, i)) for i in perk_ids[:6])
            GAMEBOOK.note_champ_select(my_champ, my_role, opponent, page_sig(page))
            if source != "ingebouwd":
                log(tr('Jouw tegenstander: {p0} -> runes: {p1} voor {p2}.', p0=vs, p1=source, p2=ROLE_NL[my_role]), cat="runes", kind="hl")
            else:
                log(tr('Jouw tegenstander: {p0} -> type: {p1} -> {p2}-runes voor {p3}.', p0=vs, p1=PROFILE_NL[profile], p2=style, p3=ROLE_NL[my_role]), cat="runes", kind="hl")
            log(tr('Runes ingesteld ✔  {p0}', p0=runes_txt), cat="runes", kind="success")
            UI.set(runes={"vs": opponent, "vs_name": nm(opponent) if opponent else tr("onbekend"),
                          "type": tr(source if source != "ingebouwd" else PROFILE_NL[profile]),
                          "role": (ROLE_NL[my_role] if source != "ingebouwd"
                                   else f"{ROLE_NL[my_role]} · {tr(style)}"),
                          "perks": [str(names.get(i, i)) for i in perk_ids[:6]]})
        else:
            log(tr('Runes: poging {p0} mislukt: {p1}', p0=self.rune_attempts, p1=msg), cat="runes", kind="error")
            if self.rune_attempts >= 3:
                self.runes_done = True
                log(tr('Runes: ik geef het op voor deze game.'), cat="runes", kind="error")

    def handle_swaps(self, creds, s):
        """Wisselverzoeken in champ select, volgens jouw regels (Instellingen > Algemeen > Wissels)."""
        if not (ACCEPT_PICK_ORDER_SWAPS or HANDLE_ROLE_SWAPS):
            return
        me = s.get("localPlayerCellId")
        members = {p.get("cellId"): p for p in s.get("myTeam") or [] if isinstance(p, dict)}
        my_role = LCU_ROLE.get(str((members.get(me) or {}).get("assignedPosition") or "").lower())
        order = pick_positions(s)

        def swaps(key, endpoint):
            lst = s.get(key)
            if lst is None:                                   # oudere clients: apart opvragen
                st, lst = lcu_request(creds, "GET", f"/lol-champ-select/v1/session/{endpoint}")
                lst = lst if st == 200 else []
            return [w for w in lst or [] if isinstance(w, dict)]

        def who(cell):
            m = members.get(cell) or {}
            role = LCU_ROLE.get(str(m.get("assignedPosition") or "").lower())
            name = member_name(creds, m, me, "een teamgenoot")
            return name + (f" ({ROLE_NL[role]})" if role else ""), role

        def answer(kind, sid, accept, ok_txt, why_txt):
            """Accepteert meteen; afwijzen pas na een paar seconden (dan kun je zelf nog op accepteren klikken)."""
            ep = "pick-order-swaps" if kind == "pick" else "position-swaps"
            if accept:
                self.swaps_handled.add((kind, sid))
                st, _ = lcu_request(creds, "POST", f"/lol-champ-select/v1/session/{ep}/{sid}/accept")
                log(ok_txt if st in OK else tr('Wissel accepteren mislukt (status {p0}).', p0=st),
                    cat="swap", kind="success" if st in OK else "error")
                return
            else_mode = SWAP_RULES.get("po_else" if kind == "pick" else "role_else", "ignore")
            seen = self.swap_seen.get((kind, sid))
            if seen is None:
                self.swap_seen[(kind, sid)] = time.monotonic()
                if else_mode == "decline":
                    log(why_txt + " " + tr('Ik wijs het over {p0:g} s af (klik zelf op accepteren als je toch wilt ruilen).',
                                           p0=ROLE_SWAP_DECLINE_DELAY), cat="swap", kind="warn")
                else:
                    self.swaps_handled.add((kind, sid))
                    log(why_txt + " " + tr("Dat laat ik aan jou over."), cat="swap", kind="info")
                return
            if else_mode == "decline" and time.monotonic() - seen >= ROLE_SWAP_DECLINE_DELAY:
                self.swaps_handled.add((kind, sid))
                st, _ = lcu_request(creds, "POST", f"/lol-champ-select/v1/session/{ep}/{sid}/decline")
                log(tr('Wisselverzoek afgewezen.') if st in OK else tr('Wissel afwijzen mislukt (status {p0}).', p0=st),
                    cat="swap", kind="info" if st in OK else "error")

        if ACCEPT_PICK_ORDER_SWAPS:
            for w in swaps("pickOrderSwaps", "pick-order-swaps"):
                sid = w.get("id")
                if w.get("state") != "RECEIVED" or ("pick", sid) in self.swaps_handled:
                    continue
                name, _ = who(w.get("cellId"))
                pos, now = order.get(w.get("cellId")), order.get(me)
                allowed = SWAP_RULES["po"].get(my_role) if my_role else [1, 2, 3, 4, 5]
                pos_txt = f"#{pos}" if pos else tr("een andere plek")
                ok = pos is None or pos in (allowed or [])
                answer("pick", sid, ok,
                       tr('Pick-order: {p0} wil ruilen, dan pick jij als {p1} -> geaccepteerd ✔', p0=name, p1=pos_txt),
                       tr('Pick-order: {p0} wil ruilen, dan pick jij als {p1} (nu #{p2}). Voor {p3} accepteer je alleen {p4}.',
                          p0=name, p1=pos_txt, p2=now or "?", p3=ROLE_NL.get(my_role, "?"),
                          p4=", ".join(f"#{x}" for x in sorted(allowed or [])) or tr("geen enkele plek")))

        if HANDLE_ROLE_SWAPS:
            for w in swaps("positionSwaps", "position-swaps"):
                sid = w.get("id")
                if w.get("state") != "RECEIVED" or ("role", sid) in self.swaps_handled:
                    continue
                name, their_role = who(w.get("cellId"))
                allowed = SWAP_RULES["role"].get(my_role, []) if my_role else []
                ok = their_role is not None and their_role in allowed
                answer("role", sid, ok,
                       tr('Rol-wissel: {p0} wil ruilen, dan krijg jij {p1} -> geaccepteerd ✔', p0=name, p1=ROLE_NL.get(their_role, "?")),
                       tr('Rol-wissel: {p0} wil ruilen, dan ga jij van {p1} naar {p2}. Dat staat niet in je wissel-regels.',
                          p0=name, p1=ROLE_NL.get(my_role, "?"), p2=ROLE_NL.get(their_role, "?")))

    def handle_spells(self, creds, s, me, all_actions):
        """Zet Flash op D en de juiste tweede spell op F. Laat zelfgekozen spells met rust."""
        if self.spells_done:
            return
        me_info = next((p for p in s.get("myTeam") or []
                        if isinstance(p, dict) and p.get("cellId") == me), {})
        current = (me_info.get("spell1Id"), me_info.get("spell2Id"))
        my_picks = [a for a in all_actions if a.get("actorCellId") == me and a.get("type") == "pick"]
        locked = next((a.get("championId") for a in my_picks if a.get("completed")), None)
        champ = locked or me_info.get("championPickIntent") or me_info.get("championId") or 0

        if self.spells_set is not None and current != self.spells_set:
            self.spells_done = True               # jij hebt zelf iets anders gekozen
            log(tr('Summoners: je hebt zelf spells gekozen -> die laat ik staan.'), cat="spells", kind="warn")
            return
        want = spells_for(champ, self.role)
        if current != want:
            st, _ = lcu_request(creds, "PATCH", "/lol-champ-select/v1/session/my-selection",
                                {"spell1Id": want[0], "spell2Id": want[1]})
            if st in OK:
                self.spells_set = want
                log(tr('Summoners: {p0} (D) + {p1} (F) ✔', p0=SPELL_NAMES.get(want[0], want[0]), p1=SPELL_NAMES.get(want[1], want[1])), cat="spells", kind="success")
            elif not getattr(self, "spell_fail_logged", False):
                self.spell_fail_logged = True
                log(tr('Summoners instellen lukt nog niet (status {p0}), ik probeer het opnieuw.', p0=st), cat="spells", kind="warn")
            return
        self.spells_set = want
        if locked:
            self.spells_done = True               # champion staat vast: klaar

    def opp_changed(self):
        """Je koos zelf een (andere) lane-tegenstander: playstyle en runes opnieuw bepalen."""
        self.opp_v = OPP_PICK["v"]
        if not AUTO_RUNES_ENABLED or (self.rune_page_id is None and self.rune_attempts == 0 and self.online_job is None):
            return                                         # runes nog niet gezet: gaat vanzelf goed
        oc = OPP_PICK["cid"]
        log(tr("Je koos zelf {p0} als lane-tegenstander -> playstyle en runes opnieuw.", p0=champ_name(oc)) if oc
            else tr("Lane-tegenstander weer automatisch -> playstyle en runes opnieuw."), cat="runes", kind="hl")
        self.runes_done = False
        self.rune_page_id, self.rune_perks, self.rune_set_at = None, None, None
        self.rune_attempts, self.rune_reapplies, self.last_rune_try = 0, 0, 0.0
        self.online_job, self.style_choice, self.learn_logged, self.rune_wait_msg = None, None, False, None

    def tick(self, creds):
        if OPP_PICK["v"] != self.opp_v:
            self.opp_changed()
        if not AUTO_BAN_ENABLED:
            self.ban.done = True
        if not AUTO_PICK_ENABLED:
            self.pick.done = True
        if not AUTO_RUNES_ENABLED:
            self.runes_done = True
        if self.done or (self.pick.done and self.ban.done and self.runes_done and self.spells_done
                         and self.items_done):
            return

        # 1. Is dit Ranked Solo/Duo?
        if not self.queue_known:
            qid = get_queue_id(creds)
            self.queue_checks += 1
            if qid is None and self.queue_checks < 20:
                return
            self.queue_known = True
            self.is_target_queue = qid in AUTO_PICK_QUEUE_IDS
            if not self.is_target_queue:
                self.done = True
                log(tr('Champ select gestart (queue {p0}), geen Ranked Solo/Duo -> auto-ban/pick doet niets.', p0=qid), cat="system", kind="warn", card="")
                return

        status, s = lcu_request(creds, "GET", "/lol-champ-select/v1/session")
        if status != 200 or not isinstance(s, dict):
            return

        if not self.lists_checked:
            self.lists_checked = True
            st, ids = lcu_request(creds, "GET", "/lol-champ-select/v1/pickable-champion-ids")
            if st == 200 and isinstance(ids, list) and ids:
                self.pickable = set(ids)
            st, ids = lcu_request(creds, "GET", "/lol-champ-select/v1/bannable-champion-ids")
            if st == 200 and isinstance(ids, list) and ids:
                self.bannable = set(ids)

        me = s.get("localPlayerCellId")
        all_actions = [a for group in (s.get("actions") or []) for a in group
                       if isinstance(a, dict)]

        me_info = next((p for p in s.get("myTeam") or []
                        if isinstance(p, dict) and p.get("cellId") == me), {})
        role_now = LCU_ROLE.get(str(me_info.get("assignedPosition") or "").lower())
        if self.role is None or (role_now and role_now != self.role):
            first = self.role is None
            self.role = role_now or DEFAULT_ROLE
            UI.set(role=self.role)
            parts = []
            if AUTO_BAN_ENABLED:
                parts.append("ban: " + " > ".join(n for _, n in ban_list(self.role)))
            if AUTO_PICK_ENABLED:
                parts.append("pick: " + " > ".join(n for _, n in pick_list(self.role)))
            if first:
                log(tr('Champ select Ranked Solo/Duo, jouw rol: {p0} -> ', p0=ROLE_NL[self.role]) + " | ".join(parts), cat="system", kind="hl")
            else:
                log(tr('Je rol is gewisseld naar {p0} -> ', p0=ROLE_NL[self.role]) + " | ".join(parts), cat="swap", kind="hl", card="")
        self.handle(creds, s, all_actions, me, "ban")
        self.handle(creds, s, all_actions, me, "pick")
        self.handle_spells(creds, s, me, all_actions)
        self.handle_runes(creds, s, me, all_actions)
        self.handle_items(creds, s, me, all_actions)

    def handle_items(self, creds, s, me, all_actions):
        """Zet na je lock de OP.GG-build als item set in de winkel (op de achtergrond)."""
        if self.items_done:
            return
        my_picks = [a for a in all_actions if a.get("actorCellId") == me and a.get("type") == "pick"]
        if not my_picks or any(not a.get("completed") for a in my_picks) or self.role is None:
            return
        champ, role = my_picks[-1].get("championId"), self.role
        if not ITEM_SETS_ENABLED or not profile_for(champ, role).get("items", True):
            self.items_done = True
            # toch alvast ophalen: de build in het Live-scherm staat dan direct klaar zodra de game begint
            if (champ, role) not in BUILD_CACHE:
                def prefetch():
                    try:
                        champion_build(champ_info(creds, champ), champ, role)
                    except Exception:
                        pass
                threading.Thread(target=prefetch, daemon=True).start()
            return
        job = self.items_job
        if job is None:
            job = self.items_job = {"done": False, "msg": None}
            info = champ_info(creds, champ)

            def run():
                try:
                    build = champion_build(info, champ, role)
                    if not build:
                        job["msg"] = ("warn", tr("Build: geen items gevonden bij OP.GG -> geen item set."))
                    else:
                        ok, why = push_item_set(creds, champ, role, build)
                        order = " > ".join(build.get("max") or [])
                        extra = f"  ·  skills max {order}" if order else ""
                        job["msg"] = (("success", tr("Build: item set '{p0}' staat in de winkel ✔{p1}", p0=why, p1=extra)) if ok
                                      else ("warn", tr("Build: item set zetten lukte niet ({p0}).", p0=why)))
                except Exception as e:
                    job["msg"] = ("warn", tr("Build: item set lukte niet ({p0}).", p0=e.__class__.__name__))
                job["done"] = True
            threading.Thread(target=run, daemon=True).start()
            return
        if job["done"]:
            self.items_done = True
            if job["msg"]:
                log(job["msg"][1], cat="items", kind=job["msg"][0], card="")


DASHBOARD_HTML = r'''<!DOCTYPE html>
<html lang="nl">
<head>
<meta charset="utf-8">
<title>Fritz Autopilot</title>
<link rel="icon" type="image/png" sizes="256x256" href="/app-icon.png?v=__VERSION__">
<link rel="apple-touch-icon" href="/app-icon.png?v=__VERSION__">
<link rel="manifest" href="/manifest.webmanifest?v=__VERSION__">
<meta name="viewport" content="width=device-width, initial-scale=1">
<style>
:root{
  --bg0:#010a13; --bg1:#0a1428; --panel:#0b1626; --line:rgba(200,170,110,.28);
  --gold:#c8aa6e; --gold2:#785a28; --cream:#f0e6d2; --muted:#a09b8c; --dim:#5b5a56;
  --cyan:#0ac8b9; --red:#e84057; --green:#3ddc97; --amber:#f0b232;
  --serif: Georgia, "Times New Roman", serif;
  --sans: "Segoe UI", system-ui, -apple-system, sans-serif;
}
*{box-sizing:border-box}
html,body{margin:0}
body{
  min-height:100vh; color:var(--cream);
  font-family:var(--sans);
  background:
    radial-gradient(1100px 520px at 78% -8%, rgba(10,200,185,.14), transparent 62%),
    radial-gradient(900px 480px at -8% 108%, rgba(120,90,40,.22), transparent 58%),
    linear-gradient(180deg, #010a13 0%, #06101d 100%);
}
.wrap{position:absolute; left:0; top:0; width:1280px; height:720px; box-sizing:border-box; padding:12px 24px 14px; display:flex; flex-direction:column;
  transform-origin:0 0}
html, body{height:100%; overflow:hidden}

/* header */
header{display:flex; align-items:center; gap:16px; padding-bottom:12px; border-bottom:1px solid var(--line); flex:none}
.logo{width:48px; height:48px; flex:none; filter:drop-shadow(0 0 10px rgba(10,200,185,.35))}
h1{margin:0; font-family:var(--serif); font-weight:normal; font-size:22px; letter-spacing:.2em; text-transform:uppercase; color:var(--gold); white-space:nowrap}
header .btn, header .pill{white-space:nowrap; flex:none}
/* langere vertalingen: kopregel iets compacter zodat alles past */
header.tight{gap:10px} header.tight .tabs{margin-left:6px}
header.tight .tab{padding-left:8px; padding-right:8px; letter-spacing:.08em}
header.tight .btn{padding:9px 11px; letter-spacing:.08em} header.tight .pill{padding:8px 11px; gap:7px}
header.tighter h1{font-size:19px; letter-spacing:.14em} header.tighter .pill{font-size:12px} header.tighter .tab{padding-left:6px; padding-right:6px}
.sub{margin-top:3px; font-size:11px; letter-spacing:.24em; text-transform:uppercase; color:var(--muted)}
.spacer{flex:1}
.pill{display:flex; align-items:center; gap:9px; padding:8px 15px; border:1px solid var(--gold2); background:rgba(1,10,19,.6); font-size:13px; color:var(--muted)}
.pill b{color:var(--cream); font-weight:600}
.dot{width:9px; height:9px; border-radius:50%; background:var(--red); box-shadow:0 0 10px var(--red)}
.pill.on .dot{background:var(--green); box-shadow:0 0 10px var(--green)}
.btn{background:linear-gradient(180deg,#1e2328,#121619); border:1px solid var(--gold2); color:var(--cream);
  padding:9px 16px; font-size:11px; letter-spacing:.16em; text-transform:uppercase; cursor:pointer; font-family:inherit}
.btn:hover{border-color:var(--gold); color:#fff}
.btn.armed{border-color:var(--red); color:var(--red)}
.btn.ok{border-color:var(--cyan); color:var(--cyan)}
body.obs #stop{display:none}
body.obs .toggle{pointer-events:none}

/* squad (Sion, Udyr, Volibear, Rammus) */
.squad{display:flex; align-items:center; gap:18px; margin-right:10px}
.sq{position:relative; width:36px; height:36px; transform:rotate(45deg); overflow:hidden; cursor:pointer;
  border:1px solid var(--gold2); background:#1e2328; display:flex; align-items:center; justify-content:center; transition:.25s}
.sq img{position:absolute; left:-21%; top:-21%; width:142%; height:142%; object-fit:cover; transform:rotate(-45deg)}
.sq span{transform:rotate(-45deg); font-family:var(--serif); color:var(--muted)}
.sq:hover{border-color:var(--gold)}
.sq.active{border-color:var(--cyan); box-shadow:0 0 14px rgba(10,200,185,.6)}
.squad-label{font-size:10px; letter-spacing:.22em; text-transform:uppercase; color:var(--dim); margin-right:2px}

/* hero */
.hero{margin-top:14px; position:relative; overflow:hidden; display:grid; grid-template-columns:1fr auto; gap:24px; align-items:center; flex:none;
  min-height:160px; padding:19px 27px; border:0 solid rgba(200,170,110,.4); isolation:isolate;
  background:linear-gradient(120deg, rgba(10,200,185,.10), rgba(10,20,40,.55) 45%, rgba(1,10,19,.8))}
/* De rand wordt als laag BOVEN de artwork getekend (zelfde kleur: erft de randkleur van .hero, ook het
   meekleuren en knipperen). Zo kan de bewegende, door de GPU geschaalde artwork hem nooit meer bedekken. */
.hero::after{content:""; position:absolute; inset:0; border:1px solid; border-color:inherit; z-index:3; pointer-events:none}
.hero::before{content:""; position:absolute; left:0; top:0; bottom:0; width:3px; z-index:2; background:linear-gradient(var(--cyan),transparent)}
.hero > :not(.art):not(.art-name):not(.fx){position:relative; z-index:1}
.art{position:absolute; inset:0; z-index:0; pointer-events:none; overflow:hidden; clip-path:inset(0); contain:paint}
.art .sp{position:absolute; inset:0; background-size:cover; background-position:center 22%; opacity:0; transform:scale(1.04);
  will-change:opacity;
  transition:opacity 1.8s ease, transform 12s linear}
.art .sp.show{opacity:.62; transform:scale(1)}
.art::after{content:""; position:absolute; inset:0;
  background:linear-gradient(90deg, rgba(1,10,19,.97) 0%, rgba(1,10,19,.86) 24%, rgba(1,10,19,.32) 42%, rgba(1,10,19,.22) 66%, rgba(1,10,19,.6) 100%),
             linear-gradient(0deg, rgba(1,10,19,.6), transparent 50%)}
.art-name{position:absolute; right:22px; bottom:12px; z-index:1; font-family:var(--serif); font-size:12px; letter-spacing:.4em;
  text-transform:uppercase; color:rgba(240,230,210,.55); transition:opacity .6s}
.hero.alert{animation:pulse 1.1s ease-in-out infinite}
@keyframes pulse{0%,100%{box-shadow:0 0 0 rgba(10,200,185,0); border-color:rgba(200,170,110,.4)}
                 50%{box-shadow:0 0 34px rgba(10,200,185,.45); border-color:var(--cyan)}}
.eyebrow{font-size:11px; letter-spacing:.26em; text-transform:uppercase; color:var(--muted)}
.phase{font-family:var(--serif); font-size:34px; margin:4px 0 4px; letter-spacing:.03em; color:var(--cream)}
.phase-sub{font-size:14px; color:var(--cyan); min-height:20px}
.stats{display:flex; gap:34px}
.stat{text-align:right}
.stat .v{font-family:var(--serif); font-size:30px; color:var(--gold)}
.stat .k{margin-top:2px; font-size:10.5px; letter-spacing:.18em; text-transform:uppercase; color:var(--muted)}

/* cards */
.grid{display:grid; grid-template-columns:repeat(4, minmax(0,1fr)) minmax(0,.78fr); gap:12px; margin-top:14px; flex:none}
.card{position:relative; display:flex; flex-direction:column; gap:8px; min-height:184px; padding:12px 12px 10px;
  border:1px solid rgba(120,90,40,.85); background:linear-gradient(180deg, rgba(14,26,43,.96), rgba(1,10,19,.96));
  transition:opacity .25s, border-color .25s}
.card::after{content:""; position:absolute; inset:3px; border:1px solid rgba(200,170,110,.08); pointer-events:none}
.card:hover{border-color:var(--gold)}
.card.off{opacity:.42}
.card-h{display:flex; align-items:center; justify-content:space-between}
.card-t{font-size:11.5px; letter-spacing:.16em; text-transform:uppercase; color:var(--gold); white-space:nowrap}
.role-tag{margin-left:8px; color:var(--cyan); letter-spacing:.14em}
.spells-line{width:100%; margin-top:6px; font-size:11.5px; color:var(--muted)}
.spells-line b{color:var(--cream); font-weight:600}
.toggle{position:relative; width:44px; height:22px; flex:none; cursor:pointer; border-radius:11px; background:#1e2328; border:1px solid var(--gold2); transition:.2s}
.toggle::after{content:""; position:absolute; top:2px; left:2px; width:16px; height:16px; border-radius:50%; background:var(--muted); transition:.2s}
.toggle.on{background:rgba(10,200,185,.22); border-color:var(--cyan)}
.toggle.on::after{left:24px; background:var(--cyan); box-shadow:0 0 10px var(--cyan)}
.champs{display:flex; gap:9px; flex-wrap:wrap; min-height:44px; align-items:center}
.ch{position:relative; width:42px; height:42px; flex:none; display:flex; align-items:center; justify-content:center;
  border:1px solid var(--gold2); background:#1e2328; color:var(--muted); font-family:var(--serif); font-size:16px; transition:.25s}
.ch img{position:absolute; inset:0; width:100%; height:100%; object-fit:cover; display:block}
img.fail{display:none !important}
.ch .n{position:absolute; right:-6px; bottom:-6px; width:17px; height:17px; border-radius:50%; display:flex; align-items:center; justify-content:center;
  background:var(--bg0); border:1px solid var(--gold2); color:var(--gold); font-size:9.5px; font-family:var(--sans)}
.ch.done{border-color:var(--cyan); box-shadow:0 0 14px rgba(10,200,185,.65)}
.ch.done .n{border-color:var(--cyan); color:var(--cyan)}
.big{font-family:var(--serif); font-size:40px; line-height:1; color:var(--gold)}
.desc{font-size:12px; line-height:1.5; color:var(--muted)}
.vs{display:flex; gap:12px; align-items:center}
.vs .ch{width:48px; height:48px}
.vs .name{font-family:var(--serif); font-size:17px}
.vs .type{font-size:12px; color:var(--cyan)}
.runes{font-size:11.5px; line-height:1.55; color:var(--muted)}
.last{margin-top:auto; padding-top:10px; min-height:46px; border-top:1px solid rgba(120,90,40,.4); font-size:12.5px; line-height:1.45}

/* log */
.log{margin-top:14px; border:1px solid #664e25; background:rgba(2,10,19,.96); flex:1 1 auto; min-height:110px; display:flex; flex-direction:column}
.log-h{display:flex; justify-content:space-between; align-items:center; padding:8px 16px; border-bottom:1px solid rgba(120,90,40,.4); flex:none}
.log-h span{font-size:12px; letter-spacing:.18em; text-transform:uppercase; color:var(--gold)}
.log-h small{font-size:11px; color:var(--dim)}
#log{flex:1 1 auto; min-height:60px; overflow:auto; padding:8px 10px; font-size:13px; line-height:1.5}
.log{position:relative}
.chips{display:flex; gap:6px; flex-wrap:wrap; flex:1; margin:0 16px}
.chip{display:inline-flex; align-items:center; gap:6px; padding:2px 9px; border:1px solid #33333a; background:transparent;
  color:var(--dim); font:inherit; font-size:10px; letter-spacing:.14em; text-transform:uppercase; cursor:pointer; transition:.15s}
.chip::before{content:""; width:7px; height:7px; border-radius:50%; background:var(--c); opacity:.3}
.chip.on{color:var(--cream); border-color:color-mix(in srgb, var(--c) 55%, transparent)}
.chip.on::before{opacity:1; box-shadow:0 0 6px var(--c)}
.chip:hover{color:#fff}
/* elke regel: tijd | label | bericht, alles op dezelfde lijn (vaste regelhoogte 22px) */
.lg{--lh:22px; display:grid; grid-template-columns:62px 78px minmax(0, 1fr); column-gap:10px; align-items:start;
  padding:3px 8px; border-left:2px solid transparent; animation:lgin .55s ease-out}
.lg:hover{background:rgba(200,170,110,.05)}
.lg-t{height:var(--lh); line-height:var(--lh); font-family:Consolas,"Cascadia Mono",monospace; font-size:11.5px; color:var(--dim)}
.lg-tag{box-sizing:border-box; width:78px; height:18px; margin-top:2px; display:flex; align-items:center; justify-content:center;
  font-size:9.5px; line-height:1; letter-spacing:.14em; text-transform:uppercase; color:var(--c);
  border:1px solid color-mix(in srgb, var(--c) 45%, transparent); background:color-mix(in srgb, var(--c) 10%, transparent)}
.lg-m{min-height:var(--lh); line-height:var(--lh); color:var(--cream); white-space:pre-wrap; word-break:break-word}
.lg.k-success .lg-m{color:var(--green)}
.lg.k-warn .lg-m{color:var(--amber)}
.lg.k-hl .lg-m{color:var(--cyan)}
.lg.k-error{border-left-color:var(--red); background:rgba(232,64,87,.07)}
.lg.k-error .lg-m{color:#ff8a9a}
.cn{display:inline-flex; align-items:center; gap:4px; height:var(--lh, 22px); vertical-align:top; color:var(--gold); font-weight:600}
.cn img{box-sizing:border-box; width:16px; height:16px; flex:none; border:1px solid var(--gold2); object-fit:cover}
@keyframes lgin{from{opacity:0; transform:translateY(6px); background:rgba(10,200,185,.16)} to{opacity:1; transform:none}}
#log.hide-accept .lg[data-cat=accept], #log.hide-ban .lg[data-cat=ban], #log.hide-pick .lg[data-cat=pick],
#log.hide-runes .lg[data-cat=runes], #log.hide-spells .lg[data-cat=spells], #log.hide-items .lg[data-cat=items], #log.hide-swap .lg[data-cat=swap], #log.hide-system .lg[data-cat=system]{display:none}
.newmsg{position:absolute; right:22px; bottom:12px; display:none; padding:5px 12px; border:1px solid var(--cyan);
  background:rgba(1,10,19,.94); color:var(--cyan); font:inherit; font-size:10.5px; letter-spacing:.16em; text-transform:uppercase;
  cursor:pointer; box-shadow:0 0 14px rgba(10,200,185,.35)}
#log::-webkit-scrollbar{width:8px} #log::-webkit-scrollbar-thumb{background:var(--gold2)}
.row{display:flex; gap:14px; white-space:pre-wrap}
.row .t{flex:none; color:var(--dim)}
.k-success{color:var(--green)} .k-error{color:var(--red)} .k-warn{color:var(--amber)} .k-hl{color:var(--cyan)}

/* tabs */
.tabs{display:flex; gap:0; margin-left:18px; align-self:flex-end; margin-bottom:-13px; flex:none}
.tab{background:none; border:none; border-bottom:2px solid transparent; color:var(--muted); padding:10px 12px 11px;
  font:inherit; font-size:12px; letter-spacing:.14em; text-transform:uppercase; cursor:pointer; white-space:nowrap}
.tab:hover{color:var(--cream)}
.tab.active{color:var(--gold); border-bottom-color:var(--gold)}
.live-dot{display:none; width:7px; height:7px; margin-left:8px; border-radius:50%; background:var(--cyan); box-shadow:0 0 8px var(--cyan); vertical-align:middle}
.tab.has-live .live-dot{display:inline-block; animation:blink 1.2s infinite}
@keyframes blink{50%{opacity:.25}}
.view{display:flex; flex-direction:column; flex:1 1 auto; min-height:0}
.view.hidden{display:none}
/* ---- taalkeuze ---- */
/* letterafstand breekt Devanagari/Bengaals/Arabisch en ziet er bij Chinees vreemd uit */
html:is([lang=hi],[lang=bn],[lang=ar],[lang=zh]) body *:not(.notr):not(.notr *){letter-spacing:normal !important}
.lang-wrap{position:relative; flex:none}
.lang-btn{background:transparent; border:1px solid var(--gold2); color:var(--muted); padding:7px 10px; font:inherit; font-size:12px;
  letter-spacing:.08em; cursor:pointer; white-space:nowrap}
.lang-btn:hover{color:var(--cream); border-color:var(--gold)}
.lang-menu{display:none; position:absolute; top:calc(100% + 6px); right:0; z-index:50; min-width:190px; padding:4px;
  border:1px solid var(--gold); background:#06101d; box-shadow:0 10px 30px rgba(0,0,0,.6)}
.lang-menu.open{display:block}
.lang-menu button{display:flex; justify-content:space-between; gap:14px; width:100%; background:transparent; border:0; color:var(--cream);
  padding:7px 10px; font:inherit; font-size:13px; cursor:pointer; text-align:start}
.lang-menu button:hover{background:rgba(200,170,110,.12)}
.lang-menu button.on{color:var(--gold)}
.lang-menu button small{color:var(--dim); letter-spacing:.1em}
[dir=rtl] .lang-menu{right:auto; left:0}
.font-aa{font-family:var(--serif); font-size:14px; line-height:1; color:var(--cream)}
.font-menu{min-width:300px; max-height:600px; overflow:auto}
.font-menu button{display:grid; grid-template-columns:1fr; gap:1px; text-align:start; padding:8px 12px}
.fm-h{font-size:10.5px; letter-spacing:.18em; text-transform:uppercase; color:var(--muted); padding:6px 12px 4px}
.fm-n{font-size:19px; color:var(--gold); line-height:1.15}
.font-menu button.on .fm-n::after{content:"  ✓"; color:var(--cyan); font-family:"Segoe UI", sans-serif; font-size:14px}
.fm-s{font-size:12.5px; color:var(--cream); letter-spacing:0}
.font-menu button small{color:var(--muted); letter-spacing:0; font-size:11px; font-family:var(--sans)}
.nt-row{display:flex; gap:8px; flex-wrap:wrap; align-items:center}
.nt-msg{font-size:12.5px}
.nt-evs{display:flex; flex-direction:column; gap:6px; margin-top:4px}
.nt-how{margin-top:8px; line-height:1.5}
/* ---- Statistieken & Instellingen ---- */
.st-scroll{flex:1 1 auto; min-height:0; overflow:auto; padding:16px 4px 10px}
.st-empty{color:var(--muted); padding:30px 0; text-align:center}
.st-sec{margin-bottom:20px}
.st-h{display:flex; align-items:center; gap:14px; flex-wrap:wrap; margin:0 0 10px}
.st-t{font-family:var(--serif); font-size:19px; color:var(--gold); letter-spacing:.05em}
.st-sub{font-size:12px; color:var(--muted)}
.st-panel{position:relative; border:1px solid rgba(120,90,40,.85); padding:12px 14px;
  background:linear-gradient(180deg, rgba(14,26,43,.96), rgba(1,10,19,.96))}
.st-panel .card-t{margin-bottom:4px}
.st-grid{display:grid; grid-template-columns:1.25fr 1.25fr .9fr; gap:12px}
.st-seg{display:inline-flex; border:1px solid var(--gold2)}
.st-seg button{background:transparent; border:0; border-right:1px solid rgba(120,90,40,.5); color:var(--muted); padding:6px 14px;
  font:inherit; font-size:11.5px; letter-spacing:.14em; text-transform:uppercase; cursor:pointer}
.st-seg button:last-child{border-right:0}
.st-seg button:hover{color:var(--cream)}
.st-seg button.on{background:rgba(200,170,110,.15); color:var(--gold)}
.clist{display:flex; flex-wrap:wrap; gap:6px; min-height:44px; align-items:center; margin-top:8px}
.cchip{display:inline-flex; align-items:center; gap:6px; padding:3px 6px 3px 3px; border:1px solid var(--gold2);
  background:#0a1428; cursor:grab; user-select:none; font-size:13px; transition:border-color .15s, opacity .15s}
.cchip img{width:26px; height:26px; object-fit:cover}
.cchip .nr{color:var(--dim); font-size:11px; min-width:10px}
.cchip .x{color:var(--muted); cursor:pointer; padding:0 3px; font-size:15px; line-height:1}
.cchip .x:hover{color:var(--red)}
.cchip.drag{opacity:.35}
.cchip.over{border-color:var(--cyan); box-shadow:0 0 10px rgba(10,200,185,.35)}
.st-add{display:flex; gap:6px; margin-top:10px}
.inp{background:#010a13; border:1px solid var(--gold2); color:var(--cream); padding:5px 8px; font:inherit; font-size:13px; min-width:0}
.inp:focus{outline:none; border-color:var(--gold)}
.inp.bad{border-color:var(--red)}
select.inp{cursor:pointer; width:100%}
.btn.sm{padding:5px 12px; font-size:11px}
.st-spell{display:flex; align-items:center; gap:10px; margin-top:10px; font-size:13px}
.st-spell .key{display:inline-grid; place-items:center; width:24px; height:24px; border:1px solid var(--gold2); color:var(--gold); font-weight:600}
.st-prof{display:grid; grid-template-columns:minmax(150px,1.35fr) .95fr 1.05fr 1.5fr 1fr 1fr 64px 22px; gap:8px; align-items:center;
  padding:7px 0; border-bottom:1px solid rgba(120,90,40,.28)}
.st-prof.head{font-size:10.5px; letter-spacing:.16em; text-transform:uppercase; color:var(--muted); padding-top:0}
.st-prof .who{display:flex; align-items:center; gap:8px; font-size:14px}
.st-prof .who img{width:30px; height:30px; border:1px solid var(--gold2)}
.st-prof .x{color:var(--muted); cursor:pointer; font-size:17px; text-align:center}
.st-prof .x:hover{color:var(--red)}
.st-chk{display:flex; align-items:center; gap:7px; font-size:13px; cursor:pointer}
.st-chk input{accent-color:#0ac8b9; width:15px; height:15px}
.st-opts{display:flex; flex-direction:column; gap:12px}
.st-opts .row{display:flex; align-items:center; gap:12px; flex-wrap:wrap}
.st-saved{font-size:12px; color:var(--cyan); opacity:0; transition:opacity .3s; margin-left:auto}
.st-saved.on{opacity:1}
.st-kpis{display:grid; grid-template-columns:repeat(4, 1fr); gap:12px}
.st-kpi .v{font-family:var(--serif); font-size:30px; color:var(--gold); line-height:1.1}
.st-kpi .k{margin-top:4px; font-size:10.5px; letter-spacing:.18em; text-transform:uppercase; color:var(--muted)}
.st-kpi .s{font-size:12px; color:var(--muted); margin-top:2px}
.st-tbl{width:100%; border-collapse:collapse; font-size:13px}
.st-tbl th{font-weight:normal; text-align:left; font-size:10.5px; letter-spacing:.16em; text-transform:uppercase; color:var(--muted);
  padding:4px 8px; border-bottom:1px solid var(--line)}
.st-tbl td{padding:6px 8px; border-bottom:1px solid rgba(120,90,40,.2); vertical-align:middle}
.st-tbl img{width:24px; height:24px; vertical-align:middle; margin-right:7px; border:1px solid var(--gold2)}
.st-w{color:var(--green)} .st-l{color:var(--red)}
.st-bar{display:inline-block; width:90px; height:6px; background:#1e2328; vertical-align:middle; margin-right:8px; position:relative}
.st-bar i{position:absolute; inset:0 auto 0 0; background:var(--cyan)}
.st-best{color:var(--gold); font-size:11px; letter-spacing:.12em; margin-left:6px}
.st-ch{display:flex; align-items:center; gap:8px; margin-bottom:4px}
.st-ch img{width:26px; height:26px; border:1px solid var(--gold2); object-fit:cover}
.st-tbl td{white-space:nowrap}
.st-tbl td.st-wr{white-space:normal}
.st-two{display:grid; grid-template-columns:1fr 1fr; gap:12px}
/* ---- rune page-editor ---- */
.st-top{display:flex; align-items:center; gap:14px; margin-bottom:14px}
.rp-wrap{display:grid; grid-template-columns:260px 1fr; gap:14px; align-items:start}
.rp-list{max-height:480px; overflow:auto; padding:6px}
.rp-grp{font-size:10.5px; letter-spacing:.16em; text-transform:uppercase; color:var(--muted); margin:10px 6px 4px}
.rp-item{display:flex; align-items:center; gap:8px; padding:5px 8px; cursor:pointer; border:1px solid transparent; font-size:13px}
.rp-item:hover{background:rgba(200,170,110,.06)}
.rp-item.on{border-color:var(--gold); background:rgba(200,170,110,.1)}
.rp-item img{width:26px; height:26px; border:1px solid var(--gold2); object-fit:cover}
.rp-item .tag{margin-left:auto; font-size:9.5px; letter-spacing:.12em; text-transform:uppercase; color:var(--cyan)}
.rp-item .tag.own{color:var(--gold)}
.rp-head{display:flex; align-items:center; gap:12px; flex-wrap:wrap}
.rp-head img{width:40px; height:40px; border:1px solid var(--gold2)}
.rp-head .ttl{font-family:var(--serif); font-size:20px; color:var(--gold)}
.rp-head .sp{flex:1}
.rp-types{display:flex; flex-wrap:wrap; gap:4px; margin:12px 0 4px}
.rp-types button{position:relative; background:transparent; border:1px solid rgba(120,90,40,.7); color:var(--muted); padding:5px 11px;
  font:inherit; font-size:11.5px; letter-spacing:.08em; cursor:pointer}
.rp-types button:hover{color:var(--cream)}
.rp-types button.on{border-color:var(--gold); color:var(--gold); background:rgba(200,170,110,.12)}
.rp-types button.diff::after{content:""; position:absolute; top:3px; right:3px; width:5px; height:5px; border-radius:50%; background:var(--cyan)}
.rp-ed{display:grid; grid-template-columns:1fr 1fr; gap:22px; margin-top:12px}
.rp-lbl{font-size:10.5px; letter-spacing:.18em; text-transform:uppercase; color:var(--muted); margin:2px 0 8px}
.rp-trees{display:flex; gap:10px; margin-bottom:6px}
.rp-tree{width:40px; height:40px; border-radius:50%; border:1px solid var(--gold2); background:#0a1428; cursor:pointer; padding:0;
  display:grid; place-items:center; opacity:.5; color:var(--muted); font-size:10px; transition:.15s}
.rp-tree:hover{opacity:.85}
.rp-tree.on{opacity:1; border-color:var(--gold); box-shadow:0 0 12px rgba(200,170,110,.5); color:var(--gold)}
.rp-tree img{width:24px; height:24px}
.rp-tname{font-size:12px; color:var(--gold); margin:4px 0 6px; min-height:15px}
.rp-row{display:flex; gap:12px; justify-content:center; padding:7px 0; border-bottom:1px solid rgba(120,90,40,.18)}
.rn{position:relative; width:42px; height:42px; border-radius:50%; border:1px solid #3c3c41; background:#010a13; cursor:pointer;
  padding:0; display:grid; place-items:center; filter:grayscale(1) brightness(.55); transition:.15s; overflow:hidden}
.rn:hover{filter:grayscale(.2) brightness(.95)}
.rn.on{filter:none; border-color:var(--gold); box-shadow:0 0 10px rgba(200,170,110,.6)}
.rn img{position:absolute; inset:0; width:100%; height:100%}
.rn span{font-size:10px; color:var(--cream)}
.rn span.fb{display:none}
.rn.key{width:54px; height:54px}
.rn.shard{width:30px; height:30px}
.rp-sum{margin-top:12px; font-size:12.5px; color:var(--cream); line-height:1.6}
.rp-sum b{color:var(--gold); font-weight:600}
.rp-acts{display:flex; gap:8px; flex-wrap:wrap; margin-top:14px}
#view-live{position:relative}
#view-live > :not(.live-bg){position:relative; z-index:1}
.live-bg{position:absolute; inset:0; z-index:0; pointer-events:none; overflow:hidden; border-radius:14px}
.live-bg::after{content:""; position:absolute; inset:0;
  background:radial-gradient(ellipse 80% 70% at 50% 45%, rgba(1,10,19,.3), rgba(1,10,19,.85))}
.live-bg .lb{position:absolute; inset:-3%; background-size:cover; opacity:0; transition:opacity 2s ease;
  filter:saturate(.85) brightness(.7) blur(1px); animation:kbf 30s ease-in-out infinite alternate}
.live-bg .lb.show{opacity:.5}
.live-bg .lb video{position:absolute; inset:0; width:100%; height:100%; object-fit:cover; opacity:0; transition:opacity 1.4s ease}
.live-bg .lb video.on{opacity:1}

/* live: champ select + game */
.cs-top{margin-top:10px; flex:none; display:flex; align-items:center; justify-content:space-between; padding:10px 20px;
  border:1px solid rgba(200,170,110,.4); background:linear-gradient(120deg, rgba(10,200,185,.10), rgba(10,20,40,.55) 45%, rgba(1,10,19,.85))}
.cs-title{font-family:var(--serif); font-size:25px; margin:2px 0}
.cs-timer{font-family:var(--serif); font-size:38px; color:var(--gold); min-width:100px; text-align:right}
.cs-timer.urgent{color:var(--red)}
.myturn{display:inline-block; margin-left:14px; padding:3px 10px; vertical-align:middle; border:1px solid var(--cyan); color:var(--cyan);
  font-family:var(--sans); font-size:11px; letter-spacing:.18em; text-transform:uppercase; animation:pulse 1.1s infinite}
.cs-bans{flex:none; display:flex; justify-content:space-between; align-items:center; margin-top:10px; min-height:32px}
.banrow{display:flex; gap:6px; align-items:center}
.banrow .lbl{font-size:10.5px; letter-spacing:.18em; text-transform:uppercase; color:var(--dim); margin:0 6px}
.bn{position:relative; width:30px; height:30px; border:1px solid #5a2630; background:#1e2328; overflow:hidden;
  display:flex; align-items:center; justify-content:center; font-size:12px; color:var(--muted)}
.bn img{position:absolute; inset:0; width:100%; height:100%; object-fit:cover; filter:grayscale(1) brightness(.7)}
.bn::after{content:""; position:absolute; inset:0; background:linear-gradient(45deg, transparent 46%, var(--red) 47%, var(--red) 53%, transparent 54%)}
.teams{display:grid; grid-template-columns:1fr 1fr; gap:18px; margin-top:8px; flex:1 1 auto; min-height:0}
.team{display:flex; flex-direction:column; min-height:0}
.team-h{display:flex; justify-content:space-between; padding:0 4px 6px; font-size:12px; letter-spacing:.2em; text-transform:uppercase}
.team.blue .team-h{color:#5cb8ff} .team.red .team-h{color:#ff6b7f}
.team-h b{font-family:var(--serif); font-size:16px; letter-spacing:.05em; color:var(--cream)}
.slots{display:flex; flex-direction:column; gap:7px; flex:1 1 auto; min-height:0}
.slot{position:relative; flex:1 1 0; min-height:54px; max-height:88px; display:flex; align-items:center; gap:14px; padding:6px 14px;
  border:1px solid rgba(120,90,40,.55); background:linear-gradient(90deg, rgba(14,30,52,.95), rgba(1,10,19,.92))}
.team.blue .slot{border-left:3px solid #2b7fd6}
.team.red .slot{flex-direction:row-reverse; text-align:right; border-right:3px solid #c23b4e;
  background:linear-gradient(270deg, rgba(48,14,22,.92), rgba(1,10,19,.92))}
.slot{overflow:hidden}
.slot > :not(.sl-art){position:relative; z-index:1}
.sl-art{position:absolute; inset:2px; overflow:hidden; contain:paint; z-index:0; pointer-events:none; background-size:cover; background-position:center 22%;
  opacity:.75; transition:opacity .4s}
.team.blue .sl-art{-webkit-mask-image:linear-gradient(90deg, transparent 8%, rgba(0,0,0,.45) 38%, #000 75%);
  mask-image:linear-gradient(90deg, transparent 8%, rgba(0,0,0,.45) 38%, #000 75%)}
.team.red .sl-art{-webkit-mask-image:linear-gradient(270deg, transparent 8%, rgba(0,0,0,.45) 38%, #000 75%);
  mask-image:linear-gradient(270deg, transparent 8%, rgba(0,0,0,.45) 38%, #000 75%)}
.slot.hover .sl-art{opacity:.35}
.slot.dead .sl-art{opacity:.3}
.sl-name, .sl-sub, .sl-extra .v{text-shadow:0 1px 3px #000, 0 0 8px rgba(0,0,0,.8)}
.slot > .sl-opp{position:absolute; z-index:4}
.sl-opp{position:absolute; top:4px; left:8px; z-index:4; font:inherit; font-size:9.5px; letter-spacing:.1em; text-transform:uppercase;
  padding:1px 7px; cursor:pointer; color:var(--cream); background:rgba(1,10,19,.78); border:1px solid rgba(200,170,110,.45);
  opacity:0; transform:translateY(-2px); transition:opacity .18s, transform .18s, background .18s, border-color .18s}
.slot:hover .sl-opp{opacity:1; transform:none}
.sl-opp:hover{border-color:var(--gold); color:var(--gold)}
.sl-opp.on{opacity:1; transform:none; color:#1a1408; background:linear-gradient(90deg, #f0e6d2, var(--gold)); border-color:var(--gold); font-weight:600}
.slot.opp-on{box-shadow:inset 0 0 0 1px rgba(200,170,110,.75), inset 0 0 22px rgba(200,170,110,.18)}
.slot.me{border-color:var(--gold); box-shadow:inset 0 0 18px rgba(200,170,110,.14)}
.team.blue .slot.me{border-left:3px solid var(--gold)}
.slot.acting{animation:pulse 1.1s ease-in-out infinite}
.slot.dead{filter:grayscale(.85) brightness(.65)}
.slot.post, .slot.post .sl-art, .slot.post .sl-ch img{filter:none}
.sl-ch{position:relative; width:50px; height:50px; flex:none; display:flex; align-items:center; justify-content:center;
  border:1px solid var(--gold2); background:#1e2328; color:var(--muted); font-family:var(--serif); font-size:20px; overflow:hidden}
.sl-ch img{position:absolute; inset:0; width:100%; height:100%; object-fit:cover}
.slot.hover .sl-ch{border-style:dashed; border-color:var(--cyan)}
.slot.hover .sl-ch img{opacity:.45}
/* letter alleen als het champion-icoon niet geladen kan worden (anders schemert hij door een gehoverd icoon) */
.sl-ch > span, .bn > span{visibility:hidden}
.sl-ch:has(> img.fail) > span, .sl-ch:not(:has(> img)) > span, .bn:has(> img.fail) > span, .bn:not(:has(> img)) > span{visibility:visible}
.sl-art.sl-gone{opacity:0 !important; transition:opacity .8s ease !important}

.slot.locked .sl-ch{border-color:var(--gold)}
.sl-info{flex:1; min-width:0}
.sl-name{font-size:14.5px; color:var(--cream); white-space:nowrap; overflow:hidden; text-overflow:ellipsis}
.you{margin-left:6px; padding:0 6px; border:1px solid var(--gold); color:var(--gold); font-size:9.5px; letter-spacing:.16em; text-transform:uppercase; vertical-align:middle}
.sl-sub{margin-top:3px; font-size:12px; color:var(--muted); white-space:nowrap; overflow:hidden; text-overflow:ellipsis}
.sl-sub i{color:var(--cyan); font-style:normal}
.act{color:var(--cyan)}
.badge{display:inline-block; min-width:34px; text-align:center; padding:1px 5px; margin:0 6px 0 0; border:1px solid var(--gold2); color:var(--gold);
  font-size:10px; letter-spacing:.12em}
.team.red .badge{margin:0 0 0 6px}
.team.red .prob{margin:0 0 0 6px}
.badge.dim{color:var(--dim); border-color:#3c3c41}
.prob{color:var(--dim); font-size:11px; margin:0 6px 0 0}
.sl-extra{flex:none; display:flex; gap:6px; align-items:center; font-size:12px; color:var(--muted)}
.team.red .sl-extra{flex-direction:row-reverse}
.sl-extra img.sp{width:24px; height:24px; border:1px solid var(--gold2)}
.sl-ban{position:relative; width:26px; height:26px; border:1px solid #5a2630; overflow:hidden; margin-left:6px}
.sl-ban img{width:100%; height:100%; object-fit:cover; filter:grayscale(1) brightness(.75)}
.sl-ban::after{content:""; position:absolute; inset:0; background:linear-gradient(45deg, transparent 45%, var(--red) 46%, var(--red) 54%, transparent 55%)}
.sl-ban.hover{opacity:.55; border-style:dashed}
.stat-col{text-align:center; min-width:58px}
.stat-col .v{font-family:Consolas,"Cascadia Mono",monospace; font-size:14px; color:var(--cream)}
.stat-col .k{font-size:9.5px; letter-spacing:.14em; text-transform:uppercase; color:var(--dim)}
.respawn{color:var(--red); font-family:Consolas,monospace; font-size:13px; min-width:44px; text-align:center}
.cs-foot{flex:none; margin-top:10px; display:flex; gap:16px; align-items:flex-start; padding:5px 14px;
  border:1px solid rgba(120,90,40,.55); background:rgba(1,10,19,.85)}
.cs-foot .lbl{flex:none; line-height:26px; font-size:11px; letter-spacing:.18em; text-transform:uppercase; color:var(--gold)}
.mini-log{flex:1; min-width:0; min-height:22px; max-height:46px; overflow:hidden; font-size:12.5px; line-height:1.5}
.cs-foot .mini-log .lg{padding:1px 6px; min-height:0}
.mini-log .lg{animation:none; padding:2px 6px}
.mini-log .lg-m{white-space:nowrap; overflow:hidden; text-overflow:ellipsis}

.store-warn{display:none; position:fixed; left:50%; top:10px; transform:translateX(-50%); z-index:60; max-width:min(860px, 92vw);
  padding:10px 16px; background:rgba(60,12,20,.95); border:1px solid var(--red); color:#ffd9de; font-size:13px; line-height:1.45;
  box-shadow:0 8px 30px rgba(0,0,0,.5)}
.store-warn b{color:#fff} .store-warn code{font-family:inherit; color:var(--gold)}
.offline{position:fixed; inset:0; display:none; flex-direction:column; align-items:center; justify-content:center; gap:10px;
  background:rgba(1,10,19,.93); font-family:var(--serif); font-size:26px; color:var(--gold); z-index:10}
.offline small{font-family:var(--sans); font-size:14px; color:var(--muted)}
/* compacter: kleinere schakelaar, icoontjes en tekst in de kaarten */
.card .toggle{width:36px; height:19px; border-radius:10px}
.card .toggle::after{width:13px; height:13px}
.card .toggle.on::after{left:19px}
.card .champs{gap:8px; min-height:38px}
.card .ch{width:36px; height:36px; font-size:14px}
.card .ch .n{width:15px; height:15px; font-size:8.5px; right:-5px; bottom:-5px}
.card .big{font-size:34px}
.card .desc{font-size:11.5px; line-height:1.45}
.card .last{min-height:40px; padding-top:8px; font-size:12px}
/* Discord-kaart */
.nt-card .nt-state{display:flex; align-items:center; gap:8px; font-size:12px; color:var(--cream); min-height:38px}
.nt-card .nt-ico{width:30px; height:30px; flex:none; border-radius:50%; display:grid; place-items:center;
  background:rgba(88,101,242,.18); border:1px solid rgba(88,101,242,.6); color:#aab1ff; font-size:15px}
.nt-card.off .nt-ico, .nt-card.unset .nt-ico{filter:grayscale(1)}
.nt-chips{display:flex; flex-wrap:wrap; gap:5px}
.nt-chip{background:transparent; border:1px solid var(--gold2); color:var(--muted); font:inherit; font-size:10.5px;
  letter-spacing:.06em; padding:3px 7px; cursor:pointer; transition:.2s}
.nt-chip.on{border-color:var(--cyan); color:var(--cream); background:rgba(10,200,185,.12)}
.nt-chip:disabled{cursor:default; opacity:.5}
.nt-card .btn.sm{padding:5px 9px; font-size:10px}
/* ---- bewegende art en animaties ---- */
.art .sp.show{animation:kb 22s ease-in-out infinite alternate}
@keyframes kb{from{transform:scale(1.02) translate(0,0)} to{transform:scale(1.12) translate(-2.5%,-1.5%)}}
.art .hvw{position:absolute; top:0; bottom:0; left:26%; right:0; background-size:cover; background-position:50% 30%; background-repeat:no-repeat; opacity:0;
  transition:opacity 1.6s ease, background-position .6s ease, background-size .6s ease;
  -webkit-mask-image:linear-gradient(90deg, transparent 0%, #000 32%); mask-image:linear-gradient(90deg, transparent 0%, #000 32%)}
.art .hvw.show{opacity:.85}
/* de zoom loopt door tijdens het wegfaden ('act'), anders springt de oude art terug naar 100% */
.art .hvw.act{animation:kbf 24s ease-in-out infinite alternate; animation-delay:var(--ph, 0s)}
@keyframes kbf{from{transform:scale(1)} to{transform:scale(1.08)}}
.art .hvw video{position:absolute; left:0; top:0; width:100%; height:100%; object-fit:fill; max-width:none; opacity:0;
  transition:opacity 1.1s ease, left .6s ease, top .6s ease}
.art .hvw video.on{opacity:1}
.stat .v, .stat .k, .art-name{text-shadow:0 1px 10px rgba(1,10,19,.95), 0 0 2px rgba(1,10,19,.9)}
.fx{position:absolute; inset:0; width:100%; height:100%; z-index:0; pointer-events:none}
.logo{animation:glow 7s infinite}
.logo .bolt{animation:bolt 7s infinite}
@keyframes glow{0%,85%,100%{filter:drop-shadow(0 0 10px rgba(10,200,185,.35))} 90%{filter:drop-shadow(0 0 20px rgba(10,200,185,.95))}}
@keyframes bolt{0%,87%,100%{opacity:1} 88%{opacity:.3} 89%{opacity:1} 91%{opacity:.45} 92.5%{opacity:1}}
.view:not(.hidden){animation:viewin .38s ease both}
@keyframes viewin{from{opacity:0; transform:translateY(8px)}}
.phase.swap-in{animation:swapin .45s ease both}
@keyframes swapin{from{opacity:0; transform:translateY(6px); letter-spacing:.12em}}
.card.bump{animation:bump 1s ease}
@keyframes bump{0%{box-shadow:0 0 0 rgba(10,200,185,0)} 22%{box-shadow:0 0 24px rgba(10,200,185,.45); border-color:var(--cyan)} 100%{box-shadow:0 0 0 rgba(10,200,185,0)}}
.card.bump .last > *{animation:lastin .5s ease both}
@keyframes lastin{from{opacity:0; transform:translateX(-6px)}}
.v.pop, .big.pop{animation:pop .55s ease; transform-origin:right center}
.big.pop{transform-origin:left center}
@keyframes pop{40%{transform:scale(1.28); color:var(--cyan); text-shadow:0 0 14px rgba(10,200,185,.8)}}
.toggle::after{transition:left .35s cubic-bezier(.3,1.6,.5,1), background .2s, box-shadow .2s}
.pill.on .dot{animation:ripple 2.4s infinite}
@keyframes ripple{0%{box-shadow:0 0 0 0 rgba(61,220,151,.65)} 70%{box-shadow:0 0 0 9px rgba(61,220,151,0)} 100%{box-shadow:0 0 0 0 rgba(61,220,151,0)}}
.ch{transition:transform .2s} .ch:hover{transform:translateY(-2px)}
/* live */
/* zacht heen en weer deinen + heel licht 'ademen'; twee verschillende duren -> nooit hetzelfde ritme */
/* de uitsnede (.sl-art) staat stil en blijft 2px binnen de rand; alleen het beeld erin deint */
.sl-art.kb > img, .sl-art.kb > video, .sl-art.kb::before{animation:sway 11s ease-in-out infinite alternate, breathe 15s ease-in-out infinite alternate;
  animation-delay:var(--ph, 0s), var(--ph, 0s)}
@keyframes sway{from{translate:-1.1% .5%} to{translate:1.1% -.5%}}
@keyframes breathe{from{scale:1.06} to{scale:1.1}}
.sl-art.has-vid > img, .sl-art.has-vid > video, .sl-art.has-vid::before{animation:none}
.sl-art video{position:absolute; left:0; top:0; width:100%; height:100%; object-fit:fill; max-width:none; opacity:0; transition:opacity .8s}
.sl-art img.sl-img{position:absolute; left:0; top:0; width:100%; height:100%; object-fit:fill; max-width:none; opacity:0; transition:opacity .5s}
.sl-art img.sl-img.ok{opacity:1}
.sl-art::before{content:""; position:absolute; inset:-20px; background:var(--bg) center 25% / cover no-repeat; filter:blur(14px) brightness(.5) saturate(1.2); opacity:.8}
.sl-art video.on{opacity:1}
.slot.enter{animation:slotin .55s cubic-bezier(.2,.8,.2,1) both; animation-delay:var(--en, 0ms)}
.team.blue .slot{--dx:-26px} .team.red .slot{--dx:26px}
@keyframes slotin{from{opacity:0; transform:translateX(var(--dx))}}
.slot.just-locked{animation:lockflash 1s ease both; animation-delay:var(--lk, 0ms)}
@keyframes lockflash{0%{box-shadow:inset 0 0 0 rgba(240,230,210,0)} 18%{box-shadow:inset 0 0 44px rgba(240,230,210,.42), 0 0 20px rgba(200,170,110,.65); border-color:var(--gold)} 100%{box-shadow:inset 0 0 0 rgba(240,230,210,0)}}
.slot.just-locked::before{content:""; position:absolute; inset:0; z-index:2; pointer-events:none;
  background:linear-gradient(100deg, transparent 30%, rgba(255,240,200,.4) 50%, transparent 70%);
  transform:translateX(-100%); animation:sweep .9s ease both; animation-delay:var(--lk, 0ms)}
@keyframes sweep{to{transform:translateX(100%)}}
.slot.just-locked .sl-ch{animation:chpop .6s ease both; animation-delay:var(--lk, 0ms)}
@keyframes chpop{40%{transform:scale(1.2)}}
.slot.hover .sl-ch{animation:hoverpulse 1.4s ease-in-out infinite}
@keyframes hoverpulse{50%{box-shadow:0 0 12px rgba(10,200,185,.75)}}
.bn.new::after{animation:slash .5s ease-out both; animation-delay:var(--bd, 0ms)}
.bn.new img{animation:bangray .9s ease both; animation-delay:var(--bd, 0ms)}
@keyframes slash{from{clip-path:inset(0 100% 0 0)} to{clip-path:inset(0 0 0 0)}}
@keyframes bangray{from{filter:none; transform:scale(1.15)}}
.cs-timer.urgent{animation:tick 1s ease-in-out infinite}
@keyframes tick{0%{transform:scale(1.12); text-shadow:0 0 18px rgba(232,64,87,.7)} 35%{transform:scale(1)}}
@media (prefers-reduced-motion: reduce){
  *, *::before, *::after{animation:none !important; transition:none !important}
  .fx{display:none}
}

/* ---- matchup-kaart / suggesties (Live, champ select) ---- */
.cs-top{gap:18px}
.mu{flex:1 1 auto; min-width:0; max-width:560px; margin-left:auto; display:none}
.mu.on{display:block; animation:muin .5s ease both}
@keyframes muin{from{opacity:0; transform:translateY(6px)} to{opacity:1; transform:none}}
.mu-h{display:flex; align-items:center; gap:8px}
.mu-h img{width:34px; height:34px; border:1px solid var(--gold2); object-fit:cover}
.mu-x{font-family:var(--serif); font-style:italic; color:var(--muted); font-size:13px}
.mu-tt{margin-left:6px; min-width:0}
.mu-t{font-family:var(--serif); font-size:17px; color:var(--cream); white-space:nowrap; overflow:hidden; text-overflow:ellipsis}
.mu-t > span:first-child{color:var(--gold)}
.mu-s{font-size:11.5px; color:var(--muted)}
.mu-chips{display:flex; gap:6px; margin:7px 0 5px; flex-wrap:wrap}
.mu-chip{display:inline-flex; align-items:baseline; gap:6px; padding:3px 9px; border:1px solid rgba(200,170,110,.3);
  background:rgba(1,10,19,.55); font-size:12.5px; white-space:nowrap}
.mu-chip i{font-style:normal; font-size:10px; letter-spacing:.1em; text-transform:uppercase; color:var(--muted)}
.mu-chip b{color:var(--cream); font-weight:600}
.mu-chip b.st-w{color:var(--green)} .mu-chip b.st-l{color:var(--red)}
.mu-load{color:var(--muted); animation:blink 1.2s ease-in-out infinite}
@keyframes blink{50%{opacity:.35}}
.mu-tips{margin:0; padding:0; list-style:none; font-size:12.5px; line-height:1.45; color:var(--cream)}
.mu-tips li{position:relative; padding-inline-start:14px; white-space:nowrap; overflow:hidden; text-overflow:ellipsis; animation:muin .45s ease both; animation-delay:var(--d)}
.mu-tips li::before{content:""; position:absolute; inset-inline-start:2px; top:.6em; width:5px; height:5px; transform:rotate(45deg); background:var(--cyan)}
.mu-tips:hover li{white-space:normal}
.mu-none{font-size:12px; color:var(--muted)}
.mu-st{font-family:var(--serif); font-size:16px; color:var(--gold); margin-bottom:7px}
.mu-st span{font-family:inherit; font-size:11.5px; color:var(--muted)}
.sg-list{display:flex; gap:8px; flex-wrap:wrap}
.sg{display:flex; align-items:center; gap:8px; padding:5px 10px 5px 5px; border:1px solid var(--gold2); background:rgba(1,10,19,.6);
  color:var(--cream); cursor:pointer; font-family:inherit; text-align:left; max-width:250px; animation:muin .45s ease both; animation-delay:var(--d);
  transition:border-color .2s, box-shadow .2s}
.sg:hover{border-color:var(--gold); box-shadow:0 0 12px rgba(200,170,110,.25)}
.sg.on{border-color:var(--cyan); box-shadow:0 0 14px rgba(10,200,185,.35)}
.sg img{width:34px; height:34px; object-fit:cover; border:1px solid var(--gold2)}
.sg b{display:block; font-size:13px; font-weight:600}
.sg small{display:block; font-size:11px; color:var(--muted); line-height:1.3}

/* ---- rapportkaart na de game ---- */
.report{margin-top:14px; flex:none; position:relative; padding:14px 18px 12px; border:1px solid rgba(200,170,110,.45);
  background:linear-gradient(120deg, rgba(200,170,110,.08), rgba(10,20,40,.7) 40%, rgba(1,10,19,.92))}
.report.in{animation:grin .7s cubic-bezier(.2,.8,.2,1) both}
@keyframes grin{from{opacity:0; transform:translateY(-10px) scale(.985)} to{opacity:1; transform:none}}
.st-panel.report{margin-top:0}
.gr-head{display:flex; align-items:center; gap:14px}
.gr-head > img{width:52px; height:52px; object-fit:cover; border:1px solid var(--gold)}
.gr-res{font-family:var(--serif); font-size:24px; line-height:1.1}
.gr-meta{font-size:12px; color:var(--muted); margin-top:2px}
.gr-kda{font-family:var(--serif); font-size:24px; color:var(--cream); margin-left:10px; letter-spacing:.04em}
.gr-lp{font-family:var(--serif); font-size:26px; margin-right:12px}
.gr-lp.up{color:var(--green)} .gr-lp.down{color:var(--red)} .gr-lp.wait{color:var(--muted); font-size:16px; animation:blink 1.2s infinite}
.gr-rank{font-size:12px; color:var(--muted); border:1px solid rgba(200,170,110,.3); padding:3px 8px}
.gr-x{margin-left:8px; background:none; border:1px solid transparent; color:var(--muted); font-size:20px; line-height:1; cursor:pointer; padding:2px 7px}
.gr-x:hover{color:var(--cream); border-color:var(--gold2)}
.gr-change{margin:8px 0 0; font-family:var(--serif); font-size:15px; padding:5px 10px; display:inline-block}
.gr-change.promo{color:var(--gold); background:rgba(200,170,110,.12); border:1px solid rgba(200,170,110,.5); animation:shine 2.4s ease-in-out infinite}
.gr-change.demo{color:var(--red); background:rgba(232,64,87,.08); border:1px solid rgba(232,64,87,.4)}
@keyframes shine{50%{box-shadow:0 0 18px rgba(200,170,110,.45)}}
.gr-rows{display:grid; grid-template-columns:1fr 1fr; gap:6px 28px; margin-top:12px}
.gr-row{display:grid; grid-template-columns:90px 1fr 62px 80px; align-items:center; gap:10px; font-size:12.5px; animation:muin .5s ease both; animation-delay:var(--d)}
.gr-l{color:var(--muted); font-size:10.5px; letter-spacing:.14em; text-transform:uppercase}
.gr-bar{position:relative; height:8px; background:rgba(255,255,255,.06); border:1px solid rgba(200,170,110,.15)}
.gr-bar i{position:absolute; left:0; top:0; bottom:0; width:0; background:linear-gradient(90deg, rgba(200,170,110,.5), var(--gold));
  animation:grow 1s cubic-bezier(.2,.8,.2,1) both; animation-delay:inherit}
.gr-bar i.up{background:linear-gradient(90deg, rgba(61,220,151,.4), var(--green))}
.gr-bar i.down{background:linear-gradient(90deg, rgba(232,64,87,.35), var(--red))}
@keyframes grow{to{width:var(--w)}}
.gr-bar b{position:absolute; top:-4px; bottom:-4px; width:2px; margin-left:-1px; background:var(--cream); box-shadow:0 0 6px rgba(240,230,210,.6)}
.gr-v{text-align:right; color:var(--cream); font-variant-numeric:tabular-nums}
.gr-d{font-size:11.5px; font-variant-numeric:tabular-nums; white-space:nowrap}
.gr-d.up{color:var(--green)} .gr-d.down{color:var(--red)}
.gr-foot{margin-top:8px; font-size:11px; color:var(--muted)}

/* ---- LP-grafiek ---- */
:root{--acc:200,170,110; --acc2:10,200,185}
.lp-top{display:flex; align-items:center; gap:12px; margin-bottom:6px}
.lp-now{font-family:var(--serif); font-size:20px; color:var(--gold)}
.lp-diff{font-size:13px}
.lp-btns{display:flex; border:1px solid var(--gold2)}
.lp-btns button{background:none; border:none; border-left:1px solid var(--gold2); color:var(--muted); font:inherit; font-size:11px;
  letter-spacing:.1em; text-transform:uppercase; padding:5px 10px; cursor:pointer}
.lp-btns button:first-child{border-left:none}
.lp-btns button.on{color:var(--gold); background:rgba(200,170,110,.12)}
.lp-svg{display:block; width:100%; height:240px; overflow:visible}
.lp-svg text{font-family:inherit; font-size:11px; fill:var(--muted)}
.lp-tl{stroke:rgba(200,170,110,.35); stroke-width:1}
.lp-dl{stroke:rgba(200,170,110,.12); stroke-width:1; stroke-dasharray:3 5}
.lp-svg .lp-tt{fill:var(--gold); font-size:11.5px}
.lp-line{fill:none; stroke:rgb(var(--acc2)); stroke-width:2.2; stroke-linejoin:round; vector-effect:non-scaling-stroke;
  stroke-dasharray:3000; stroke-dashoffset:3000; animation:draw 1.4s ease forwards}
@keyframes draw{to{stroke-dashoffset:0}}
.lp-pt{fill:#0a1428; stroke:rgb(var(--acc2)); stroke-width:1.5; vector-effect:non-scaling-stroke}
.lp-promo{fill:var(--gold); stroke:#fff8; stroke-width:1} .lp-demo{fill:var(--red); stroke:#fff8; stroke-width:1}
.lp-svg .lp-promo-t{fill:var(--gold); font-size:11px} .lp-svg .lp-demo-t{fill:var(--red); font-size:11px}
.lp-empty{padding:6px 0}

/* ---- kleuraccent van je gekozen champion ---- */
.hero, .cs-top, .card, .report, .tab, .cs-timer, .live-bg{transition:border-color 1.4s ease, box-shadow 1.4s ease, color 1.4s ease}
body.accent .tab.active{color:rgb(var(--acc)); border-bottom-color:rgb(var(--acc))}
body.accent .hero, body.accent .cs-top, body.accent .report{border-color:rgba(var(--acc),.65);
  box-shadow:0 0 30px rgba(var(--acc),.16), inset 0 0 40px rgba(var(--acc),.07)}
body.accent .card{border-color:rgba(var(--acc),.4)}
body.accent .cs-timer:not(.urgent){color:rgb(var(--acc))}
body.accent .eyebrow{color:rgba(var(--acc),.85)}
body::after{content:""; position:fixed; inset:0; pointer-events:none; opacity:0; transition:opacity 1.6s ease;
  background:radial-gradient(ellipse 70% 45% at 50% -8%, rgba(var(--acc),.13), transparent 70%)}
body.accent::after{opacity:1}

/* ---- Statistieken: banner met geanimeerde splash art ---- */
.st-hero{position:relative; height:250px; margin:0 0 20px; overflow:hidden; border:1px solid rgba(200,170,110,.55); background:#050b14}
.sh-shade{position:absolute; inset:0; pointer-events:none;
  background:linear-gradient(90deg, rgba(1,10,19,.96) 0%, rgba(1,10,19,.82) 34%, rgba(1,10,19,.25) 62%, rgba(1,10,19,.55) 100%),
             linear-gradient(0deg, rgba(1,10,19,.85), transparent 45%)}
[dir=rtl] .sh-shade{background:linear-gradient(270deg, rgba(1,10,19,.96) 0%, rgba(1,10,19,.82) 34%, rgba(1,10,19,.25) 62%, rgba(1,10,19,.55) 100%),
             linear-gradient(0deg, rgba(1,10,19,.85), transparent 45%)}
.sh-body{position:relative; height:100%; display:flex; justify-content:space-between; align-items:stretch; padding:20px 24px 16px}
.sh-left{display:flex; flex-direction:column; justify-content:space-between; min-width:0}
.sh-eyebrow{font-size:11.5px; letter-spacing:.22em; text-transform:uppercase; color:var(--gold)}
.sh-rank{letter-spacing:.08em; color:var(--cream); text-transform:none; font-size:13px}
.sh-kpis{display:flex; align-items:center; gap:30px}
.sh-ring{position:relative; width:104px; height:104px; flex:none}
.sh-ring svg{width:100%; height:100%; transform:rotate(-90deg)}
.sh-ring circle{fill:none; stroke-width:7}
.sh-ring .bg{stroke:rgba(255,255,255,.08)}
.sh-ring .fg{stroke:var(--gold); stroke-linecap:round; transition:stroke-dashoffset 1.3s cubic-bezier(.2,.8,.2,1), stroke .4s;
  stroke-dashoffset:226.2; filter:drop-shadow(0 0 6px rgba(200,170,110,.5))}
.sh-ring .fg.good{stroke:var(--green); filter:drop-shadow(0 0 6px rgba(61,220,151,.55))}
.sh-ring .fg.bad{stroke:var(--red); filter:drop-shadow(0 0 6px rgba(232,64,87,.5))}
.sh-ring-v{position:absolute; inset:0; display:flex; flex-wrap:wrap; align-content:center; justify-content:center; text-align:center}
.sh-ring-v b{font-family:var(--serif); font-size:28px; color:var(--cream); font-weight:400}
.sh-ring-v small{font-size:13px; color:var(--muted); margin:9px 0 0 1px}
.sh-ring-v span{flex-basis:100%; font-size:9.5px; letter-spacing:.16em; text-transform:uppercase; color:var(--muted)}
.sh-kpi{display:flex; flex-direction:column; gap:3px}
.sh-kpi b{font-family:var(--serif); font-size:34px; font-weight:400; line-height:1; color:var(--cream); font-variant-numeric:tabular-nums}
.sh-kpi b i{font-style:normal; color:var(--muted); margin:0 3px}
.sh-kpi > span{font-size:10.5px; letter-spacing:.16em; text-transform:uppercase; color:var(--muted)}
.sh-streak{display:flex; align-items:center; gap:12px; min-height:24px}
.sh-pills{display:flex; gap:4px}
.sh-pill{width:22px; height:22px; display:grid; place-items:center; font-size:10.5px; font-weight:700; border:1px solid;
  animation:pillin .4s cubic-bezier(.3,1.6,.5,1) both; animation-delay:var(--d); cursor:default}
.sh-pill.w{color:var(--green); border-color:rgba(61,220,151,.6); background:rgba(61,220,151,.12)}
.sh-pill.l{color:var(--red); border-color:rgba(232,64,87,.55); background:rgba(232,64,87,.1)}
@keyframes pillin{from{opacity:0; transform:scale(.4)} to{opacity:1; transform:none}}
.sh-run{font-size:12px; letter-spacing:.06em}
.sh-run.w{color:var(--green)} .sh-run.l{color:var(--red)}
.sh-right{display:flex; flex-direction:column; align-items:flex-end; justify-content:flex-end; text-align:end; gap:2px; text-shadow:0 2px 10px #000}
.sh-ct{font-size:10.5px; letter-spacing:.2em; text-transform:uppercase; color:var(--gold)}
.sh-cn{font-family:var(--serif); font-size:34px; color:var(--cream); line-height:1.1; animation:muin .6s ease both}
.sh-cs{font-size:12.5px; color:var(--cream); opacity:.85}
.sh-nav{display:flex; align-items:center; gap:8px; margin-top:8px}
.sh-nav button{width:26px; height:26px; background:rgba(1,10,19,.6); border:1px solid var(--gold2); color:var(--gold); cursor:pointer; font-size:16px; line-height:1}
.sh-nav button:hover{border-color:var(--gold); background:rgba(200,170,110,.15)}
#sh-dots{display:flex; gap:5px}
#sh-dots i{width:7px; height:7px; border-radius:50%; background:rgba(240,230,210,.3); cursor:pointer; transition:.25s}
#sh-dots i.on{background:var(--gold); box-shadow:0 0 8px var(--gold); transform:scale(1.25)}

/* binnenkomen van de secties (alleen bij openen van het tabblad) */
.st-anim .st-sec{animation:muin .55s ease both; animation-delay:calc(var(--i, 0) * 90ms + 150ms)}
.st-bar i{animation:barw 1s cubic-bezier(.2,.8,.2,1) both}
@keyframes barw{from{width:0}}

/* champions van vandaag als kaarten */
.sc-grid{display:grid; grid-template-columns:repeat(auto-fill, minmax(150px, 1fr)); gap:10px}
.sc-card{position:relative; overflow:hidden; height:118px; padding:0; border:1px solid var(--gold2); background:#0a1428; color:var(--cream);
  font:inherit; text-align:start; cursor:pointer; animation:muin .45s ease both; animation-delay:var(--d); transition:border-color .25s, box-shadow .25s, transform .25s}
.sc-card:hover{border-color:var(--gold); transform:translateY(-2px); box-shadow:0 8px 20px rgba(0,0,0,.45)}
.sc-card.on{border-color:var(--cyan); box-shadow:0 0 16px rgba(10,200,185,.35)}
.sc-bg{position:absolute; inset:0; width:100%; height:100%; object-fit:cover; object-position:60% 20%; opacity:.5; transition:transform .6s ease, opacity .4s}
.sc-card:hover .sc-bg{transform:scale(1.08); opacity:.7}
.sc-body{position:absolute; inset:0; display:flex; flex-direction:column; justify-content:flex-end; gap:4px; padding:8px 10px;
  background:linear-gradient(0deg, rgba(1,10,19,.95) 10%, rgba(1,10,19,.35) 70%, transparent)}
.sc-n{display:flex; align-items:center; gap:6px; font-size:14px}
.sc-n img{width:22px; height:22px; border:1px solid var(--gold2)}
.sc-row{display:flex; justify-content:space-between; font-size:11.5px; color:var(--muted)}
.sc-bar{height:4px; background:rgba(255,255,255,.1)}
.sc-bar i{display:block; height:100%; width:0; background:linear-gradient(90deg, var(--cyan), var(--green)); animation:grow 1.1s cubic-bezier(.2,.8,.2,1) both; animation-delay:calc(var(--d) + 250ms)}
.lr-blk{margin-bottom:12px}

/* laatste games: klikbare rijen */
.rg-panel{padding:6px}
.rg-list{display:flex; flex-direction:column; gap:5px}
.rg{position:relative; border:1px solid rgba(120,90,40,.5); border-inline-start:3px solid; overflow:hidden; animation:muin .4s ease both; animation-delay:var(--d)}
.rg.win{border-inline-start-color:var(--green)} .rg.loss{border-inline-start-color:var(--red)}
.rg-row{position:relative; display:grid; grid-template-columns:64px minmax(150px,1.3fr) minmax(110px,1fr) 76px minmax(110px,1.2fr) 140px 16px;
  align-items:center; gap:10px; padding:7px 12px 7px 10px; cursor:pointer; font-size:13px}
.rg-bg{position:absolute; top:0; bottom:0; right:0; width:46%; height:100%; object-fit:cover; object-position:60% 25%; opacity:.16; pointer-events:none;
  -webkit-mask-image:linear-gradient(90deg, transparent, #000 60%); mask-image:linear-gradient(90deg, transparent, #000 60%); transition:opacity .3s}
[dir=rtl] .rg-bg{right:auto; left:0; -webkit-mask-image:linear-gradient(270deg, transparent, #000 60%); mask-image:linear-gradient(270deg, transparent, #000 60%)}
.rg:hover .rg-bg, .rg.open .rg-bg{opacity:.32}
.rg:hover{border-color:rgba(200,170,110,.7)}
.rg-res{font-size:11px; letter-spacing:.12em; text-transform:uppercase; position:relative}
.rg.win .rg-res{color:var(--green)} .rg.loss .rg-res{color:var(--red)}
.rg-ch, .rg-vs{display:flex; align-items:center; gap:8px; min-width:0; position:relative}
.rg-ch img{width:30px; height:30px; border:1px solid var(--gold2)}
.rg-vs img{width:22px; height:22px; border:1px solid var(--gold2); opacity:.85}
.rg-vs i{font-style:italic; font-family:var(--serif); color:var(--muted); font-size:12px}
.rg-ch small{display:block; font-size:11px; color:var(--muted)}
.rg-kda{font-family:var(--serif); font-size:15px; position:relative}
.rg-runes, .rg-ago{white-space:nowrap; overflow:hidden; text-overflow:ellipsis; position:relative}
.rg-arrow{color:var(--muted); transition:transform .3s; position:relative}
.rg.open .rg-arrow{transform:rotate(180deg); color:var(--gold)}
.rg-more{display:grid; grid-template-rows:0fr; transition:grid-template-rows .35s ease}
.rg.open .rg-more{grid-template-rows:1fr}
.rg-more > div{overflow:hidden; padding:0 14px}
.rg.open .rg-more > div{padding:4px 14px 12px}
.rg-more .gr-rows{margin-top:4px}
.rg:not(.open) .gr-bar i{animation:none}
.rg-none{padding:4px 0}

/* ---- Statistieken-banner: kunstpodium ---- */
.st-hero{--hc:200,170,110; --mx:0; --my:0; border-color:rgba(var(--hc),.6);
  box-shadow:0 0 42px rgba(var(--hc),.16), inset 0 0 70px rgba(var(--hc),.07);
  transform:perspective(1400px) rotateY(calc(var(--mx) * 1.1deg)) rotateX(calc(var(--my) * -0.9deg));
  transition:transform .45s ease-out, border-color 1.4s ease, box-shadow 1.4s ease}
.sh-media{position:absolute; inset:0; overflow:hidden; transform:translate(calc(var(--mx) * -14px), calc(var(--my) * -8px)) scale(1.05);
  transition:transform .6s ease-out}
.stg{position:absolute; inset:0; opacity:0; transition:opacity .01s 1.2s; transform-origin:var(--fx, 70%) var(--fy, 40%)}
.stg.front{opacity:1; z-index:2; transition:none; animation:kbz 22s ease-in-out infinite alternate}
.stg.front.in{animation:wipe 1.15s cubic-bezier(.75,0,.2,1) both, kbz 22s ease-in-out 1.15s infinite alternate}
@keyframes wipe{from{clip-path:polygon(0 0, 0 0, -22% 100%, -22% 100%); filter:brightness(1.8) saturate(1.3)}
  to{clip-path:polygon(0 0, 122% 0, 100% 100%, -22% 100%); filter:none}}
@keyframes kbz{from{transform:scale(1)} to{transform:scale(1.09)}}
.stg img, .stg video{position:absolute; left:0; top:0; width:100%; height:100%; object-fit:fill; max-width:none}
.stg video{opacity:0; transition:opacity 1s ease}
.stg .stg-bg{position:absolute; left:-30px; top:-30px; max-width:none; width:calc(100% + 60px); height:calc(100% + 60px); object-fit:cover; filter:blur(22px) brightness(.5) saturate(1.15)}
.stg img:not(.stg-bg), .stg video{position:absolute}
.stg.refit img:not(.stg-bg), .stg.refit video{transition:left 1.2s ease, top 1.2s ease, width 1.2s ease, height 1.2s ease, opacity 1s ease}

.stg video.on{opacity:1}
.sh-fx{position:absolute; inset:0; width:100%; height:100%; pointer-events:none; z-index:3; mix-blend-mode:screen;
  transform:translate(calc(var(--mx) * 9px), calc(var(--my) * 5px)); transition:transform .5s ease-out}
.st-hero .sh-shade{z-index:4}
.sh-wm{position:absolute; z-index:4; right:3%; bottom:-30px; font-family:var(--serif); font-size:128px; line-height:1; letter-spacing:.08em;
  text-transform:uppercase; white-space:nowrap; color:transparent; -webkit-text-stroke:1px rgba(var(--hc),.42); opacity:.5; pointer-events:none;
  transform:translateX(calc(var(--mx) * -22px)); transition:transform .6s ease-out}
.sh-wm.in{animation:wmin 1.6s cubic-bezier(.2,.8,.2,1) both}
@keyframes wmin{from{opacity:0; letter-spacing:.3em} to{opacity:.5}}
[dir=rtl] .sh-wm{right:auto; left:3%}
.sh-sweep{position:absolute; inset:0; z-index:5; pointer-events:none;
  background:linear-gradient(105deg, transparent 42%, rgba(255,255,255,.06) 48%, rgba(var(--hc),.16) 50%, transparent 57%);
  background-size:300% 100%; animation:sweep 10s ease-in-out infinite}
@keyframes sweep{0%{background-position:140% 0} 35%, 100%{background-position:-40% 0}}
.sh-cut{position:absolute; z-index:6; top:-15%; bottom:-15%; left:-6%; width:3px; pointer-events:none; opacity:0; transform:skewX(-12deg);
  background:linear-gradient(transparent, rgba(var(--hc),1) 30%, #fff 50%, rgba(var(--hc),1) 70%, transparent);
  box-shadow:0 0 22px 6px rgba(var(--hc),.75)}
.sh-cut.go{animation:cut 1.15s cubic-bezier(.75,0,.2,1)}
@keyframes cut{0%{left:-6%; opacity:1} 92%{opacity:1} 100%{left:112%; opacity:0}}
.st-hero .sh-body{z-index:7; transform:translate(calc(var(--mx) * 4px), calc(var(--my) * 3px)); transition:transform .5s ease-out}
.sh-cn{direction:ltr; unicode-bidi:isolate; perspective:400px; text-shadow:0 0 18px rgba(var(--hc),.65), 0 2px 10px #000}
.sh-cn span{display:inline-block; animation:letin .7s cubic-bezier(.2,.8,.2,1) both; animation-delay:calc(var(--i) * 40ms)}
@keyframes letin{from{opacity:0; transform:translateY(16px) rotateX(75deg); filter:blur(5px)} to{opacity:1; transform:none; filter:none}}
.sh-ring .fg{filter:drop-shadow(0 0 7px rgba(var(--hc),.55))}

/* kaarten: gezicht in beeld + video bij aanwijzen */
.sc-card .sc-bg.fit{inset:auto; object-fit:fill; max-width:none; opacity:0; transition:opacity .5s, transform .6s ease}
.sc-card .sc-bg.fit.ok{opacity:.55}
.sc-card:hover .sc-bg.fit.ok{opacity:.75; transform:scale(1.06)}
.sc-card .sc-bg.fit{transform-origin:var(--fx, 50%) var(--fy, 40%)}
.sc-v{position:absolute; object-fit:fill; max-width:none; opacity:0; transition:opacity .45s ease; pointer-events:none}
.sc-v.on{opacity:.9}
.sc-card:hover{box-shadow:0 10px 26px rgba(0,0,0,.5), 0 0 18px rgba(200,170,110,.25)}

/* rijen: gezicht in de strook */
.rg-art{position:absolute; top:0; bottom:0; right:0; width:46%; overflow:hidden; pointer-events:none;
  -webkit-mask-image:linear-gradient(90deg, transparent, #000 55%); mask-image:linear-gradient(90deg, transparent, #000 55%)}
[dir=rtl] .rg-art{right:auto; left:0; -webkit-mask-image:linear-gradient(270deg, transparent, #000 55%); mask-image:linear-gradient(270deg, transparent, #000 55%)}
.rg-art img{position:absolute; max-width:none; opacity:0; transition:opacity .5s}
.rg-art img.ok{opacity:.22}
.rg:hover .rg-art img.ok, .rg.open .rg-art img.ok{opacity:.42}

/* Overzicht-banner: vonken */
.art .ov-fx{position:absolute; inset:0; width:100%; height:100%; pointer-events:none; z-index:2; mix-blend-mode:screen}

/* ---- Instellingen > Champions ---- */
.ch-wrap{display:grid; grid-template-columns:230px minmax(0,1fr); gap:14px; align-items:start}
.ch-list{display:flex; flex-direction:column; gap:4px; padding:8px; position:sticky; top:0}
.ch-item{display:flex; align-items:center; gap:10px; padding:7px 8px; cursor:pointer; border:1px solid transparent; transition:.2s}
.ch-item img{width:34px; height:34px; border:1px solid var(--gold2)}
.ch-item b{display:block; font-size:13.5px; font-weight:600}
.ch-item small{display:block; font-size:11px; color:var(--muted)}
.ch-item:hover{background:rgba(200,170,110,.07)}
.cchip .cc-rn{color:var(--dim); cursor:pointer; padding:0 2px 0 4px; font-size:12px; line-height:1; transition:color .15s, text-shadow .15s}
.cchip .cc-rn.own{color:var(--gold)}
.cchip .cc-rn:hover{color:var(--cyan); text-shadow:0 0 8px rgba(10,200,185,.6)}
.ch-grp{display:flex; align-items:center; gap:8px; margin:8px 6px 2px; font-size:10.5px; letter-spacing:.12em; text-transform:uppercase; color:var(--gold); opacity:.85}
.ch-grp:first-child{margin-top:2px}
.ch-grp::after{content:""; flex:1; height:1px; background:linear-gradient(90deg, rgba(200,170,110,.35), transparent)}
.ch-grp span{order:2; color:var(--dim); letter-spacing:0; font-size:10.5px}
.ch-it{min-width:0}
.ch-st{display:inline-block; margin-top:2px; font-size:10px; padding:0 5px; border:1px solid rgba(160,155,140,.3); color:var(--dim); white-space:nowrap}
.ch-st.own{border-color:rgba(200,170,110,.5); color:var(--gold)}
.ch-roles button.pk::before{content:"★"; color:var(--gold); font-size:10px; margin-inline-end:5px}
.ch-pickinfo{margin-top:6px; font-size:12px; color:var(--cream)}
.ch-pickinfo .ch-pk{color:var(--gold); margin-inline-end:6px}
.ch-pickinfo .dim, .ch-pickinfo.dim{color:var(--muted)}
.ch-pkadd{color:var(--cyan); cursor:pointer} .ch-pkadd:hover{text-decoration:underline}
.ch-none{padding:8px 6px}
.ch-head .ch-del{margin-left:auto; align-self:flex-start}
.ch-del.armed, .ch-x.armed{color:#fff; background:var(--red); border-color:var(--red)}
.ch-item{position:relative}
.ch-x{margin-left:auto; width:22px; height:22px; flex:none; display:grid; place-items:center; cursor:pointer; font:inherit; font-size:14px; line-height:1;
  color:var(--muted); background:none; border:1px solid transparent; opacity:0; transition:opacity .15s, color .15s, border-color .15s}
.ch-item:hover .ch-x, .ch-x.armed{opacity:1} .ch-x:hover{color:var(--red); border-color:rgba(232,64,87,.5)}

.ch-item.on{border-color:var(--gold); background:rgba(200,170,110,.1)}
.ch-detail{padding:18px 20px}
.ch-head{display:flex; align-items:center; gap:14px; margin-bottom:6px}
.ch-head > img{width:56px; height:56px; border:1px solid var(--gold)}
.ch-name{font-family:var(--serif); font-size:26px; color:var(--cream); margin-bottom:6px}
.ch-roles button.has::after{content:""; display:inline-block; width:5px; height:5px; border-radius:50%; background:var(--cyan); margin-inline-start:6px; vertical-align:middle}
.ch-note{margin:4px 0 0}
.ch-step{display:flex; align-items:baseline; gap:10px; flex-wrap:wrap; margin:20px 0 10px}
.ch-num{width:22px; height:22px; flex:none; display:grid; place-items:center; border:1px solid var(--gold); color:var(--gold); font-size:12px; border-radius:50%}
.md-grid{display:grid; grid-template-columns:repeat(4, minmax(0,1fr)); gap:10px}
.md-card{display:flex; flex-direction:column; gap:5px; align-items:flex-start; text-align:start; padding:12px; background:rgba(1,10,19,.5);
  border:1px solid var(--gold2); color:var(--cream); font:inherit; cursor:pointer; transition:border-color .2s, box-shadow .2s, background .2s}
.md-card:hover{border-color:var(--gold)}
.md-card.on{border-color:var(--cyan); background:rgba(10,200,185,.08); box-shadow:0 0 14px rgba(10,200,185,.2)}
.md-card.off{opacity:.45; cursor:default}
.md-ico{font-size:18px; color:var(--gold)}
.md-card.on .md-ico{color:var(--cyan)}
.md-card b{font-size:13.5px}
.md-card small{font-size:11.5px; color:var(--muted); line-height:1.4}
.md-sel{margin-top:4px; width:100%}
.ch-extra{display:flex; align-items:center; gap:10px; flex-wrap:wrap; margin-top:10px; font-size:13px}
.ps-grid{display:grid; grid-template-columns:repeat(auto-fill, minmax(230px, 1fr)); gap:10px}
.ps-card{display:flex; flex-direction:column; gap:8px; padding:12px; border:1px solid var(--gold2); background:rgba(1,10,19,.55);
  animation:muin .4s ease both; animation-delay:var(--d, 0ms); transition:border-color .2s, opacity .2s}
.ps-card.edit{border-color:var(--cyan); box-shadow:0 0 14px rgba(10,200,185,.2)}
.ps-card.dim{opacity:.55}
.ps-top{display:flex; gap:6px}
.ps-top .ps-name{flex:1 1 auto; width:auto; min-width:0; font-weight:600}
.ps-top .ps-kind{flex:0 0 118px; width:118px}
.ps-badges{display:flex; gap:5px; min-height:18px}
.ps-badge{font-size:10px; letter-spacing:.1em; text-transform:uppercase; padding:2px 6px; border:1px solid var(--gold); color:var(--gold)}
.ps-badge.fix{border-color:var(--cyan); color:var(--cyan)}
.ps-badge.dim{border-color:var(--gold2); color:var(--muted)}
.ps-runes{display:flex; align-items:center; gap:10px}
.ps-key img, .ps-key i{width:44px; height:44px; display:block; border-radius:50%; background:#000; border:1px solid var(--gold2)}
.ps-small{display:flex; align-items:center; gap:4px; flex-wrap:wrap}
.ps-small img, .ps-small i{width:22px; height:22px; border-radius:50%; background:#000; font-style:normal; font-size:9px; display:inline-grid; place-items:center}
.ps-small img.tr{background:transparent; border-radius:0}
.ps-small b{width:1px; height:18px; background:var(--gold2); margin:0 3px}
.ps-names{font-size:11.5px; color:var(--muted)}
.ps-when{font-size:11.5px; color:var(--cream); line-height:1.45; border-inline-start:2px solid var(--cyan); padding-inline-start:8px}
.ps-when b{color:var(--cyan); font-weight:600}
.ps-acts{display:flex; gap:6px; flex-wrap:wrap; margin-top:auto}
.ps-acts .btn.on{border-color:var(--cyan); color:var(--cyan)}
.ps-plus{align-items:center; justify-content:center; min-height:150px; color:var(--muted); font:inherit; cursor:pointer; border-style:dashed}
.ps-plus span{font-size:30px; color:var(--gold); line-height:1}
.ps-plus:hover{color:var(--cream); border-color:var(--gold)}
.ps-new .inp{width:100%}
.ch-hidden{margin-top:8px} .ch-hidden a{cursor:pointer; color:var(--gold); margin-inline-start:8px}
.ch-editor{margin-top:12px; border-color:var(--cyan)}
.ch-ed-h{font-size:13px; margin-bottom:8px}
.ch-promo{display:flex; align-items:center; gap:14px; width:100%; text-align:start; cursor:pointer; color:var(--cream); font:inherit; transition:border-color .2s}
.ch-promo:hover{border-color:var(--gold)}
.ch-promo b{display:block; font-size:14px} .ch-promo small{display:block; color:var(--muted); font-size:12px; margin-top:2px}
.ch-promo-ico{font-size:22px; color:var(--gold)} .ch-promo-go{margin-inline-start:auto; font-size:24px; color:var(--gold)}

/* ---- Live: game-inzicht ---- */
/* ---- Live: alles op één scherm. Links beide teams (compact), rechts het inzicht ---- */
.live-main{flex:1 1 auto; min-height:0; display:grid; grid-template-columns:272px minmax(0,1fr) 272px; gap:12px; margin-top:8px}
.live-main.wide-teams{grid-template-columns:318px minmax(0,1fr) 318px}
.live-main.solo{grid-template-columns:1fr 1fr}
.live-main.solo .live-side{display:none}
.live-main.no-teams{grid-template-columns:minmax(0,1fr)} .live-main.no-teams .team{display:none}
.live-main .team{display:flex; flex-direction:column; min-height:0}
.live-main .team-h{align-items:center; gap:8px; padding:0 2px 5px; font-size:11px; min-height:22px}
.live-main .team.blue .team-h > span:first-child{flex:1}
.live-main .team.red .team-h > span:last-child{flex:1; text-align:right}
.live-main .banrow{gap:3px} .live-main .bn{width:20px; height:20px}
.live-main .slots{gap:6px}
.live-main .slot{min-height:44px; max-height:86px; gap:9px; padding:4px 9px}
.live-main .sl-ch{width:42px; height:42px}
.live-main .sl-name{font-size:13.5px} .live-main .sl-sub{font-size:11.5px; margin-top:1px}
.live-main .sl-extra{gap:4px} .live-main .sl-extra img.sp{width:20px; height:20px} .live-main .sl-ban{width:20px; height:20px; margin-left:2px}
.live-main .stat-col .v{font-size:12.5px} .live-main .stat-col .k{font-size:9px}
.live-side{min-height:0; display:flex; flex-direction:column; gap:8px; overflow:hidden}
.live-side .mu{flex:none; max-width:none; margin:0; padding:9px 12px; border:1px solid rgba(200,170,110,.3); background:rgba(1,10,19,.72)}
.live-side .intel{flex:1 1 auto; min-height:0; margin:0}
.live-side .intel.on{display:block}
.iv{display:flex; flex-direction:column; gap:8px; height:100%; min-height:0}
.iv .in-card{min-height:0; overflow:auto; scrollbar-width:none; padding:9px 12px}
.iv .in-card::-webkit-scrollbar{display:none}
.iv .in-h{font-size:14px; margin-bottom:6px}
/* winkans als strook */
.iv .in-pred{flex:none; display:grid; grid-template-columns:62px auto minmax(0,1fr); gap:4px 12px; align-items:center}
.iv .in-pred .in-h{grid-column:2; grid-row:1; margin:0}
.iv .in-ring{width:62px; height:62px; margin:0; grid-column:1; grid-row:1 / span 2}
.iv .in-ring circle{stroke-width:8}
.iv .in-rv b{font-size:20px} .iv .in-rv small{font-size:10px}
.iv .in-conf{grid-column:2; grid-row:2; text-align:start; margin:0}
.iv .in-parts{grid-column:3; grid-row:1 / span 2; margin:0; display:flex; flex-wrap:wrap; flex-direction:row; gap:5px; align-content:center}
.iv .in-pt{display:inline-flex; gap:5px; align-items:baseline; padding:2px 7px; border:1px solid rgba(200,170,110,.22); font-size:10.5px; grid-template-columns:none}
.iv .in-pt .in-pb{display:none}
.iv .in-pt .in-pl{white-space:nowrap; color:var(--muted)}
.iv .in-pt b{font-size:11px}
.iv .in-pt.in-msg{border:0; padding:0}
/* lanes */
.iv .in-lanes{flex:none}
.iv .in-row{padding:3px 4px; gap:8px; grid-template-columns:30px minmax(0,1fr) minmax(150px,1.1fr) minmax(0,1fr)}
.iv .in-al img, .iv .in-en img, .iv .in-q{width:24px; height:24px}
.iv .in-al, .iv .in-en{font-size:12px}
.iv .in-tags{margin-top:1px}
/* tabbladen voor de rest */
.iv .in-tabs{flex:1 1 auto; display:flex; flex-direction:column; min-height:0; padding:0; overflow:hidden}
.it-bar{display:flex; gap:2px; border-bottom:1px solid rgba(200,170,110,.2); flex:none; padding:0 6px}
.it-bar button{background:none; border:0; border-bottom:2px solid transparent; color:var(--muted); font:inherit; font-size:12px; padding:8px 10px 6px; cursor:pointer; letter-spacing:.03em}
.it-bar button:hover{color:var(--cream)}
.it-bar button.on{color:var(--gold); border-bottom-color:var(--gold)}
.it-body{flex:1 1 auto; min-height:0; overflow:auto; scrollbar-width:none; padding:9px 12px}
.it-body::-webkit-scrollbar{display:none}
.it-pane{display:none} .it-pane.on{display:block; animation:muin .35s ease both}
.it-pane .in-card{border:0; background:none; padding:0}
.it-pane .in-h{display:none}
.iv .in-plan{gap:7px} .iv .in-plan p{font-size:11.5px}
.iv .in-plan li > div > p, .iv .ph-list p, .iv .in-tips li{display:-webkit-box; -webkit-line-clamp:2; -webkit-box-orient:vertical; overflow:hidden}
.iv .in-plan li:hover > div > p, .iv .ph-list li:hover p, .iv .in-tips li:hover{-webkit-line-clamp:unset}
.iv .cp-wrap{grid-template-columns:minmax(0,1fr) 170px; gap:12px}
.iv .cv-cols{height:50px} .iv .cv-bars{height:36px}
.iv .ph-list li{grid-template-columns:64px minmax(0,1fr); gap:8px}
.iv .ph-t{font-size:9.5px; line-height:1.3}
.live-side .gp-grid{grid-template-columns:repeat(2, minmax(0,1fr)); align-content:start; gap:8px}
.live-side .gp-grid .gp-tips, .live-side .gp-grid .gp-adv{grid-column:1 / -1}
.live-side .gp-grid .in-card{padding:9px 12px}
.live-side .gp-tl li{display:-webkit-box; -webkit-line-clamp:3; -webkit-box-orient:vertical; overflow:hidden}
.live-side .pg-grid{grid-template-columns:1fr; align-items:start; gap:8px}
.live-side .pg-grid .in-card{padding:10px 12px}
.live-side .pg-grid .gg-svg{height:140px}
/* ---- Live: middenkolom met meer ruimte voor gank-plan / teams ---- */
.iv .in-rows{max-height:200px; overflow:hidden; transition:max-height .45s cubic-bezier(.2,.8,.2,1), opacity .3s}
.iv .in-strip{display:grid; grid-template-columns:repeat(5, 1fr); gap:6px; max-height:0; opacity:0; overflow:hidden; transition:max-height .45s cubic-bezier(.2,.8,.2,1), opacity .3s}
.iv.iv-compact .in-rows{max-height:0; opacity:0}
.iv.iv-compact .in-strip{max-height:40px; opacity:1}
.iv.iv-compact .in-lt > span{display:none}
.in-sc{display:flex; align-items:center; justify-content:space-between; gap:4px; padding:3px 5px; border:1px solid rgba(200,170,110,.18); background:rgba(1,10,19,.4); font-size:11px; min-width:0}
.in-sc .r{font-size:9px; letter-spacing:.1em; color:var(--muted)}
.in-sc img, .in-sc .in-q{width:20px; height:20px}
.in-sc b{font-weight:600; color:var(--muted)}
.in-sc.win b{color:var(--green)} .in-sc.lose b{color:var(--red)} .in-sc.even b{color:var(--gold)}
.in-sc.me{border-color:var(--gold)}
.it-bar button.fresh{position:relative}
.it-bar button.fresh::after{content:""; position:absolute; top:6px; right:2px; width:6px; height:6px; border-radius:50%; background:var(--cyan); box-shadow:0 0 8px var(--cyan); animation:freshp 1.6s ease-in-out infinite}
@keyframes freshp{50%{opacity:.35}}
.it-mu .mu-st{font-size:11px; color:var(--muted); margin-bottom:8px} .it-mu .mu-st span{color:var(--muted)}
.it-mu .ba-list, .it-mu .sg-list{display:grid; grid-template-columns:repeat(2, minmax(0,1fr)); gap:8px}

.iv .in-lanes{flex:none; max-height:260px; transition:max-height .4s cubic-bezier(.2,.8,.2,1), opacity .3s, padding .4s, margin .4s, border-color .3s}
.iv.iv-grow .in-lanes{max-height:0; opacity:0; padding-top:0; padding-bottom:0; margin-bottom:-8px; border-color:transparent; pointer-events:none}
.iv .in-lh{display:flex; flex-wrap:nowrap; align-items:center; justify-content:space-between; gap:10px; margin-bottom:4px}
.iv .in-lt{display:flex; flex-wrap:wrap; align-items:baseline; gap:2px 8px; min-width:0; font-size:14px}
.iv .in-lt > span{font-family:var(--sans, inherit); font-size:11px; color:var(--muted)}
.in-winpill{display:flex; align-items:center; gap:8px; flex:none; background:rgba(1,10,19,.55); border:1px solid rgba(200,170,110,.3); padding:3px 10px 3px 4px; cursor:pointer; color:var(--cream); font:inherit; transition:border-color .2s, background .2s}
.in-winpill:hover{border-color:var(--gold); background:rgba(200,170,110,.08)}
.in-winpill > span{display:flex; flex-direction:column; text-align:left; line-height:1.15}
.in-winpill b{font-family:var(--serif); font-weight:400; font-size:13px; color:var(--gold)}
.in-winpill small{font-size:9.5px; letter-spacing:.08em; color:var(--muted); text-transform:uppercase}
.iv .in-ring.mini{width:40px; height:40px; margin:0}
.iv .in-ring.mini circle{stroke-width:9}
.iv .in-ring.mini .in-rv b{font-size:13px} .iv .in-ring.mini .in-rv small{font-size:8px}
.iv .in-row{padding:2px 4px}
.iv .in-al img, .iv .in-en img, .iv .in-q{width:22px; height:22px}
.in-pred-tab{display:grid; grid-template-columns:96px minmax(0,1fr); gap:16px; align-items:center; padding:4px 2px}
.in-pred-tab .in-ring{width:96px; height:96px; margin:0}
.in-pred-tab .in-conf{text-align:start; margin-bottom:8px}
.in-pred-tab .in-parts{display:flex; flex-direction:column; gap:6px}
.in-pred-tab .in-pt{display:grid; grid-template-columns:minmax(0,1fr) 90px 46px; border:0; padding:0; font-size:12px}
.in-pred-tab .in-pt .in-pb{display:block}
.in-pred-tab .in-pt .in-pl{white-space:normal; color:var(--cream); text-align:left}
.in-pred-tab .in-parts{max-width:560px}
.it-bar .it-grow{margin-left:auto; display:flex; align-items:center; gap:5px; color:var(--muted); font-size:11px; letter-spacing:.08em; text-transform:uppercase}
.it-bar .it-grow:hover{color:var(--gold)}
.iv.iv-grow .in-plan li > div > p, .iv.iv-grow .ph-list p, .iv.iv-grow .in-tips li{-webkit-line-clamp:unset}
.iv.iv-grow .in-plan{gap:10px} .iv.iv-grow .in-plan p{font-size:12.5px}
.it-body.ovf{-webkit-mask-image:linear-gradient(180deg, #000 calc(100% - 22px), transparent); mask-image:linear-gradient(180deg, #000 calc(100% - 22px), transparent)}
/* soepele overgangen als waarden veranderen */
.in-bar i, .in-pb i, .cp-dmg i, .gp-bar i, .gl-seg i{transition:width .9s cubic-bezier(.2,.8,.2,1), background .6s ease}
.cv-bars i{transition:height .9s cubic-bezier(.2,.8,.2,1)}
.in-ring .fg{transition:stroke-dashoffset 1.2s cubic-bezier(.2,.8,.2,1), stroke .6s}
.in-wr, .in-st, .in-pt b, .in-rv b{transition:color .6s ease}
.intel{display:none; margin:14px 0 4px}
.intel.on{display:block; animation:muin .5s ease both}
.in-grid{display:grid; grid-template-columns:280px minmax(0,1fr) 320px; gap:12px; align-items:stretch}
.in-card{border:1px solid rgba(200,170,110,.35); background:linear-gradient(180deg, rgba(10,20,40,.78), rgba(1,10,19,.85)); padding:12px 14px; min-width:0}
.in-h{font-family:var(--serif); font-size:16px; color:var(--gold); margin-bottom:10px; display:flex; flex-wrap:wrap; align-items:baseline; gap:4px 8px}
.in-h span{font-family:var(--sans, inherit); font-size:11px; color:var(--muted)}
.in-ring{position:relative; width:116px; height:116px; margin:0 auto 4px}
.in-conf{text-align:center; font-size:10px; letter-spacing:.12em; text-transform:uppercase; color:var(--muted); margin-bottom:10px}
.in-ring svg{width:100%; height:100%; transform:rotate(-90deg)}
.in-ring circle{fill:none; stroke-width:7}
.in-ring .bg{stroke:rgba(255,255,255,.07)}
.in-ring .fg{stroke:var(--gold); stroke-linecap:round; transition:stroke-dashoffset 1.4s cubic-bezier(.2,.8,.2,1), stroke .6s}
.in-ring.up .fg{stroke:var(--green)} .in-ring.down .fg{stroke:var(--red)} .in-ring.even .fg{stroke:var(--gold)}
.in-ring.up{filter:drop-shadow(0 0 10px rgba(80,200,120,.35))} .in-ring.down{filter:drop-shadow(0 0 10px rgba(230,80,80,.3))}
.in-rv{position:absolute; inset:0; display:flex; flex-direction:column; align-items:center; justify-content:center}
.in-rv b{font-family:var(--serif); font-size:36px; color:var(--cream); line-height:1}
.in-rv small{font-size:13px; color:var(--muted); margin-top:-4px}
.in-rv span{font-size:9.5px; letter-spacing:.1em; text-transform:uppercase; color:var(--muted); margin-top:3px}
.in-parts{display:flex; flex-direction:column; gap:6px}
.in-pt{display:grid; grid-template-columns:minmax(0,1fr) 46px 46px; align-items:center; gap:6px; font-size:11.5px; animation:muin .45s ease both; animation-delay:var(--d)}
.in-pl{color:var(--cream); min-width:0; line-height:1.3}
.in-pt.in-msg{grid-template-columns:1fr} .in-pt.in-msg .in-pl{color:var(--muted)}
.in-pb{position:relative; height:5px; background:rgba(255,255,255,.06)}
.in-pb::before{content:""; position:absolute; left:50%; top:-2px; bottom:-2px; width:1px; background:rgba(255,255,255,.25)}
.in-pb i{position:absolute; top:0; bottom:0; width:var(--w); animation:growx .9s cubic-bezier(.2,.8,.2,1) both; animation-delay:inherit}
.in-pb i.up{left:50%; background:var(--green); transform-origin:left} .in-pb i.down{right:50%; background:var(--red); transform-origin:right}
[dir=rtl] .in-pb i.up{left:auto; right:50%; transform-origin:right} [dir=rtl] .in-pb i.down{right:auto; left:50%; transform-origin:left}
@keyframes growx{from{transform:scaleX(0)} to{transform:scaleX(1)}}
.in-pt b{text-align:end; font-weight:600; font-size:12px}
.in-row{display:grid; grid-template-columns:34px minmax(0,1fr) minmax(120px,1.1fr) minmax(0,1fr); align-items:center; gap:8px; padding:5px 6px;
  border-inline-start:2px solid transparent; animation:muin .45s ease both; animation-delay:var(--d)}
.in-row + .in-row{border-top:1px solid rgba(200,170,110,.1)}
.in-row.me{border-inline-start-color:var(--gold); background:linear-gradient(90deg, rgba(200,170,110,.12), transparent)}
[dir=rtl] .in-row.me{background:linear-gradient(270deg, rgba(200,170,110,.12), transparent)}
.in-role{font-size:10px; letter-spacing:.12em; color:var(--muted)}
.in-al, .in-en{display:flex; align-items:center; gap:7px; min-width:0; font-size:13px; color:var(--cream)}
.in-en{justify-content:flex-end; text-align:end}
.in-al > span, .in-en > span{overflow:hidden; text-overflow:ellipsis; white-space:nowrap}
.in-al img, .in-en img{width:28px; height:28px; border:1px solid var(--gold2); object-fit:cover; flex:none}
.in-row.me .in-al img{border-color:var(--gold)}
.in-q{width:28px; height:28px; flex:none; display:grid; place-items:center; border:1px dashed rgba(200,170,110,.3); color:var(--muted); font-style:normal; font-size:12px}
.in-prob{font-size:10px; color:var(--muted)} .in-prob.low{color:var(--red)}
.in-mid{display:grid; grid-template-columns:minmax(0,1fr) 46px; grid-template-rows:auto auto; align-items:center; column-gap:7px}
.in-bar{position:relative; height:6px; background:rgba(255,255,255,.06); overflow:hidden}
.in-bar em{position:absolute; left:50%; top:0; bottom:0; width:1px; background:rgba(255,255,255,.35)}
.in-bar i{position:absolute; left:0; top:0; bottom:0; width:var(--w); background:var(--gold); transform-origin:left; animation:growx 1s cubic-bezier(.2,.8,.2,1) both; animation-delay:var(--d)}
[dir=rtl] .in-bar i{left:auto; right:0; transform-origin:right}
.in-bar.win i{background:linear-gradient(90deg, rgba(80,200,120,.3), var(--green))} .in-bar.lose i{background:linear-gradient(90deg, rgba(230,80,80,.3), var(--red))}
.in-wr{font-size:12.5px; text-align:end; color:var(--cream)} .in-wr.win{color:var(--green)} .in-wr.lose{color:var(--red)}
.in-tags{grid-column:1 / -1; display:flex; align-items:center; gap:8px; margin-top:3px}
.in-st, .in-gank{font-size:9.5px; letter-spacing:.12em; text-transform:uppercase; color:var(--muted); white-space:nowrap}
.in-st.win{color:var(--green)} .in-st.lose{color:var(--red)}
.in-gank{color:var(--cyan); border:1px solid var(--cyan); padding:0 5px; animation:pulseg 1.8s ease-in-out infinite}
@keyframes pulseg{50%{box-shadow:0 0 10px rgba(10,200,185,.45)}}
.in-plan{list-style:none; margin:0; padding:0; display:flex; flex-direction:column; gap:8px}
.in-plan li{display:flex; gap:10px; animation:muin .45s ease both; animation-delay:var(--d)}
.in-n{width:22px; height:22px; flex:none; display:grid; place-items:center; border:1px solid var(--gold2); color:var(--gold); font-size:12px; border-radius:50%}
.in-plan li.win .in-n{border-color:var(--green); color:var(--green)} .in-plan li.lose .in-n{border-color:var(--red); color:var(--red)}
.in-plan li:first-child .in-n{box-shadow:0 0 10px rgba(var(--hc, 200,170,110),.5)}
.in-plan b{font-size:12.5px; color:var(--cream)} .in-plan p{margin:2px 0 0; font-size:12px; line-height:1.4; color:var(--muted)}
.in-plan small{display:block; font-size:11px; color:var(--cyan); margin-top:2px}
.in-duel, .in-syn, .in-jg{display:flex; align-items:center; gap:10px; margin-top:10px; padding-top:10px; border-top:1px solid rgba(200,170,110,.15)}
.in-jg{margin-top:0; padding-top:0; border-top:0; margin-bottom:8px}
.in-duel img, .in-syn img, .in-jg img{width:34px; height:34px; border:1px solid var(--gold2); object-fit:cover; flex:none}
.in-duel p, .in-syn p{margin:0; font-size:12px; line-height:1.4; color:var(--cream)}
.in-duel.win img{border-color:var(--green)} .in-duel.lose img{border-color:var(--red)}
.in-jg small{display:block; font-size:10px; letter-spacing:.1em; text-transform:uppercase; color:var(--muted)}
.in-jg b{font-family:var(--serif); font-size:17px; color:var(--cream); font-weight:400}
.in-tips li{white-space:normal}

/* ---- hovercards ---- */
.hc{position:fixed; z-index:200; width:340px; max-height:560px; overflow:auto; padding:12px 14px; pointer-events:auto; transform-origin:0 0;
  background:linear-gradient(180deg, rgba(12,22,40,.98), rgba(3,10,20,.98)); border:1px solid var(--gold); box-shadow:0 18px 50px rgba(0,0,0,.6), 0 0 24px rgba(200,170,110,.12);
  opacity:0; transform:translateY(6px) scale(calc(var(--k, 1) * .98)); transition:opacity .16s ease, transform .16s ease; visibility:hidden; font-size:12.5px; scrollbar-width:thin}
.hc.on{opacity:1; transform:scale(var(--k, 1)); visibility:visible}
.hc-load{display:flex; align-items:center; gap:10px} .hc-load img{width:34px; height:34px}
.hc-top{display:flex; gap:10px; align-items:center; padding-bottom:8px; border-bottom:1px solid rgba(200,170,110,.2)}
.hc-top > img{width:48px; height:48px; border:1px solid var(--gold); object-fit:cover}
.hc-top.enemy > img{border-color:var(--red)} .hc-top.ally > img{border-color:#5cb8ff}
.hc-top b{font-family:var(--serif); font-size:19px; font-weight:400; color:var(--cream); display:block; line-height:1.1}
.hc-top small{display:block; font-size:11px; color:var(--muted); text-transform:capitalize}
.hc-tags{display:flex; gap:5px; margin-top:4px; flex-wrap:wrap}
.hc-tags span{font-size:9.5px; letter-spacing:.1em; text-transform:uppercase; border:1px solid var(--gold2); color:var(--gold); padding:1px 5px}
.hc-chips{display:flex; flex-wrap:wrap; gap:5px; margin:8px 0}
.hc-chip{font-size:10.5px; padding:2px 7px; border:1px solid rgba(200,170,110,.3); color:var(--muted)}
.hc-chip.cc{border-color:rgba(232,64,87,.55); color:#ff8fa0} .hc-chip.mob{border-color:rgba(10,200,185,.6); color:var(--cyan)} .hc-chip.heal{border-color:rgba(61,220,151,.5); color:var(--green)}
.hc-spells{display:flex; flex-direction:column; gap:3px}
.hc-sp{display:grid; grid-template-columns:20px minmax(0,1fr) auto; gap:8px; align-items:center; padding:3px 0}
.hc-key{width:20px; height:20px; display:grid; place-items:center; border:1px solid var(--gold2); color:var(--gold); font-size:10.5px}
.hc-sp.cc .hc-key{border-color:var(--red); color:#ff8fa0} .hc-sp.mob .hc-key{border-color:var(--cyan); color:var(--cyan)}
.hc-sn b{display:block; font-weight:600; color:var(--cream); font-size:12px} .hc-sn small{display:block; font-size:10.5px; color:var(--muted)}
.hc-cd{font-size:10.5px; color:var(--muted); white-space:nowrap}
.hc-h{font-size:10px; letter-spacing:.14em; text-transform:uppercase; color:var(--gold); margin:10px 0 5px}
.hc-tips{margin:0; padding:0; list-style:none} .hc-tips li{position:relative; padding-inline-start:13px; margin-bottom:4px; line-height:1.4; color:var(--cream)}
.hc-tips li::before{content:""; position:absolute; inset-inline-start:1px; top:.55em; width:5px; height:5px; transform:rotate(45deg); background:var(--cyan)}
.hc-items{display:flex; gap:8px} .hc-it{display:flex; flex-direction:column; align-items:center; gap:2px; width:72px; text-align:center}
.hc-it img{width:32px; height:32px; border:1px solid var(--gold2)} .hc-it small{font-size:10px; color:var(--muted); line-height:1.2}
.hc-foot{display:flex; justify-content:space-between; gap:8px; flex-wrap:wrap; margin-top:10px; padding-top:8px; border-top:1px solid rgba(200,170,110,.2); font-size:11.5px; color:var(--muted)}
.hc-foot b{color:var(--cream)}
#view-live img[src^="/icon/"], #mu img[src^="/icon/"]{cursor:help}
/* ---- champ select: tweede rij, ban-advies ---- */
.in-grid2{display:grid; grid-template-columns:minmax(0,1.35fr) minmax(0,1fr); gap:12px; margin-top:12px}
.in-grid2.one{grid-template-columns:1fr}
.cp-wrap{display:grid; grid-template-columns:minmax(0,1fr) 190px; gap:14px; align-items:center}
.cp-team{margin-bottom:10px} .cp-l{font-size:10.5px; letter-spacing:.12em; text-transform:uppercase; margin-bottom:4px}
.cp-team.mine .cp-l{color:#5cb8ff} .cp-team.theirs .cp-l{color:#ff6b7f}
.cp-dmg{display:flex; height:8px; background:rgba(255,255,255,.06); overflow:hidden}
.cp-dmg i{width:var(--w); animation:growx .9s cubic-bezier(.2,.8,.2,1) both; transform-origin:left}
.cp-dmg i.ad{background:linear-gradient(90deg, #c8792e, #f0a04b)} .cp-dmg i.ap{background:linear-gradient(90deg, #6f5cff, #9d8cff)}
.cp-nums{display:flex; gap:10px; flex-wrap:wrap; font-size:11px; color:var(--muted); margin-top:4px}
.cv-cols{display:flex; gap:10px; justify-content:center; align-items:flex-end; height:74px}
.cv-col{display:flex; flex-direction:column; align-items:center; gap:4px}
.cv-bars{display:flex; gap:3px; align-items:flex-end; height:56px}
.cv-bars i{width:12px; height:var(--h); animation:growy .9s cubic-bezier(.2,.8,.2,1) both; transform-origin:bottom}
.cv-bars i.mine{background:linear-gradient(0deg, rgba(92,184,255,.3), #5cb8ff)} .cv-bars i.theirs{background:linear-gradient(0deg, rgba(255,107,127,.3), #ff6b7f)}
@keyframes growy{from{transform:scaleY(0)} to{transform:scaleY(1)}}
.cv-col small{font-size:10px; color:var(--muted)}
.cv-txt{font-size:11.5px; color:var(--cream); text-align:center; margin-top:6px; line-height:1.35}
.cp-adv{margin-top:6px; padding-top:8px; border-top:1px solid rgba(200,170,110,.15)}
.ph-list{list-style:none; margin:0; padding:0; display:flex; flex-direction:column; gap:8px; position:relative}
.ph-list li{display:grid; grid-template-columns:70px minmax(0,1fr); gap:10px; animation:muin .45s ease both; animation-delay:var(--d)}
.ph-t{font-size:10px; letter-spacing:.1em; text-transform:uppercase; color:var(--cyan); border-inline-start:2px solid var(--cyan); padding-inline-start:6px; height:fit-content}
.ph-list p{margin:0; font-size:12px; line-height:1.45; color:var(--cream)}
.in-h.sub{margin-top:12px; font-size:14px}
.in-note{display:block; font-size:11px; color:var(--cream); opacity:.8; margin-top:2px; padding-inline-start:10px; position:relative}
.in-note::before{content:"›"; position:absolute; inset-inline-start:0; color:var(--gold)}
.ba-list{display:flex; flex-direction:column; gap:6px}
.ba-item{display:flex; gap:9px; align-items:center; animation:muin .45s ease both; animation-delay:var(--d)}
.ba-item img{width:30px; height:30px; border:1px solid var(--red); object-fit:cover}
.ba-item b{display:block; font-size:13px; color:var(--cream)} .ba-item small{display:block; font-size:11px; color:var(--muted)}
/* ---- in game ---- */
.iv-load .ld-card{flex:1 1 auto; display:flex; flex-direction:column; gap:10px}
.ld-bar{height:3px; background:rgba(200,170,110,.12); overflow:hidden; position:relative}
.ld-bar i{position:absolute; top:0; bottom:0; width:30%; background:linear-gradient(90deg, transparent, var(--gold), transparent); animation:ldmove 1.8s ease-in-out infinite}
@keyframes ldmove{from{left:-30%} to{left:100%}}
.ld-rows{display:flex; flex-direction:column; gap:6px}
.ld-row{display:grid; grid-template-columns:62px 1fr; gap:10px; align-items:baseline; font-size:12px; animation:muin .4s ease both; animation-delay:var(--d)}
.ld-k{font-size:10px; letter-spacing:.14em; text-transform:uppercase; color:var(--gold)}
.ld-t{color:var(--cream); line-height:1.4} .ld-row.success .ld-t{color:#7fe0b5} .ld-row.error .ld-t{color:#ff8a98}
.ld-plan{border-top:1px solid rgba(200,170,110,.15); padding-top:10px; overflow:hidden}
.slot.loading .sl-ch{border-style:dashed; opacity:.6}
/* ===== eindscherm na de game ===== */
.pg-v{gap:8px}
.pg-hero{flex:none; position:relative; overflow:hidden; display:flex; align-items:center; gap:14px; padding:12px 16px !important;
  background:linear-gradient(100deg, rgba(10,40,30,.85), rgba(1,10,19,.9) 60%)}
.pg-hero.loss{background:linear-gradient(100deg, rgba(50,10,18,.85), rgba(1,10,19,.9) 60%)}
.pg-hero::after{content:""; position:absolute; inset:0; pointer-events:none; background:linear-gradient(115deg, transparent 30%, rgba(255,255,255,.07) 45%, transparent 60%);
  transform:translateX(-100%); animation:pgshine 2.4s ease .4s 1 both}
@keyframes pgshine{to{transform:translateX(100%)}}
.pg-hero-art img{width:54px; height:54px; border:1px solid var(--gold); display:block}
.pg-hero-main{flex:1; min-width:0}
.pg-res{font-family:var(--serif); font-size:34px; line-height:1; letter-spacing:.02em; color:#4fe3a6; text-shadow:0 0 22px rgba(79,227,166,.45); animation:pgpop .6s cubic-bezier(.2,1.4,.4,1) both}
.pg-hero.loss .pg-res{color:#ff6b7f; text-shadow:0 0 22px rgba(255,107,127,.4)}
@keyframes pgpop{from{opacity:0; transform:scale(.85)} to{opacity:1; transform:none}}
.pg-meta{margin-top:4px; font-size:12px; color:var(--muted)}
.pg-sub{margin-top:3px; font-size:11px; letter-spacing:.14em; text-transform:uppercase; color:var(--gold)}
.pg-kda{font-family:var(--serif); font-size:26px; color:var(--cream); text-align:center; line-height:1}
.pg-kda i{font-style:normal; color:var(--dim); margin:0 3px} .pg-kda small{display:block; margin-top:4px; font-family:inherit; font-size:10.5px; letter-spacing:.1em; color:var(--muted)}
.pg-lp{font-family:var(--serif); font-size:24px} .pg-lp.up{color:#4fe3a6} .pg-lp.down{color:#ff6b7f} .pg-lp.wait{color:var(--muted); font-size:16px}
.pg-ring{position:relative; width:72px; height:72px; flex:none}
.pg-ring svg{width:72px; height:72px; transform:rotate(-90deg)}
.pg-ring circle{fill:none; stroke-width:6} .pg-ring .bg{stroke:rgba(200,170,110,.15)}
.pg-ring .fg{stroke:var(--cyan); stroke-linecap:round; animation:pgring 1.2s ease both}
.pg-ring.mvp .fg{stroke:var(--gold); filter:drop-shadow(0 0 6px rgba(240,199,94,.7))}
@keyframes pgring{from{stroke-dasharray:0 200}}
.pg-ring > div{position:absolute; inset:0; display:grid; place-content:center; text-align:center}
.pg-ring b{font-family:var(--serif); font-size:19px; color:var(--cream); line-height:1} .pg-ring.mvp b{color:#f0c75e}
.pg-ring small{font-size:9px; letter-spacing:.1em; text-transform:uppercase; color:var(--muted)}
.pg-tabs .it-bar{align-items:center} .pg-close{margin-left:auto; padding:4px 0}
.pg-repbody .gr-rows{margin-top:4px}
/* duel */
.dl-head{display:grid; grid-template-columns:1fr auto 1fr; align-items:center; gap:10px; margin-bottom:8px}
.dl-side{display:flex; align-items:center; gap:8px; font-size:14px; color:var(--cream)} .dl-side.opp{justify-content:flex-end}
.dl-side img{width:30px; height:30px} .dl-side.me img{border:1px solid #5cb8ff} .dl-side.opp img{border:1px solid #ff6b7f}
.dl-score{text-align:center; font-family:var(--serif); font-size:22px; color:var(--cream)} .dl-score span{color:var(--dim); margin:0 6px}
.dl-score small{display:block; font-family:inherit; font-size:9.5px; letter-spacing:.12em; text-transform:uppercase; color:var(--muted)}
.dl-rows{display:flex; flex-direction:column; gap:5px}
.dl-row{display:grid; grid-template-columns:52px 1fr 150px 1fr 52px; align-items:center; gap:8px; animation:muin .4s ease both; animation-delay:var(--d)}
.dl-l{text-align:center; font-size:11px; color:var(--muted); white-space:nowrap; overflow:hidden; text-overflow:ellipsis}
.dl-v{font-variant-numeric:tabular-nums; font-size:12.5px; color:var(--muted)} .dl-v.me{text-align:right} .dl-v.opp{text-align:left}
.dl-row.me .dl-v.me{color:#7cc6ff; font-weight:600} .dl-row.opp .dl-v.opp{color:#ff8a98; font-weight:600}
.dl-bar{height:8px; background:rgba(255,255,255,.05); position:relative; overflow:hidden}
.dl-bar i{position:absolute; top:0; bottom:0; width:var(--w); animation:dlgrow .9s cubic-bezier(.2,.8,.2,1) both; animation-delay:var(--d)}
.dl-bar.me i{right:0; background:linear-gradient(270deg, #5cb8ff, rgba(92,184,255,.35))}
.dl-bar.opp i{left:0; background:linear-gradient(90deg, #ff6b7f, rgba(255,107,127,.35))}
.dl-row.me .dl-bar.me i{box-shadow:0 0 10px rgba(92,184,255,.6)} .dl-row.opp .dl-bar.opp i{box-shadow:0 0 10px rgba(255,107,127,.55)}
@keyframes dlgrow{from{width:0}}
/* hoogtepunten */
.hl-shares{display:grid; grid-template-columns:repeat(3, 1fr); gap:10px; margin-bottom:10px}
.hl-share{display:flex; align-items:center; gap:10px; font-size:11.5px; color:var(--muted); animation:muin .4s ease both; animation-delay:var(--d)}
.hl-pie{width:52px; height:52px; flex:none; border-radius:50%; display:grid; place-items:center;
  background:conic-gradient(var(--gold) calc(var(--p) * 1%), rgba(200,170,110,.14) 0); position:relative}
.hl-pie::before{content:""; position:absolute; inset:6px; border-radius:50%; background:#07121f}
.hl-pie b{position:relative; font-size:13px; color:var(--cream)}
.hl-grid{display:grid; grid-template-columns:repeat(3, 1fr); gap:8px}
.hl-tile{position:relative; padding:9px 10px 8px; border:1px solid rgba(200,170,110,.25); background:rgba(200,170,110,.05);
  animation:pgpop .5s ease both; animation-delay:var(--d)}
.hl-tile.game{border-color:rgba(240,199,94,.7); background:linear-gradient(160deg, rgba(240,199,94,.16), rgba(1,10,19,.4)); box-shadow:inset 0 0 18px rgba(240,199,94,.12)}
.hl-medal{position:absolute; top:6px; right:8px; font-size:13px; color:var(--gold)} .hl-tile.game .hl-medal{color:#f0c75e; text-shadow:0 0 8px rgba(240,199,94,.8)}
.hl-tile b{display:block; font-family:var(--serif); font-size:21px; color:var(--cream); line-height:1.1}
.hl-tile span{display:block; font-size:11.5px; color:var(--cream); margin-top:2px}
.hl-tile small{display:block; font-size:10px; color:var(--muted); margin-top:1px}
/* teams na de game */
.slot.post .sl-dmg{position:relative; margin-top:4px; height:5px; background:rgba(255,255,255,.07); max-width:150px}
.slot.post .sl-dmg i{position:absolute; left:0; top:0; bottom:0; width:var(--w); background:linear-gradient(90deg, #c8aa6e, #f0c75e); animation:dlgrow 1s ease both}
.team.red .slot.post .sl-dmg{margin-left:auto} .team.red .slot.post .sl-dmg i{left:auto; right:0; background:linear-gradient(270deg, #c8aa6e, #f0c75e)}
.slot.post .sl-dmg span{position:absolute; top:-1px; left:calc(100% + 6px); font-size:10px; line-height:7px; color:var(--muted); white-space:nowrap}
.team.red .slot.post .sl-dmg span{left:auto; right:calc(100% + 6px)}
.slot > .sl-mvp, .slot > .sl-rank{position:absolute; z-index:4; top:4px; font-size:9.5px; letter-spacing:.1em; padding:0 5px; line-height:14px}
.team.blue .slot > .sl-mvp, .team.blue .slot > .sl-rank{right:8px} .team.red .slot > .sl-mvp, .team.red .slot > .sl-rank{left:8px}
.sl-mvp{color:#1a1408; background:linear-gradient(90deg, #f0e6d2, #f0c75e); font-weight:700; box-shadow:0 0 10px rgba(240,199,94,.6)}
.sl-rank{color:var(--muted); background:rgba(1,10,19,.7); box-shadow:inset 0 0 0 1px rgba(200,170,110,.3)}
/* scores in de game: één nette kolom per waarde, in elk vakje op dezelfde plek */
.sl-stats{display:grid; grid-template-columns:52px 40px; gap:0 6px; align-items:center; padding:4px 6px;
  background:rgba(1,10,19,.55); box-shadow:inset 0 0 0 1px rgba(200,170,110,.14)}
.team.red .sl-stats{grid-template-columns:40px 52px; direction:ltr}
.team.red .sl-stats .kda{order:2} .team.red .sl-stats .cs{order:1}
.sl-stats .stat-col{min-width:0; text-align:center}
.sl-stats .stat-col .v{font-variant-numeric:tabular-nums; white-space:nowrap; line-height:1.15}
.sl-stats .stat-col .k{margin-top:1px; line-height:1}
.sl-rs{position:absolute; inset:0; display:grid; place-items:center; z-index:2; font:600 15px Consolas, monospace;
  color:#ffd0d6; background:rgba(40,4,10,.62); text-shadow:0 1px 3px #000}
/* Vakjes: de rand is een eigen laag bovenop de (bewegende) splash art. Zo schuift de art nooit langs een
   echte border en flikkert de rand niet, ook niet als het venster geschaald wordt. */
.slot{border:0 !important; padding:7px 15px; isolation:isolate; contain:paint; box-shadow:none !important;
  --bd:#46391f; --acc:transparent; --glow:0 0 0 transparent; --gap:#050d17}
.team.blue .slot{padding-left:18px; --acc:#2b7fd6}
.team.red .slot{padding-right:18px; --acc:#c23b4e}
.slot::after{content:""; position:absolute; inset:0; z-index:3; pointer-events:none; transition:box-shadow .3s;
  box-shadow:inset 0 0 0 1px var(--bd), var(--accsh), inset 0 0 0 2px var(--gap), var(--glow)}
.team.blue .slot::after{--accsh:inset 3px 0 0 var(--acc)}
.team.red .slot::after{--accsh:inset -3px 0 0 var(--acc)}
.slot.me{--bd:var(--gold); --glow:inset 0 0 18px rgba(200,170,110,.16)}
.team.blue .slot.me{--acc:var(--gold)}
.slot.opp-on{--bd:#a8895a; --glow:inset 0 0 22px rgba(200,170,110,.2)}
.slot.acting{animation:none}
.slot.acting::after{animation:slotpulse 1.1s ease-in-out infinite}
@keyframes slotpulse{0%,100%{box-shadow:inset 0 0 0 1px #0a6f68, var(--accsh), inset 0 0 0 2px var(--gap), inset 0 0 0 rgba(10,200,185,0)}
  50%{box-shadow:inset 0 0 0 1px #0ac8b9, var(--accsh), inset 0 0 0 2px var(--gap), inset 0 0 20px rgba(10,200,185,.28)}}
.slot.enter.acting::after, .slot.enter::after{transition:none}
.iv-game .in-kda{font-size:10.5px; color:var(--muted); margin:0 6px; white-space:nowrap}
.iv-game .in-kda b{color:var(--cream); font-weight:600}
/* lanes in de game: naam, KDA en CS in vaste kolommen */
.iv-game .in-row{grid-template-columns:30px minmax(0,1fr) minmax(130px,.8fr) minmax(0,1fr)}
.iv-game .in-al, .iv-game .in-en{display:grid; align-items:center; gap:6px; min-width:0}
.iv-game .in-al{grid-template-columns:24px minmax(0,1fr) 88px}
.iv-game .in-en{grid-template-columns:88px minmax(0,1fr) 24px}
.iv-game .in-al > .notr, .iv-game .in-en > .notr{min-width:0; overflow:hidden; text-overflow:ellipsis; white-space:nowrap}
.iv-game .in-en > .notr{text-align:right}
.iv-game .in-kda{margin:0; font-variant-numeric:tabular-nums}
.iv-game .in-al .in-kda{text-align:right} .iv-game .in-en .in-kda{text-align:left}
.iv-game .in-lv{margin-inline-start:6px; font-size:9.5px; color:var(--muted)}
.in-objs{display:flex; gap:12px; margin-left:auto; font-family:var(--sans, inherit)}
.in-objs span{display:flex; flex-direction:column; align-items:center; line-height:1.15}
.in-objs small{font-size:9.5px; letter-spacing:.12em; text-transform:uppercase; color:var(--muted)}
.in-objs b{font-size:14px; font-weight:600; color:var(--cream)} .in-objs i{font-style:normal} .in-objs .m{color:#5cb8ff} .in-objs .t{color:#ff6b7f}
.gpn{display:flex; flex-direction:column; gap:10px}
.gpn-sec{animation:muin .4s ease both; animation-delay:var(--d)}
.gpn-h{font-size:10.5px; letter-spacing:.14em; text-transform:uppercase; color:var(--gold); margin-bottom:4px}
.gpn-sec.lane .gpn-h{color:var(--cyan)} .gpn-sec.jungle .gpn-h{color:#3ddc97}
.gpn ul{list-style:none; margin:0; padding:0; display:flex; flex-direction:column; gap:4px}
.gpn li{position:relative; padding-inline-start:12px; font-size:12px; line-height:1.45; color:var(--cream)}
.gpn li::before{content:""; position:absolute; left:0; top:.6em; width:5px; height:5px; background:var(--gold2); transform:rotate(45deg)}
.gp-mestrip{display:flex; gap:16px; flex-wrap:wrap; align-items:baseline; font-size:12px; color:var(--muted); padding-bottom:8px; margin-bottom:8px; border-bottom:1px solid rgba(200,170,110,.15)}
.gp-mestrip b{color:var(--cream); font-weight:600} .gp-mestrip b.gold{color:#f0c75e} .gp-mestrip small{font-size:10.5px}
.gp-o-sums{margin-top:6px; font-size:11.5px; color:var(--muted)}
.it-pane .gp-build .in-h, .it-pane .gp-opp .in-h{display:none}
.gp-grid{display:grid; grid-template-columns:repeat(2, minmax(0, 1fr)); gap:10px}
.gp-wide{grid-column:1 / -1}
#intel .gp-grid{gap:8px}
#intel .gp-grid .in-card{padding:8px 12px}
#intel .gp-grid .in-h{margin-bottom:7px; font-size:15px}
#intel .gp-you .gp-m{margin-bottom:6px}
#intel .gp-tl{gap:5px}
#intel .gp-tl li:hover{-webkit-line-clamp:unset}
.gp-o-top{display:flex; align-items:center; gap:10px}
.gp-o-top > img{width:42px; height:42px; border:1px solid var(--red); object-fit:cover}
.gp-o-who{flex:1; min-width:0} .gp-o-who b{display:block; font-family:var(--serif); font-size:17px; font-weight:400; color:var(--cream)}
.gp-o-who small{font-size:11px; color:var(--muted)}
.gp-o-diff{display:flex; flex-direction:column; align-items:flex-end; font-size:11.5px; gap:2px; color:var(--muted)}
.gp-o-riot{display:flex; align-items:center; gap:8px; margin-top:7px; font-size:12px; color:var(--cream)}
.gp-o-riot > span{min-width:0; overflow:hidden; text-overflow:ellipsis; white-space:nowrap}
.gp-o-riot .btn{margin-left:auto}
.gp-o-riot .btn{padding:2px 8px; font-size:10.5px}
.gp-o-prof{display:flex; align-items:baseline; gap:8px; margin-top:6px; font-size:12px; color:var(--muted); white-space:nowrap; overflow:hidden}

.gp-o-prof b{color:var(--gold); font-weight:600}
.gp-src{margin-left:auto; font-size:9.5px; letter-spacing:.1em; text-transform:uppercase; color:var(--dim)}
.gp-hot{color:#ff9f5a; font-size:10.5px; letter-spacing:.06em; margin-inline-start:8px; text-transform:uppercase} .gp-hot::before{content:"▲ "}
.gp-o-who b{display:inline}
.gp-o-who small{display:block}
.gp-o-champ, .gp-o-note{margin-top:4px; font-size:11.5px; color:var(--muted)}
.gp-o-items{display:flex; gap:3px} .gp-o-items img{width:22px; height:22px; border:1px solid rgba(200,170,110,.35); display:block}
.gb-path{display:flex; align-items:flex-start; gap:6px; flex-wrap:wrap}
.gb-arr{color:var(--dim); font-size:18px; line-height:38px}
.gb-it{position:relative; width:74px; text-align:center}
.gb-it img{width:38px; height:38px; display:block; margin:0 auto; border:1px solid rgba(200,170,110,.4); opacity:.75}
.gb-it small{display:block; margin-top:3px; font-size:10px; line-height:1.2; color:var(--muted); overflow:hidden; white-space:nowrap; text-overflow:ellipsis}
.gb-it.own img{opacity:1; border-color:var(--green)} .gb-it.own small{color:var(--cream)}
.gb-it.next img{opacity:1; border-color:var(--gold); box-shadow:0 0 12px rgba(200,170,110,.45)} .gb-it.next small{color:var(--gold)}
.gb-it .gp-bar{height:4px; margin:4px 4px 0} .gb-it em{display:block; font-style:normal; font-size:9.5px; color:#f0c75e}
.gb-ok{position:absolute; top:-4px; right:10px; width:16px; height:16px; border-radius:50%; background:var(--green); color:#04140c; font-style:normal; font-size:10px; line-height:16px}
.gb-h{margin:8px 0 6px; font-size:10px; letter-spacing:.14em; text-transform:uppercase; color:var(--gold)}
.gb-sit{display:grid; grid-template-columns:repeat(3, minmax(0, 1fr)); gap:6px 10px}
.gb-s > div{min-width:0} .gb-s small{overflow:hidden; white-space:nowrap; text-overflow:ellipsis}
.gb-s{display:flex; gap:8px; align-items:center} .gb-s img{width:30px; height:30px; border:1px solid rgba(200,170,110,.35)}
.gb-s b{display:block; font-size:12px; font-weight:600; color:var(--cream)} .gb-s small{display:block; font-size:10.5px; color:var(--muted); line-height:1.3}
.gb-s.own{opacity:.55}
.gb-tag{display:inline-block; margin-inline-end:5px; padding:0 4px; font-size:9px; letter-spacing:.08em; text-transform:uppercase; color:var(--cyan); border:1px solid rgba(10,200,185,.45)}
.gb-bw{margin-top:4px}
.gp-m{margin-bottom:10px} .gp-ml{display:flex; justify-content:space-between; align-items:baseline; font-size:12px; color:var(--muted)}
.gp-ml b{font-family:var(--serif); font-size:26px; color:var(--cream); font-weight:400}
.gp-bar{position:relative; height:7px; background:rgba(255,255,255,.06); margin:4px 0}
.gp-bar.big{height:9px; margin:8px 0 4px}
.gp-bar i{position:absolute; left:0; top:0; bottom:0; width:var(--w); background:linear-gradient(90deg, rgba(10,200,185,.35), var(--cyan)); transition:width .8s ease}
.gp-bar em{position:absolute; top:-3px; bottom:-3px; width:2px; background:var(--gold)} .gp-bar em.goal{background:var(--green)}
.gp-leg{display:flex; gap:10px; font-size:10.5px; color:var(--muted)} .gp-leg .avg::before, .gp-leg .goal::before{content:""; display:inline-block; width:8px; height:2px; margin-inline-end:4px; vertical-align:middle; background:var(--gold)}
.gp-leg .goal::before{background:var(--green)}
.gp-gold{display:flex; justify-content:space-between; align-items:baseline; font-size:12px; color:var(--muted)} .gp-gold b{font-size:18px; color:#f0c75e}
.gp-it{display:flex; gap:10px; align-items:center} .gp-it img{width:44px; height:44px; border:1px solid var(--gold)}
.gp-it b{display:block; color:var(--cream); font-size:14px} .gp-it small{color:#f0c75e; font-size:11.5px}
.gp-core{display:flex; gap:6px; margin-top:8px} .gp-core span{opacity:.4; font-size:10px} .gp-core span.own{opacity:1}
.gp-core img{width:26px; height:26px; border:1px solid var(--gold2)} .gp-core span.own img{border-color:var(--green)}
.gp-tl{list-style:none; margin:0; padding:0; display:flex; flex-direction:column; gap:7px}
.gp-tl li{font-size:12px; line-height:1.45; color:var(--cream)}
.gp-tl li span{display:inline-block; font-size:9.5px; letter-spacing:.12em; text-transform:uppercase; color:var(--cyan); border:1px solid rgba(10,200,185,.5); padding:0 5px; margin-inline-end:6px}
/* ---- na de game ---- */
.pg-grid{display:grid; grid-template-columns:minmax(0,1.25fr) minmax(0,1fr); gap:12px}
.pg-rep .gr-head{flex-wrap:wrap; row-gap:8px} .pg-rep .gr-kda, .pg-rep .gr-lp, .pg-rep .gr-rank{white-space:nowrap}
.pg-act{display:flex; justify-content:flex-end; margin-top:8px}
.gg-h{display:flex; align-items:baseline; gap:10px; font-family:var(--serif); font-size:16px; color:var(--gold); margin-bottom:6px}
.gg-h span{font-family:inherit; font-size:15px} .gg-h small{font-family:var(--sans, inherit); font-size:11px; color:var(--muted)}
.gg-svg{width:100%; height:170px; display:block; overflow:visible}
.gg-svg .g0{stroke:rgba(255,255,255,.25); stroke-dasharray:3 4}
.gg-svg .gl{fill:none; stroke:var(--gold); stroke-width:2; vector-effect:non-scaling-stroke; stroke-dasharray:2000; animation:draw 2s ease both}
@keyframes draw{from{stroke-dashoffset:2000} to{stroke-dashoffset:0}}
.gg-svg .gx{font-size:9px; fill:var(--muted)}
.gg-svg .ge text{font-size:12px} .gg-svg .ge.theirs text{opacity:.65}
.gg-wait{padding:20px 0}
.gr-gold{margin-top:14px; padding-top:12px; border-top:1px solid rgba(200,170,110,.15)}
.bd-row{display:flex; flex-wrap:wrap; gap:6px; margin-top:10px}
.bd{display:inline-flex; align-items:center; gap:6px; padding:3px 10px 3px 4px; border:1px solid var(--gold); color:var(--cream); font-size:12px;
  background:linear-gradient(90deg, rgba(200,170,110,.18), transparent); animation:bdin .6s cubic-bezier(.2,1.4,.4,1) both; animation-delay:var(--d)}
.bd i{width:22px; height:22px; display:grid; place-items:center; font-style:normal; background:rgba(200,170,110,.2); border-radius:50%}
@keyframes bdin{from{opacity:0; transform:scale(.6)} to{opacity:1; transform:none}}
.bd.penta, .bd.comeback{border-color:#f0c75e; box-shadow:0 0 14px rgba(240,199,94,.35)}

.sw-grid{display:grid; grid-template-columns:minmax(62px, auto) repeat(5, minmax(0, 1fr)); gap:4px; margin:10px 0 8px; align-items:center}
.sw-h{font-size:10px; letter-spacing:.12em; text-transform:uppercase; color:var(--gold); text-align:center; padding-bottom:2px}
.sw-r{font-size:11px; letter-spacing:.1em; text-transform:uppercase; color:var(--muted); cursor:pointer; padding-right:6px}
.sw-r:hover{color:var(--cream)}
.sw-c{height:28px; display:grid; place-items:center; font:inherit; font-size:13px; color:transparent; cursor:pointer;
  background:rgba(1,10,19,.5); border:1px solid rgba(120,90,40,.55); transition:background .15s, border-color .15s, color .15s}
.sw-c:hover{border-color:var(--gold)}
.sw-c.on{color:var(--cyan); background:rgba(10,200,185,.12); border-color:rgba(10,200,185,.6)}
.sw-c.self{cursor:default; color:var(--dim); background:none; border-color:transparent}
.sw-else{display:flex; align-items:center; gap:10px; font-size:12px; color:var(--muted)}
.pb-head{display:flex; align-items:center; justify-content:space-between; gap:10px; margin-bottom:4px}
.pb-seg button{padding:4px 10px; font-size:10.5px}
.pb-box{margin:8px 0 10px; padding:8px 10px; border:1px solid rgba(232,64,87,.35); background:rgba(232,64,87,.05)}
.pb-list{display:flex; flex-wrap:wrap; gap:6px; margin-top:7px}
.pb-chip{display:inline-flex; align-items:center; gap:6px; padding:3px 8px 3px 3px; border:1px solid rgba(232,64,87,.45); background:#0a1428; font-size:13px}
.pb-chip img{width:26px; height:26px; object-fit:cover}
.pb-chip .nr{color:var(--dim); font-size:11px; min-width:10px; padding-left:3px}
.pb-chip small{font-size:10.5px; color:var(--muted)} .pb-chip small.st-l{color:var(--red); font-weight:600}
.st-grid.st-grid2{grid-template-columns:repeat(2, minmax(0,1fr))}
.ch-spells{display:inline-flex; align-items:center; gap:6px; margin-right:6px}
.ch-spells .key{display:inline-grid; place-items:center; width:24px; height:24px; font-size:11px; font-weight:600; color:var(--gold); border:1px solid var(--gold2); background:rgba(1,10,19,.6)}
.ch-spells select + .key{margin-left:8px}
/* ======== Overzicht (hoofdscherm) ======== */
#view-overview{position:relative}
#view-overview #report{display:none !important}
#view-overview .hero{min-height:214px; margin-top:12px; padding:20px 30px 20px 32px; grid-template-columns:minmax(0,1fr) auto; gap:30px}
#view-overview .phase{font-size:40px; margin:6px 0 4px; line-height:1.05}
#view-overview .phase-sub{font-size:14px}
.ov-act{margin-top:16px; position:relative; min-height:50px}
.ov-act:empty{display:none}
.ov-q{display:flex; align-items:center; gap:10px; flex-wrap:wrap}
.rl-ic{width:18px; height:18px; flex:none; fill:currentColor}
.ov-rb{position:relative; display:flex; align-items:center; gap:8px; width:118px; height:50px; padding:0 12px; cursor:pointer; font:inherit; font-size:13.5px;
  color:var(--cream); background:rgba(1,10,19,.62); border:1px solid rgba(200,170,110,.45); backdrop-filter:blur(6px); transition:border-color .2s, background .2s, transform .15s}
.ov-rb .rl-ic{width:22px; height:22px; color:var(--gold)}
.ov-rb small{position:absolute; top:4px; right:6px; font-size:9px; color:var(--dim); letter-spacing:.1em}
.ov-rb:hover{border-color:var(--gold); background:rgba(200,170,110,.1); transform:translateY(-1px)}
.ov-go{display:flex; align-items:center; gap:12px; height:50px; padding:0 20px 0 8px; cursor:pointer; font:inherit; color:#1a1408; text-align:left;
  background:linear-gradient(180deg, #f0d896, #c8aa6e 55%, #a5843f); border:1px solid #f5e2ae; box-shadow:0 0 0 1px rgba(0,0,0,.4), 0 6px 22px rgba(200,170,110,.28);
  transition:transform .15s, box-shadow .2s, filter .2s; position:relative; overflow:hidden}
.ov-go::after{content:""; position:absolute; inset:0; background:linear-gradient(100deg, transparent 30%, rgba(255,255,255,.45) 50%, transparent 70%); transform:translateX(-120%); animation:ovshine 4.5s ease-in-out infinite}
@keyframes ovshine{0%, 70%{transform:translateX(-120%)} 100%{transform:translateX(120%)}}
.ov-go:hover{transform:translateY(-1px); box-shadow:0 0 0 1px rgba(0,0,0,.4), 0 8px 30px rgba(240,216,150,.45); filter:brightness(1.06)}
.ov-go .pl{display:grid; place-items:center; width:34px; height:34px; border-radius:50%; background:rgba(10,20,40,.88); color:var(--gold); font-size:13px; flex:none}
.ov-go b{display:block; font-size:14.5px; letter-spacing:.02em}
.ov-go small{display:block; font-size:10.5px; opacity:.75; margin-top:1px}
.ov-go.busy{filter:saturate(.4) brightness(.85); pointer-events:none}
.ov-go.busy .pl{animation:spin 1s linear infinite}
@keyframes spin{to{transform:rotate(360deg)}}
.ov-ghost{height:40px; padding:0 18px; cursor:pointer; font:inherit; font-size:12.5px; letter-spacing:.08em; text-transform:uppercase; color:var(--gold);
  background:rgba(1,10,19,.55); border:1px solid rgba(200,170,110,.55); backdrop-filter:blur(6px); transition:background .2s, border-color .2s}
.ov-ghost:hover{background:rgba(200,170,110,.12); border-color:var(--gold)}
.ov-rc{display:inline-flex; align-items:center; gap:7px; height:36px; padding:0 12px; font-size:13px; color:var(--cream); background:rgba(1,10,19,.55); border:1px solid rgba(200,170,110,.3)}
.ov-rc .rl-ic{color:var(--gold)}
.ov-ok{display:inline-flex; align-items:center; gap:8px; font-size:14px; color:var(--green)}
.ov-msg{margin-top:8px; font-size:12px; color:#f0b232}
#ov-menu{position:absolute; z-index:30}
.ov-rmenu{position:relative; display:grid; grid-template-columns:repeat(3, 108px); gap:4px; padding:6px;
  background:rgba(1,10,19,.96); border:1px solid var(--gold2); box-shadow:0 14px 34px rgba(0,0,0,.6); animation:muin .18s ease both}
.ov-rmenu button{display:flex; align-items:center; gap:8px; height:38px; padding:0 10px; cursor:pointer; font:inherit; font-size:12.5px; color:var(--cream); background:none; border:1px solid transparent}
.ov-rmenu button .rl-ic{color:var(--gold)}
.ov-rmenu button:hover{background:rgba(200,170,110,.1)} .ov-rmenu button.on{border-color:var(--gold); background:rgba(200,170,110,.12)}
.ov-r{display:flex; align-items:center; justify-content:flex-end; min-width:0}
.ov-r:empty{display:none}
.ov-ring{position:relative; width:132px; height:132px; animation:muin .4s ease both}
.ov-ring svg{width:100%; height:100%; transform:rotate(-90deg)}
.ov-ring circle{fill:none; stroke-width:6}
.ov-ring .bg{stroke:rgba(255,255,255,.08)}
.ov-ring .fg{stroke:var(--cyan); stroke-linecap:round; transition:stroke-dashoffset .8s linear; filter:drop-shadow(0 0 6px rgba(10,200,185,.6))}
.ov-ring.rdy .fg{stroke:var(--gold); filter:drop-shadow(0 0 8px rgba(200,170,110,.7))}
.ov-rv{position:absolute; inset:0; display:flex; flex-direction:column; align-items:center; justify-content:center; text-align:center}
.ov-rv b{font-family:var(--serif); font-size:30px; font-weight:400; color:var(--cream); line-height:1}
.ov-rv small{margin-top:5px; font-size:10px; letter-spacing:.14em; text-transform:uppercase; color:var(--muted)}
.ov-vs{display:flex; align-items:center; gap:14px; animation:muin .4s ease both}
.ov-vs img, .ov-vs .in-q{width:70px; height:70px; border:1px solid var(--gold); box-shadow:0 6px 18px rgba(0,0,0,.5)}
.ov-vs em{font-family:var(--serif); font-style:italic; font-size:18px; color:var(--muted)}
.ov-wc{display:flex; flex-direction:column; margin-left:8px; padding-left:16px; border-left:1px solid rgba(200,170,110,.3)}
.ov-wc b{font-family:var(--serif); font-size:30px; font-weight:400; color:var(--cream); line-height:1}
.ov-wc small{font-size:10px; letter-spacing:.14em; text-transform:uppercase; color:var(--muted); margin-top:4px}
.ov-res{display:flex; flex-direction:column; align-items:flex-end; animation:muin .4s ease both}
.ov-res b{font-family:var(--serif); font-size:44px; font-weight:400; line-height:1}
.ov-res.w b{color:var(--green); text-shadow:0 0 24px rgba(61,220,151,.35)} .ov-res.l b{color:var(--red); text-shadow:0 0 24px rgba(232,64,87,.3)}
.ov-res small{font-size:16px; color:var(--cream); margin-top:4px}
.ov-main{flex:1 1 auto; min-height:0; display:grid; grid-template-columns:minmax(0,1.62fr) minmax(0,1fr); gap:12px; margin-top:12px}
.ov-panel{position:relative; min-height:0; display:flex; flex-direction:column; padding:12px 14px 12px; border:1px solid rgba(120,90,40,.75);
  background:linear-gradient(180deg, rgba(10,20,40,.82), rgba(1,10,19,.92))}
.ov-h{display:flex; align-items:center; gap:10px; margin-bottom:10px; flex:none}
.ov-t{font-size:12px; letter-spacing:.2em; text-transform:uppercase; color:var(--gold)}
.ov-sub{font-size:11.5px; color:var(--muted); flex:1; min-width:0; white-space:nowrap; overflow:hidden; text-overflow:ellipsis}
.ov-roles{flex:none} .ov-roles button{padding:4px 8px; display:grid; place-items:center} .ov-roles .rl-ic{width:16px; height:16px}
.ov-tiles{flex:1 1 auto; min-height:0; display:grid; grid-template-columns:repeat(3, minmax(0,1fr)); grid-template-rows:repeat(2, minmax(0,1fr)); gap:8px}
.tile{position:relative; min-height:0; display:flex; flex-direction:column; gap:5px; padding:8px 11px 7px; border:1px solid rgba(200,170,110,.2);
  background:linear-gradient(160deg, rgba(20,34,54,.7), rgba(1,10,19,.6)); overflow:hidden; transition:border-color .25s, background .25s, transform .2s}
.tile::before{content:""; position:absolute; left:0; top:0; bottom:0; width:2px; background:var(--cyan); box-shadow:0 0 10px var(--cyan); transition:opacity .3s}
.tile:hover{border-color:rgba(200,170,110,.5); transform:translateY(-1px)}
.tile.nt-card.bad::before{background:var(--red); box-shadow:0 0 10px var(--red)} .tile.nt-card.bad .tl-ic{color:var(--red)}
.tile.off::before{opacity:0} .tile.off .tl-b, .tile.off .tl-last{opacity:.4; filter:grayscale(.7)} .tile.off .tl-ic{color:var(--dim)}
.tl-h{display:flex; align-items:center; gap:8px; flex:none}
.tl-ic{width:18px; height:18px; color:var(--cyan); flex:none; transition:color .3s}
.tl-ic svg{width:100%; height:100%; fill:none; stroke:currentColor; stroke-width:1.5; stroke-linecap:round; stroke-linejoin:round}
.tl-t{flex:1; font-size:12px; letter-spacing:.12em; text-transform:uppercase; color:var(--cream)}
.tl-b{flex:1 1 auto; min-height:0; display:flex; flex-direction:column; justify-content:center; gap:5px; transition:opacity .3s, filter .3s}
.tl-big{display:flex; align-items:baseline; gap:8px} .tl-big b{font-family:var(--serif); font-size:34px; font-weight:400; color:var(--gold); line-height:1}
.tl-big small{font-size:11.5px; color:var(--muted)}
.tl-champs{display:flex; gap:6px}
.tc{position:relative; width:34px; height:34px; border:1px solid var(--gold2); flex:none; transition:border-color .3s, box-shadow .3s}
.tc img{width:100%; height:100%; object-fit:cover; display:block}
.tc i{position:absolute; right:-4px; bottom:-4px; width:14px; height:14px; border-radius:50%; display:grid; place-items:center; font-style:normal; font-size:9px;
  background:#010a13; border:1px solid var(--gold2); color:var(--muted)}
.tc.p{border-color:rgba(232,64,87,.7)} .tc.p i{border-color:rgba(232,64,87,.7); color:var(--red)}
.tc.done{border-color:var(--cyan); box-shadow:0 0 10px rgba(10,200,185,.6)}
.tl-seg{display:flex; align-items:center; gap:2px; font-size:10.5px}
.tl-seg > span{color:var(--dim); margin-right:5px; letter-spacing:.08em; text-transform:uppercase; font-size:9.5px}
.tl-seg button{padding:2px 8px; font:inherit; font-size:10.5px; cursor:pointer; color:var(--muted); background:none; border:1px solid rgba(200,170,110,.25)}
.tl-seg button:hover{color:var(--cream)} .tl-seg button.on{color:#1a1408; background:var(--gold); border-color:var(--gold)}
.tl-note{font-size:11px; color:var(--muted); line-height:1.35}
.tl-spells{display:flex; gap:12px}
.sp-i{display:flex; align-items:center; gap:6px; font-size:11.5px; color:var(--cream)}
.sp-i img{width:28px; height:28px; border:1px solid var(--gold2)}
.sp-i b{font-size:9px; color:var(--dim); padding:1px 4px; border:1px solid rgba(200,170,110,.3)}
.tl-spells{align-items:center; gap:4px !important; margin-left:-3px}
.sp-btn{background:none; border:1px solid transparent; padding:2px 5px 2px 2px; cursor:pointer; font:inherit; white-space:nowrap; transition:border-color .15s, background .15s}
.sp-btn:hover{border-color:rgba(200,170,110,.45); background:rgba(200,170,110,.07)}
.sp-btn:hover b{color:var(--gold); border-color:var(--gold)}
.sp-ph{width:28px; height:28px; display:grid; place-items:center; border:1px solid var(--gold2); color:var(--gold); font-family:var(--serif)}
.sp-own{font-size:10.5px; color:var(--gold); opacity:.75; cursor:help; margin-left:2px}
.sp-pop{position:fixed; z-index:210; width:300px; padding:10px 12px; transform-origin:0 0; transform:scale(calc(var(--k, 1) * .97)); opacity:0;
  transition:opacity .14s ease, transform .14s ease; background:linear-gradient(180deg, rgba(12,22,40,.98), rgba(3,10,20,.98));
  border:1px solid var(--gold); box-shadow:0 18px 50px rgba(0,0,0,.6)}
.sp-pop.on{opacity:1; transform:scale(var(--k, 1))}
.sp-pop-h{font-family:var(--serif); color:var(--gold); font-size:13px; letter-spacing:.06em; margin-bottom:8px}
.sp-grid{display:grid; grid-template-columns:repeat(3, 1fr); gap:5px} .sp-grid.n8{grid-template-columns:repeat(4, 1fr)}
.sp-grid button{position:relative; display:flex; flex-direction:column; align-items:center; gap:3px; padding:6px 2px 5px; background:rgba(255,255,255,.02);
  border:1px solid rgba(200,170,110,.18); color:var(--cream); font:inherit; font-size:11px; cursor:pointer; transition:border-color .15s, background .15s}
.sp-grid button:hover{border-color:var(--gold); background:rgba(200,170,110,.08)}
.sp-grid button.on{border-color:var(--cyan); background:rgba(10,200,185,.1); box-shadow:inset 0 0 0 1px var(--cyan)}
.sp-grid img, .sp-grid .sp-ph{width:30px; height:30px; border:1px solid var(--gold2)}
.sp-grid i{position:absolute; top:2px; right:4px; font-style:normal; font-size:10px; color:var(--gold)}
.sp-pop-n{margin-top:8px; font-size:10.5px; color:var(--dim)}
.tile .vs{display:flex; align-items:center; gap:8px} .tile .vs img{width:32px; height:32px; border:1px solid var(--gold2)}
.tile .vs .name{font-size:12.5px} .tile .vs .type{font-size:10.5px; color:var(--muted)} .tile .vs .desc{font-size:11px; color:var(--muted); line-height:1.35}
.tl-last{flex:none; min-height:0; margin-top:0; font-size:10.5px; line-height:1.3; padding-top:4px; border-top:1px solid rgba(200,170,110,.14); white-space:nowrap; overflow:hidden; text-overflow:ellipsis; transition:opacity .3s}
.tl-last .runes{display:none} .tl-last > div{white-space:nowrap; overflow:hidden; text-overflow:ellipsis}
.tile.nt-card .nt-state{min-height:0; font-size:11.5px; gap:7px} .tile.nt-card .nt-ico{width:24px; height:24px; font-size:11px}
.tile .nt-chips{gap:4px} .tile .nt-chip{padding:2px 8px; font-size:10.5px} .tile .btn.sm{padding:4px 10px; font-size:10px}
.st-anim-ov .tile{animation:muin .45s ease both; animation-delay:var(--d)}
.ov-today .ov-h{margin-bottom:6px}
.td-top{display:grid; grid-template-columns:auto minmax(0,1fr); gap:16px; align-items:center; flex:none}
.td-wl b{font-family:var(--serif); font-size:46px; font-weight:400; line-height:1; letter-spacing:.02em} .td-wl b i{font-style:normal; color:var(--dim); margin:0 4px}
.td-wl small{display:block; font-size:11px; color:var(--muted); margin-top:3px; letter-spacing:.06em}
.td-lp{position:relative; height:64px; display:flex; flex-direction:column; justify-content:flex-end; align-items:flex-end}
.td-lp b{position:relative; z-index:1; font-family:var(--serif); font-size:28px; font-weight:400; color:var(--cream); line-height:1}
.td-lp b small{font-size:12px; color:var(--muted); font-family:var(--sans, inherit)}
.td-lp.up b{color:var(--green)} .td-lp.down b{color:var(--red)}
.td-lp svg{position:absolute; inset:0; width:100%; height:100%; overflow:visible}
.td-lp .ln{fill:none; stroke:var(--gold); stroke-width:1.6; vector-effect:non-scaling-stroke}
.td-lp.up .ln{stroke:var(--green)} .td-lp.down .ln{stroke:var(--red)}
.td-lp .ar{fill:url(#none); fill:rgba(200,170,110,.08)} .td-lp.up .ar{fill:rgba(61,220,151,.08)} .td-lp.down .ar{fill:rgba(232,64,87,.08)}
.td-res{display:flex; flex-wrap:wrap; gap:5px; margin:8px 0 0; flex:none}
.td-res span{position:relative; width:28px; height:28px; border:1px solid; animation:muin .35s ease both; animation-delay:var(--d)}
.td-res span img{width:100%; height:100%; object-fit:cover; display:block}
.td-res span.w{border-color:var(--green)} .td-res span.l{border-color:var(--red)} .td-res span.l img{filter:grayscale(.6) brightness(.75)}
.td-res span::after{content:""; position:absolute; left:3px; right:3px; bottom:-4px; height:2px} .td-res span.w::after{background:var(--green)} .td-res span.l::after{background:var(--red)}
.td-champs{display:flex; flex-direction:column; gap:3px; margin-top:10px; min-height:0; overflow:hidden}
.td-ch{display:grid; grid-template-columns:20px minmax(0,1fr) 70px 34px 58px; gap:9px; align-items:center; font-size:12px}
.td-ch img{width:20px; height:20px; border:1px solid var(--gold2)} .td-ch span{overflow:hidden; text-overflow:ellipsis; white-space:nowrap}
.td-ch em{height:4px; background:rgba(232,64,87,.35); position:relative} .td-ch em i{position:absolute; inset:0 auto 0 0; width:var(--w); background:var(--green)}
.td-ch b{font-weight:600; text-align:right} .td-ch small{font-size:11px; color:var(--muted); text-align:right}
.td-kpis{margin-top:auto; display:grid; grid-template-columns:auto auto minmax(0,1fr); gap:18px; padding-top:10px; border-top:1px solid rgba(200,170,110,.15)}
.td-kpis small{display:block; font-size:9.5px; letter-spacing:.14em; text-transform:uppercase; color:var(--muted); margin-bottom:4px}
.td-kpis b{font-size:15px; font-weight:600; color:var(--cream); display:flex; align-items:center; gap:7px; min-width:0}
.td-best b img{width:22px; height:22px; border:1px solid var(--gold2)} .td-best b span{overflow:hidden; text-overflow:ellipsis; white-space:nowrap}
.td-best b em{font-style:normal; font-weight:400; font-size:12px; color:var(--muted)}
.td-empty{flex:1; display:flex; flex-direction:column; justify-content:center; gap:6px}
.td-empty b{font-size:14px; font-weight:600; color:var(--cream); margin-top:14px} .td-empty span{font-size:12px; color:var(--muted); line-height:1.4}
.td-rank{font-family:var(--serif); font-size:36px; line-height:1.05; background:linear-gradient(180deg, #f7e7c0, #c8aa6e 70%, #9a7a3e); -webkit-background-clip:text; background-clip:text; color:transparent}
.td-season{font-size:12px; letter-spacing:.12em; text-transform:uppercase; color:var(--muted)}
.ov-today.in .td-top{animation:muin .5s ease both}
.ov-log{flex:none; height:92px; min-height:0; margin-top:12px; transition:box-shadow .3s}
.ov-log .log-h{padding:6px 14px}
.ov-log #log{min-height:0; padding:4px 10px; font-size:12.5px; line-height:1.45}
.ov-logx{margin-left:10px; display:flex; align-items:center; gap:6px; padding:3px 10px; cursor:pointer; font:inherit; font-size:10.5px; letter-spacing:.1em; text-transform:uppercase;
  color:var(--muted); background:none; border:1px solid rgba(200,170,110,.25)}
.ov-logx:hover{color:var(--gold); border-color:var(--gold)} .ov-logx i{font-style:normal; transition:transform .3s}
.ov-log.open{position:absolute; left:0; right:0; bottom:0; height:420px; z-index:8; margin:0; background:rgba(1,10,19,.98); backdrop-filter:blur(10px);
  box-shadow:0 -24px 60px rgba(0,0,0,.7); animation:ovlog .3s cubic-bezier(.2,.8,.2,1) both}
.ov-logspace{display:none; flex:none; height:92px; margin-top:12px}
.ov-log.open + .ov-logspace{display:block}
.ov-log.open .ov-logx i{transform:rotate(180deg)}
@keyframes ovlog{from{transform:translateY(40px); opacity:.4}}
/* ======== Statistieken: profiel (speelstijl, wist je dat, wanneer, met wie, records) ======== */
.pf-bar{display:flex; align-items:center; gap:14px; margin:2px 0 14px}
.pf-status{display:flex; align-items:center; gap:10px; font-size:12px; color:var(--muted); min-width:0}
.pf-status b{color:var(--cream); font-weight:600}
.pf-prog{width:120px; height:3px; background:rgba(200,170,110,.15); position:relative; overflow:hidden}
.pf-prog i{position:absolute; inset:0 auto 0 0; width:var(--w); background:linear-gradient(90deg, var(--gold2), var(--gold)); transition:width .8s ease}
.pf-prog.run i::after{content:""; position:absolute; inset:0; background:linear-gradient(90deg, transparent, rgba(255,255,255,.55), transparent); animation:pfscan 1.6s linear infinite}
@keyframes pfscan{from{transform:translateX(-100%)} to{transform:translateX(100%)}}
.pf-bar .st-seg{margin-left:auto}
.pf-h{display:flex; align-items:baseline; gap:12px; margin:0 0 10px}
.pf-h .st-t{font-size:20px}
.pf-sec{margin-bottom:22px}
.pf-style{display:grid; grid-template-columns:5fr 7fr; gap:12px}
.pf-arch{position:relative; overflow:hidden; padding:20px 22px 16px; border:1px solid rgba(200,170,110,.55);
  background:radial-gradient(120% 140% at 0% 0%, rgba(var(--acc),.22), transparent 55%),
             radial-gradient(90% 120% at 100% 100%, rgba(10,200,185,.10), transparent 60%), linear-gradient(180deg, #0e1a2b, #010a13)}
.pf-arch::before{content:""; position:absolute; inset:0; background:repeating-linear-gradient(135deg, rgba(200,170,110,.035) 0 2px, transparent 2px 9px); pointer-events:none}
.pf-emb{position:absolute; right:-18px; top:-22px; width:190px; height:190px; opacity:.16; pointer-events:none}
.pf-emb polygon{fill:none; stroke:var(--gold); stroke-width:1.2}
.pf-emb text{fill:var(--gold); font-size:74px; text-anchor:middle; dominant-baseline:central}
.pf-eye{font-size:10.5px; letter-spacing:.24em; text-transform:uppercase; color:var(--cyan)}
.pf-title{font-family:var(--serif); font-size:36px; line-height:1.08; margin:6px 0 8px; letter-spacing:.01em;
  background:linear-gradient(180deg, #f7e7c0, #c8aa6e 70%, #9a7a3e); -webkit-background-clip:text; background-clip:text; color:transparent}
.pf-desc{font-size:13.5px; line-height:1.5; color:var(--cream); max-width:420px; opacity:.92}
.pf-also{margin-top:6px; font-size:12px; color:var(--muted)} .pf-also b{color:var(--gold); font-weight:600}
.pf-kpis{display:grid; grid-template-columns:repeat(5, 1fr); gap:6px; margin-top:16px; padding-top:12px; border-top:1px solid rgba(200,170,110,.2)}
.pf-kpi b{display:block; font-family:var(--serif); font-size:23px; color:var(--cream); line-height:1.1; font-weight:400}
.pf-kpi span{font-size:9.5px; letter-spacing:.16em; text-transform:uppercase; color:var(--muted)}
.pf-kpi.g b{color:var(--green)} .pf-kpi.r b{color:var(--red)}
.pf-dims{padding:14px 18px 12px}
.pf-dims .pf-dh{display:flex; justify-content:space-between; align-items:baseline; margin-bottom:8px}
.pf-dims .pf-dh b{font-family:var(--serif); font-size:15px; color:var(--gold); font-weight:400}
.pf-dim{display:grid; grid-template-columns:118px 1fr 52px 74px; gap:10px; align-items:center; height:23px; font-size:12.5px}
.pf-dim .l{color:var(--cream)}
.pf-trk{position:relative; height:8px; display:grid; grid-template-columns:repeat(10, 1fr); gap:2px}
.pf-trk span{background:rgba(200,170,110,.10)}
.pf-trk i{position:absolute; left:0; top:0; bottom:0; width:var(--w); background:linear-gradient(90deg, rgba(120,90,40,.5), var(--gold));
  -webkit-mask:repeating-linear-gradient(90deg, #000 0 calc(10% - 2px), transparent calc(10% - 2px) 10%); mask:repeating-linear-gradient(90deg, #000 0 calc(10% - 2px), transparent calc(10% - 2px) 10%);
  transition:width .9s cubic-bezier(.2,.8,.2,1)}
.pf-dim.hi .pf-trk i{background:linear-gradient(90deg, rgba(10,200,185,.35), var(--cyan)); box-shadow:0 0 10px rgba(10,200,185,.4)}
.pf-dim.hi .l{color:var(--cyan)}
.pf-dim.lo .l{color:var(--muted)} .pf-dim.lo .pf-trk i{opacity:.55}
.pf-dim .v{font-family:var(--serif); font-size:14px; color:var(--cream); text-align:right}
.pf-dim .t{font-size:11px; color:var(--muted); text-align:right; white-space:nowrap}
.st-anim .pf-trk i{animation:barw 1.1s cubic-bezier(.2,.8,.2,1) both}
.pf-cards{display:grid; grid-template-columns:repeat(3, 1fr); gap:10px}
.pf-card{position:relative; overflow:hidden; min-height:122px; padding:14px 16px 12px; border:1px solid rgba(120,90,40,.75);
  background:linear-gradient(160deg, rgba(20,34,54,.95), rgba(1,10,19,.96)); transition:transform .2s, border-color .2s, box-shadow .2s}
.pf-card::before{content:""; position:absolute; left:0; top:0; bottom:0; width:2px; background:var(--gold2)}
.pf-card.good::before{background:var(--green); box-shadow:0 0 12px var(--green)}
.pf-card.bad::before{background:var(--red); box-shadow:0 0 12px var(--red)}
.pf-card:hover{transform:translateY(-2px); border-color:var(--gold); box-shadow:0 10px 24px rgba(0,0,0,.45)}
.pf-card .ic{position:absolute; right:10px; top:2px; font-size:58px; line-height:1; color:rgba(200,170,110,.08); pointer-events:none; font-family:"Segoe UI Symbol", var(--sans)}
.pf-card .big{font-family:var(--serif); font-size:36px; line-height:1; color:var(--gold); letter-spacing:.01em}
.pf-card.good .big{color:var(--green)} .pf-card.bad .big{color:var(--red)}
.pf-card .tt{margin-top:7px; font-size:13.5px; color:var(--cream); line-height:1.3}
.pf-card .tt::first-letter{text-transform:uppercase}
.pf-card .sb{margin-top:3px; font-size:11.5px; color:var(--muted); line-height:1.35}
.pf-vs{display:grid; gap:4px; margin-top:9px}
.pf-vs div{display:grid; grid-template-columns:78px 1fr 34px; gap:8px; align-items:center; font-size:10.5px; color:var(--muted)}
.pf-vs em{height:4px; background:rgba(255,255,255,.06); position:relative}
.pf-vs em i{position:absolute; inset:0 auto 0 0; width:var(--w); background:var(--gold2)}
.pf-vs div:first-child em i{background:var(--gold)}
.pf-card.good .pf-vs div:first-child em i{background:var(--green)} .pf-card.bad .pf-vs div:first-child em i{background:var(--red)}
.pf-vs b{font-weight:600; color:var(--cream); text-align:right}
.st-anim .pf-card{animation:muin .5s ease both; animation-delay:calc(var(--d, 0ms) + 250ms)}
.st-anim .pf-vs em i{animation:barw 1s cubic-bezier(.2,.8,.2,1) both; animation-delay:calc(var(--d, 0ms) + 450ms)}
.pf-when{display:grid; grid-template-columns:repeat(4, 1fr); gap:10px}
.pf-chart{padding:12px 14px 10px}
.pf-chart .ct{font-size:10.5px; letter-spacing:.18em; text-transform:uppercase; color:var(--muted); margin-bottom:6px}
.pf-cols{position:relative; display:flex; align-items:flex-end; gap:6px; height:112px; padding-top:16px}
.pf-cols::after{content:""; position:absolute; left:0; right:0; bottom:calc(50% * 96 / 112 + 0px); border-top:1px dashed rgba(200,170,110,.25); pointer-events:none}
.pf-col{flex:1; display:flex; flex-direction:column; align-items:center; justify-content:flex-end; height:100%; min-width:0}
.pf-col b{font-size:11px; font-weight:600; color:var(--cream); margin-bottom:3px}
.pf-col i{width:100%; max-width:30px; height:calc(var(--h) * .96px); background:linear-gradient(180deg, rgba(var(--c),.95), rgba(var(--c),.25)); transition:height .8s cubic-bezier(.2,.8,.2,1)}
.pf-col.best i{box-shadow:0 0 14px rgba(var(--c),.6)}
.pf-col.none b{color:var(--dim)} .pf-col.none i{background:repeating-linear-gradient(45deg, rgba(255,255,255,.06) 0 3px, transparent 3px 6px)}
.st-anim .pf-col i{animation:pfgrow .9s cubic-bezier(.2,.8,.2,1) both}
@keyframes pfgrow{from{height:0}}
.pf-xl{display:flex; gap:6px; margin-top:5px; border-top:1px solid rgba(200,170,110,.25); padding-top:4px}
.pf-xl span{flex:1; text-align:center; font-size:10.5px; color:var(--muted); white-space:nowrap; overflow:hidden}
.pf-xl small{display:block; color:var(--dim); font-size:9.5px}
.pf-people{display:grid; grid-template-columns:repeat(3, 1fr); gap:10px}
.pf-list{padding:12px 14px}
.pf-list .ct{font-size:10.5px; letter-spacing:.18em; text-transform:uppercase; color:var(--muted); margin-bottom:8px}
.pf-row{display:grid; grid-template-columns:28px 1fr 64px 40px; gap:9px; align-items:center; height:34px; font-size:13px}
.pf-row img{width:28px; height:28px; border:1px solid var(--gold2)}
.pf-row .n{min-width:0; overflow:hidden; text-overflow:ellipsis; white-space:nowrap}
.pf-row .n small{display:block; font-size:10.5px; color:var(--muted)}
.pf-row em{height:4px; background:rgba(255,255,255,.07); position:relative}
.pf-row em i{position:absolute; inset:0 auto 0 0; width:var(--w); background:var(--green)}
.pf-row.lose em i{background:var(--red)}
.pf-row b{text-align:right; font-weight:600}
.pf-row b.g{color:var(--green)} .pf-row b.r{color:var(--red)}
.pf-none{font-size:12px; color:var(--muted); line-height:1.5; padding:4px 0}
.pf-sub2{margin-top:10px; padding-top:8px; border-top:1px solid rgba(200,170,110,.18)}
.pf-recs{display:grid; grid-template-columns:repeat(6, 1fr); gap:10px}
.rc{position:relative; overflow:hidden; height:104px; border:1px solid var(--gold2); background:#0a1428; padding:10px 12px}
.rc .rc-art{position:absolute; inset:0; overflow:hidden; pointer-events:none}
.rc .rc-art img{position:absolute; max-width:none; opacity:0; transition:opacity .5s}
.rc .rc-art img.ok{opacity:.35}
.rc::after{content:""; position:absolute; inset:0; background:linear-gradient(180deg, rgba(1,10,19,.25), rgba(1,10,19,.92)); pointer-events:none}
.rc > div{position:relative; z-index:1}
.rc .k{font-size:9.5px; letter-spacing:.16em; text-transform:uppercase; color:var(--gold)}
.rc .v{font-family:var(--serif); font-size:28px; line-height:1.1; margin-top:16px; color:var(--cream)}
.rc .w{font-size:11px; color:var(--muted); white-space:nowrap; overflow:hidden; text-overflow:ellipsis}
.rc .w .st-w, .rc .w .st-l{font-weight:600}
.rc:hover .rc-art img.ok{opacity:.55}
#pf-main{transition:opacity .25s} #pf-main.pf-dim-out{opacity:.45}
.pf-wait{display:flex; align-items:center; gap:16px; padding:22px; border:1px dashed rgba(200,170,110,.4); color:var(--muted); font-size:13px}
.pf-wait b{font-family:var(--serif); font-size:20px; color:var(--gold); font-weight:400; display:block; margin-bottom:3px}
/* ---- statistieken: doel en badges ---- */
.gl-head{display:flex; align-items:baseline; gap:10px} .gl-head b{font-family:var(--serif); font-size:20px; font-weight:400; color:var(--cream)}
.gl-left{margin-inline-start:auto; color:var(--gold); font-size:13px}
.gl-ladder{display:flex; gap:3px; margin:10px 0 6px} .gl-seg{flex:1; height:10px; background:rgba(255,255,255,.06); position:relative; overflow:hidden}
.gl-seg i{position:absolute; inset:0 auto 0 0; width:var(--w); background:linear-gradient(90deg, var(--gold2), var(--gold)); animation:growx .9s ease both; transform-origin:left}
.gl-seg:last-child{box-shadow:inset 0 0 0 1px var(--green)}
.gl-meta{display:flex; gap:14px; flex-wrap:wrap; font-size:12px; color:var(--muted)}
.gl-form{display:flex; gap:6px; flex-wrap:wrap; align-items:center; margin-top:12px; padding-top:10px; border-top:1px solid rgba(200,170,110,.15)}
.gl-form .inp{width:auto} .gl-cs{display:flex; align-items:center; gap:6px; font-size:12px; color:var(--muted)} .gl-cs .inp{width:64px}
.bd-wall{display:grid; grid-template-columns:repeat(4, minmax(0,1fr)); gap:8px}
.bd-tile{display:flex; flex-direction:column; align-items:center; text-align:center; gap:3px; padding:10px 6px; border:1px solid rgba(200,170,110,.15); opacity:.45; animation:muin .45s ease both; animation-delay:var(--d)}
.bd-tile.got{opacity:1; border-color:var(--gold); background:radial-gradient(circle at 50% 0, rgba(200,170,110,.18), transparent 70%)}
.bd-tile i{font-style:normal; font-size:20px} .bd-tile b{font-size:12px; color:var(--cream)} .bd-tile small{font-size:10.5px; color:var(--muted)}
.bd-tile.got small{color:var(--gold)}
</style>
</head>
<body>
<div class="wrap">
  <header>
    <svg class="logo" viewBox="0 0 48 48" aria-hidden="true">
      <polygon points="24,2 44,13.5 44,34.5 24,46 4,34.5 4,13.5" fill="#010a13" stroke="#c8aa6e" stroke-width="1.6"/>
      <polygon points="24,9 38,17 38,31 24,39 10,31 10,17" fill="none" stroke="#785a28" stroke-width="1"/>
      <polygon class="bolt" points="26,11 17,25 22.5,25 20,37 31,21.5 25.5,21.5 28.5,11" fill="#0ac8b9" stroke="#c8aa6e" stroke-width=".9" stroke-linejoin="round"/>
      <polygon class="bolt" points="26.3,13.5 20,23.6 24.6,23.6 22.8,32 28.6,23 24,23 27.6,13.5" fill="#e6fffb"/>
    </svg>
    <div>
      <h1 class="notr">Fritz Autopilot</h1>
      <div class="sub notr" style="text-transform:none">Vibecode beta v__VERSION__</div>
    </div>
    <nav class="tabs">
      <button class="tab active" id="tab-overview" onclick="setTab('overview', true)">Overzicht</button>
      <button class="tab" id="tab-live" onclick="setTab('live', true)">Live<span class="live-dot"></span></button>
      <button class="tab" id="tab-stats" onclick="setTab('stats', true)">Statistieken</button>
      <button class="tab" id="tab-settings" onclick="setTab('settings', true)">Instellingen</button>
    </nav>
    <div class="spacer"></div>
    <div class="lang-wrap font-wrap"><button class="lang-btn notr" id="font-btn" title="Lettertype" onclick="toggleFont(event)"><span class="font-aa">Aa</span></button>
      <div class="lang-menu font-menu" id="font-menu"></div></div>
    <div class="lang-wrap"><button class="lang-btn notr" id="lang-btn" title="Taal" onclick="toggleLang(event)">🌐 <span id="lang-code"></span></button>
      <div class="lang-menu" id="lang-menu"></div></div>
    <div class="pill" id="pill"><span class="dot"></span><span id="pill-text">Verbinden...</span></div>
    <button class="btn" id="stop" onclick="stopApp()">Stop app</button>
  </header>

  <div class="view ov" id="view-overview">
  <section class="hero" id="hero">
    <div class="art" id="art"></div>
    <div class="art-name" id="art-name"></div>
    <canvas class="fx" id="fx"></canvas>
    <div class="ov-l">
      <div class="eyebrow" id="ov-eye">Status</div>
      <div class="phase" id="phase">Opstarten...</div>
      <div class="phase-sub" id="phase-sub"></div>
      <div class="ov-act" id="ov-act"></div>
    </div>
    <div class="ov-r" id="ov-r"></div>
  </section>

  <div id="ov-menu"></div>
  <section class="report" id="report" style="display:none"></section>
  <div class="ov-main">
    <section class="ov-panel ov-pilot">
      <div class="ov-h"><span class="ov-t">Autopilot</span><span class="ov-sub" id="ov-role-sub"></span><div class="st-seg ov-roles" id="ov-roles"></div></div>
      <div class="ov-tiles" id="cards"></div>
    </section>
    <section class="ov-panel ov-today" id="ov-today"></section>
  </div>

  <section class="log ov-log" id="ov-log">
    <div class="log-h"><span>Logboek</span><div class="chips" id="log-chips"></div><small id="log-info"></small>
      <button class="ov-logx" id="ov-logx" onclick="toggleLog()"><span id="ov-logx-t">Uitklappen</span> <i>⌃</i></button></div>
    <div id="log"></div>
    <button class="newmsg" id="newmsg" onclick="logToBottom()">Nieuwe meldingen &darr;</button>
  </section>
  <div class="ov-logspace"></div>
  </div>

  <div class="view hidden" id="view-live">
    <div class="live-bg" id="live-bg"></div>
    <section class="cs-top">
      <div>
        <div class="eyebrow" id="cs-eyebrow">Live</div>
        <div class="cs-title" id="cs-title">Nog geen champ select</div>
        <div class="phase-sub" id="cs-sub">Zodra je champ select ingaat, zie je hier beide teams.</div>
      </div>
      <div class="cs-timer" id="cs-timer"></div>
    </section>
    <div class="live-main" id="live-main">
      <div class="team blue"><div class="team-h"><span>Jouw team</span><span class="banrow" id="bans-mine"></span><span id="score-mine"></span></div><div class="slots" id="team-mine"></div></div>
      <div class="live-side" id="live-side"><div class="mu" id="mu"></div><section class="intel" id="intel"></section></div>
      <div class="team red"><div class="team-h"><span id="score-theirs"></span><span class="banrow" id="bans-theirs"></span><span>Tegenstanders</span></div><div class="slots" id="team-theirs"></div></div>
    </div>
    <div class="cs-foot"><span class="lbl">Logboek</span><div class="mini-log" id="mini-log"></div></div>
  </div>

  <div class="view hidden" id="view-stats"><div class="st-scroll" id="stats-body"><div class="st-empty">Laden...</div></div></div>
  <div class="view hidden" id="view-settings"><div class="st-scroll" id="settings-body"><div class="st-empty">Laden...</div></div></div>
</div>

<div class="store-warn" id="store-warn"></div>
<div class="offline" id="offline"><span id="offline-title">App gestopt</span><small id="offline-sub">Start de app opnieuw om verder te gaan.</small></div>

<script>
const TOKEN = "__TOKEN__";
// ---- vertalen: alle tekst in het dashboard (behalve .notr) ----
const LANG = "__LANG__", LANGS = __LANGS__, TR_DICT = __I18N__, TR_KEYS = __TRKEYS__;
const TR_PATTERNS = [], TR_CACHE = new Map();
for (const k of TR_KEYS) {
  const v = TR_DICT[k] ?? k;        // ook als de vertaling gelijk is: de delen worden dan nog vertaald
  const names = [];
  const body = k.split(/(\{p\d+(?::[^}]*)?\})/).map(part => {
    const m = part.match(/^\{(p\d+)/);
    if (m) { names.push(m[1]); return "([\\s\\S]+?)"; }
    return part.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  }).join("");
  TR_PATTERNS.push([new RegExp("^" + body + "$"), v, names, k.replace(/\{p\d+(?::[^}]*)?\}/g, "").length]);
}
TR_PATTERNS.sort((a, b) => b[3] - a[3]);   // langste vaste tekst eerst ("nog {p0} games" voor "{p0} games")
function T(s){
  if (LANG === "nl" || !s) return s;
  const d = TR_DICT[s];
  if (d !== undefined) return d;
  const c = TR_CACHE.get(s);
  if (c !== undefined) return c;
  let out = s;
  for (const [re, v, names] of TR_PATTERNS) {
    const m = s.match(re);
    if (m) { out = v.replace(/\{(p\d+)(?::[^}]*)?\}/g, (all, n) => { const i = names.indexOf(n); return i >= 0 ? T(m[i + 1]) : all; }); break; }
  }
  if (TR_CACHE.size > 4000) TR_CACHE.clear();
  TR_CACHE.set(s, out);
  return out;
}
const TR_SEEN = new Set();       // (alleen voor het verzamelen van teksten)
function trText(node){
  const v = node.nodeValue, t = v.trim();
  if (!t || !/\p{L}/u.test(t)) return;
  if (window.__collect) TR_SEEN.add(t);
  const r = T(t);
  if (r !== t) node.nodeValue = v.replace(t, r);
}
function trAttrs(el){
  for (const a of ["title", "placeholder"]) {
    const t = el.getAttribute && el.getAttribute(a);
    if (!t) continue;
    if (window.__collect) TR_SEEN.add(t);
    const r = T(t);
    if (r !== t) el.setAttribute(a, r);
  }
}
function trTree(root){
  if (LANG === "nl" && !window.__collect) return;
  if (root.nodeType === 3) { const p = root.parentElement; if (!p || !p.closest(".notr, script, style")) trText(root); return; }
  if (root.nodeType !== 1 || root.closest(".notr, script, style")) return;
  trAttrs(root);
  const w = document.createTreeWalker(root, NodeFilter.SHOW_TEXT | NodeFilter.SHOW_ELEMENT,
    {acceptNode: n => n.nodeType === 1 && n.matches(".notr, script, style") ? NodeFilter.FILTER_REJECT : NodeFilter.FILTER_ACCEPT});
  let n;
  while ((n = w.nextNode())) { if (n.nodeType === 3) trText(n); else trAttrs(n); }
}
if (LANG !== "nl" || window.__collect) {
  new MutationObserver(muts => {
    for (const m of muts) {
      if (m.type === "characterData") trTree(m.target);
      else if (m.type === "attributes") trAttrs(m.target);
      else m.addedNodes.forEach(trTree);
    }
  }).observe(document.documentElement, {childList: true, subtree: true, characterData: true, attributes: true, attributeFilter: ["title", "placeholder"]});
}
document.documentElement.lang = LANG;
document.getElementById("lang-code").textContent = LANG.toUpperCase();
document.getElementById("lang-btn").title = T("Taal");
trTree(document.body);            // tekst die al in de pagina stond
function fitHeader(){
  const h = document.querySelector("header");
  if (!h) return;
  h.classList.remove("tight", "tighter");
  if (h.scrollWidth > h.clientWidth + 1) h.classList.add("tight");
  if (h.scrollWidth > h.clientWidth + 1) h.classList.add("tighter");
}
window.addEventListener("resize", fitHeader);
if (window.ResizeObserver) { const ro = new ResizeObserver(() => requestAnimationFrame(fitHeader)); ["pill", "stop"].forEach(id => ro.observe(document.getElementById(id))); }
fitHeader();
function toggleLang(e){
  e.stopPropagation();
  const m = $("lang-menu");
  const fm = $("font-menu"); if (fm) fm.classList.remove("open");
  if (!m.innerHTML) m.innerHTML = LANGS.map(([c, n]) => `<button class="notr${c === LANG ? " on" : ""}" onclick="setLang('${c}')"><span>${n}</span><small>${c.toUpperCase()}</small></button>`).join("");
  m.classList.toggle("open");
}
document.addEventListener("click", () => { const m = document.getElementById("lang-menu"); if (m) m.classList.remove("open"); });

// ======== Lettertype ========
// Koppen (--serif) + tekst (--sans). Google Fonts; zonder internet valt het terug op de standaard.
const FONT_SETS = [
  {id: "classic", name: "Klassiek", desc: "Standaard van Fritz", head: 'Georgia, "Times New Roman", serif', body: '"Segoe UI", system-ui, sans-serif'},
  {id: "rift", name: "Rift", desc: "Lijkt het meest op de League-client", head: '"Cinzel", Georgia, serif', body: '"Source Sans 3", "Segoe UI", sans-serif',
   g: ["Cinzel:wght@400;600;700", "Source+Sans+3:wght@400;500;600;700"]},
  {id: "elegant", name: "Elegant", desc: "Klassieke koppen, moderne tekst", head: '"Marcellus", Georgia, serif', body: '"Inter", "Segoe UI", sans-serif',
   g: ["Marcellus", "Inter:wght@400;500;600;700"]},
  {id: "modern", name: "Modern", desc: "Strak en heel goed leesbaar", head: '"Inter", "Segoe UI", sans-serif', body: '"Inter", "Segoe UI", sans-serif',
   g: ["Inter:wght@400;500;600;700"]},
  {id: "esports", name: "Esports", desc: "Smalle HUD-letters zoals op streams", head: '"Rajdhani", "Segoe UI", sans-serif', body: '"Barlow", "Segoe UI", sans-serif',
   g: ["Rajdhani:wght@500;600;700", "Barlow:wght@400;500;600;700"]},
  {id: "scifi", name: "Sci-fi", desc: "Futuristisch, met een tech-randje", head: '"Oxanium", "Segoe UI", sans-serif', body: '"Exo 2", "Segoe UI", sans-serif',
   g: ["Oxanium:wght@400;600;700", "Exo+2:wght@400;500;600;700"]},
  {id: "strak", name: "Strak", desc: "Windows-lettertype, werkt ook zonder internet", head: 'Bahnschrift, "Segoe UI", sans-serif', body: 'Bahnschrift, "Segoe UI", sans-serif'},
  {id: "rond", name: "Rond", desc: "Zacht en vriendelijk", head: '"Nunito", "Segoe UI", sans-serif', body: '"Nunito", "Segoe UI", sans-serif',
   g: ["Nunito:wght@400;600;700;800"]},
];
let FONT = "__FONT__";
const fontUrl = (fams, text) => "https://fonts.googleapis.com/css2?" + fams.map(f => "family=" + f).join("&") +
  (text ? "&text=" + encodeURIComponent(text) : "") + "&display=swap";
function addCss(id, href){
  if (document.getElementById(id)) return;
  const l = document.createElement("link");
  l.id = id; l.rel = "stylesheet"; l.href = href;
  document.head.appendChild(l);
}
function applyFont(id){
  const f = FONT_SETS.find(x => x.id === id) || FONT_SETS[0];
  FONT = f.id;
  if (f.g) addCss("font-" + f.id, fontUrl(f.g));
  const root = document.documentElement.style;
  root.setProperty("--serif", f.head);
  root.setProperty("--sans", f.body);
  document.documentElement.dataset.font = f.id;
  if (document.fonts && document.fonts.ready) document.fonts.ready.then(() => { if (typeof fitHeader === "function") fitHeader(); });
  setTimeout(() => { if (typeof fitHeader === "function") fitHeader(); }, 900);
}
function fontMenuHtml(){
  return `<div class="fm-h">${esc(T("Lettertype"))}</div>` + FONT_SETS.map(f =>
    `<button class="${f.id === FONT ? "on" : ""}" onclick="setFont('${f.id}')">
       <span class="fm-n notr" style="font-family:${esc(f.head)}">${esc(T(f.name))}</span>
       <span class="fm-s notr" style="font-family:${esc(f.body)}">Ahri vs Sion · 3-2 · +19 LP</span>
       <small>${esc(T(f.desc))}</small></button>`).join("");
}
function toggleFont(e){
  e.stopPropagation();
  const m = $("font-menu");
  const lm = $("lang-menu"); if (lm) lm.classList.remove("open");
  // voorbeeldletters alleen voor de tekens in het menu (klein en snel)
  FONT_SETS.forEach(f => { if (f.g) addCss("font-prev-" + f.id, fontUrl(f.g.map(x => x.split(":")[0]),
    T(f.name) + "Ahri vs Sion · 3-2 · +19 LP" + f.name)); });
  m.innerHTML = fontMenuHtml();
  m.classList.toggle("open");
}
async function setFont(id){
  applyFont(id);
  $("font-menu").innerHTML = fontMenuHtml();
  try { await fetch("/api/font", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"}, body: JSON.stringify({font: id})}); } catch (e) {}
}
document.addEventListener("click", e => { const m = document.getElementById("font-menu"); if (m && !e.target.closest(".font-wrap")) m.classList.remove("open"); });
document.getElementById("font-btn").title = T("Lettertype");
applyFont(FONT);

// ======== Discord-meldingen (Instellingen) ========
let NOTIFY = null, notifyUrl = "", notifyMsg = null;
async function loadNotify(){
  try { NOTIFY = await (await fetch("/api/notify", {cache: "no-store", headers: {"X-Token": TOKEN}})).json(); } catch (e) {}
  if (setPage === "general") renderSettings();
}
async function saveNotify(body){
  try {
    const r = await fetch("/api/notify", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"}, body: JSON.stringify(body)});
    const d = await r.json();
    if (r.ok) { NOTIFY = d; notifyMsg = null; if ("url" in body) notifyUrl = ""; }
    else notifyMsg = {ok: false, msg: d.error || ("HTTP " + r.status)};
  } catch (e) { notifyMsg = {ok: false, msg: String(e)}; }
  renderSettings();
}
async function testNotify(btn){
  btn.disabled = true; notifyMsg = {ok: null, msg: T("Versturen...")}; renderSettings();
  try {
    const r = await fetch("/api/notify-test", {method: "POST", headers: {"X-Token": TOKEN}});
    const d = await r.json();
    notifyMsg = r.ok ? {ok: d.ok, msg: d.ok ? T("Gelukt! Kijk in je Discord-kanaal.") : d.msg} : {ok: false, msg: d.error || ("HTTP " + r.status)};
    if (d.events) NOTIFY = d;
  } catch (e) { notifyMsg = {ok: false, msg: String(e)}; }
  renderSettings();
}
function notifySection(){
  if (!NOTIFY) { loadNotify(); return ""; }
  const ev = NOTIFY.events || {};
  const chk = (k, label) => `<label class="st-chk"><input type="checkbox"${ev[k] ? " checked" : ""}
      onchange="saveNotify({events: Object.assign({}, NOTIFY.events, {${k}: this.checked})})">${esc(T(label))}</label>`;
  const status = notifyMsg ? `<span class="nt-msg ${notifyMsg.ok === true ? "st-w" : notifyMsg.ok === false ? "st-l" : ""}">${esc(notifyMsg.msg)}</span>`
    : NOTIFY.last && !NOTIFY.last.ok ? `<span class="nt-msg st-l">${esc(T("Laatste melding mislukt:"))} ${esc(NOTIFY.last.msg)}</span>` : "";
  return `<div class="st-sec"><div class="st-h"><div class="st-t">${esc(T("Meldingen op Discord"))}</div>
      <div class="st-sub">${esc(T("handig als je tijdens de queue even weg bent"))}</div></div>
    <div class="st-panel st-opts">
      <div class="row nt-row">
        <input class="inp" id="nt-url" type="password" autocomplete="off" spellcheck="false" style="flex:1; min-width:260px"
          placeholder="${NOTIFY.set ? esc(T("Webhook ingesteld")) + " (" + esc(NOTIFY.hint) + ") – " + esc(T("plak een nieuwe link om te vervangen")) : "https://discord.com/api/webhooks/..."}"
          value="${esc(notifyUrl)}" oninput="notifyUrl = this.value">
        <button class="btn sm" onclick="saveNotify({url: notifyUrl.trim()})">${esc(T("Opslaan"))}</button>
        <button class="btn sm" onclick="testNotify(this)"${NOTIFY.set ? "" : " disabled"}>${esc(T("Test"))}</button>
        ${NOTIFY.set ? `<button class="btn sm" onclick="saveNotify({url: ''})">${esc(T("Verwijderen"))}</button>` : ""}
      </div>
      ${status ? `<div class="row">${status}</div>` : ""}
      <div class="nt-evs"><label class="st-chk"><input type="checkbox"${NOTIFY.on !== false ? " checked" : ""}
          onchange="saveNotify({on: this.checked})"><b>${esc(T("Meldingen aan"))}</b></label>
        ${chk("accept", "Match gevonden (geaccepteerd, of accepteer zelf)")}
        ${chk("action", "Je moet zelf kiezen (geen van je picks beschikbaar)")}
        ${chk("report", "Rapportkaart na elke game")}
        ${chk("tips", "Tips aan het begin van elke game")}
        ${chk("week", "Weekoverzicht op zondagavond")}</div>
      <div class="st-sub nt-how">${esc(T("Zo maak je een webhook: Discord → jouw server → Serverinstellingen → Integraties → Webhooks → Nieuwe webhook → kies een kanaal → Webhook-URL kopiëren. Plak die link hierboven. Zet op je telefoon de meldingen van dat kanaal op 'Alle berichten'."))}</div>
    </div></div>`;
}

async function setLang(c){
  if (c === LANG) return;
  try {
    await fetch("/api/lang", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"}, body: JSON.stringify({lang: c})});
  } catch (e) {}
  location.reload();
}
const AV = "__VERSION__";   // versie in plaatjes-URL's: na een update geen oude plaatjes uit de cache
const PARAMS = new URLSearchParams(location.search);
const IS_APP = PARAMS.has("app");   // het app-venster zelf
const IS_OBS = PARAMS.has("obs");   // weergave voor OBS (alleen kijken)
if (IS_OBS) document.body.classList.add("obs");
const PHASES = {
  None: ["Client open", "Maak een lobby aan, de app staat paraat."],
  Lobby: ["In de lobby", "Start de queue, ik hou de wacht."],
  Matchmaking: ["In de queue", "Op zoek naar een match..."],
  ReadyCheck: ["Match gevonden!", ""],
  ChampSelect: ["Champ select", ""],
  GameStart: ["Laadscherm", "Succes daar op de Rift!"],
  InProgress: ["In game", "Veel plezier. Ik wacht hier op de volgende."],
  WaitingForStats: ["Na de game", "Statistieken laden..."],
  PreEndOfGame: ["Na de game", ""],
  EndOfGame: ["Na de game", "Klaar voor de volgende? Start de queue."],
  Reconnect: ["Reconnect", "Klik op reconnect in de client."]
};
const CARDS = [
  {k: "accept", t: "Auto-accept"},
  {k: "ban", t: "Auto-ban"},
  {k: "pick", t: "Auto-pick"},
  {k: "runes", t: "Auto-runes"}
];
let since = 0, built = false, fails = 0, stopArmed = false, lists = null;
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const fmt = s => { s = Math.max(0, Math.floor(s || 0)); const h = Math.floor(s / 3600), m = Math.floor(s % 3600 / 60), x = String(s % 60).padStart(2, "0");
  return h ? h + ":" + String(m).padStart(2, "0") + ":" + x : m + ":" + x; };
// Icoon niet gelukt? Dan zie je de letter eronder, en probeert de app het later opnieuw.
function fb(img){ img.classList.add("fail"); }
let iconRetryAt = 0;
function retryIcons(){
  if (Date.now() - iconRetryAt < 5000) return;
  iconRetryAt = Date.now();
  document.querySelectorAll("img.fail").forEach(img => { img.src = img.src.split("?")[0] + "?r=" + Date.now(); });
}
function chHtml(c, i){
  const num = i === undefined ? "" : `<span class="n">${i + 1}</span>`;
  return `<div class="ch" data-id="${c.id}" title="${esc(c.name)}"><span>${esc(c.name.charAt(0))}</span><img src="/icon/${c.id}?v=${AV}" onerror="fb(this)" onload="this.classList.remove('fail')">${num}</div>`;
}

// ---- bewegende art: geanimeerde splash art (banner en Live) ----
const REDUCED = matchMedia("(prefers-reduced-motion: reduce)").matches;
let VIDEOS = true;
const MEDIA = {};
function media(id){
  const m = MEDIA[id];
  if (m && (m.ok || Date.now() - m.at < 4000)) return m.p;     // nog niets gevonden: na 4 s opnieuw vragen
  const e = {at: Date.now(), ok: false};
  e.p = fetch(`/api/media/${id}?v=${AV}`, {cache: "no-store"}).then(r => r.ok ? r.json() : null)
    .then(d => { e.ok = !!(d && d.known); return d; })
    .catch(() => null);
  MEDIA[id] = e;
  return e.p;
}
// Banner: geanimeerde splash art van alle champions, in willekeurige volgorde, met overvloeier.
function mkLayer(){
  const w = document.createElement("div"), v = document.createElement("video");
  w.className = "hvw"; v.muted = true; v.playsInline = true; v.loop = true; v.preload = "auto";
  v.addEventListener("playing", () => v.classList.add("on"));
  v.addEventListener("error", () => { if (v.getAttribute("src")) w._bad = true; });
  w.appendChild(v);
  return w;
}
const layers = [mkLayer(), mkLayer()];
let front = 0, SHOW = [], showPos = 0, showMode = false, showTimer = null, showTry = 0, showRotate = 20;

// ---- gezicht in beeld ----
// Elke skin heeft een vierkant tegelplaatje dat Riot rond het gezicht uitsnijdt. Dat plaatje
// zoeken we terug in de splash art; zo weten we waar het gezicht zit en schuiven we de art zo
// dat het gezicht in beeld staat. Dat gaat helemaal automatisch.
const FACE_AT = {x: 0.5, y: 0.42};        // plek van het gezicht binnen het art-vlak
const FACE_IN_TILE = 0.28;                // het gezicht zit meestal in het bovenste derde van de tegel
const FACE_DEFAULT = {x: 0.5, y: 0.26};   // geen tegel gevonden: bij splash art zit het hoofd meestal hier
const FOCUS_V = 2;                        // versie van de automatische meting (oude metingen opnieuw doen)
const loadImg = src => new Promise((ok, fail) => { const im = new Image(); im.onload = () => ok(im); im.onerror = fail; im.src = src; });
function grayOf(img, w, h){
  const c = document.createElement("canvas"); c.width = w; c.height = h;
  const x = c.getContext("2d", {willReadFrequently: true}); x.drawImage(img, 0, 0, w, h);
  const d = x.getImageData(0, 0, w, h).data, g = new Float32Array(w * h);
  for (let i = 0; i < w * h; i++) g[i] = d[4 * i] * 0.3 + d[4 * i + 1] * 0.59 + d[4 * i + 2] * 0.11;
  return g;
}
async function findFace(splash, tile){
  const W = 128, H = Math.max(16, Math.round(W * (splash.naturalHeight || splash.height) / (splash.naturalWidth || splash.width)));
  const S = grayOf(splash, W, H), I = new Float64Array((W + 1) * (H + 1));
  for (let y = 0; y < H; y++) { let row = 0; for (let x = 0; x < W; x++) { row += S[y * W + x]; I[(y + 1) * (W + 1) + x + 1] = I[y * (W + 1) + x + 1] + row; } }
  let best = {err: Infinity};
  for (let s = Math.round(H * 0.2); s <= Math.min(H, W); s += 2) {
    const T = grayOf(tile, s, s); let tm = 0;
    for (let i = 0; i < T.length; i++) tm += T[i];
    tm /= T.length;
    const st = s > 36 ? 2 : 1;
    for (let y = 0; y + s <= H; y++) for (let x = 0; x + s <= W; x++) {
      // helderheidsverschil tussen tegel en splash wegrekenen (gemiddelde per venster)
      const off = (I[(y + s) * (W + 1) + x + s] - I[y * (W + 1) + x + s] - I[(y + s) * (W + 1) + x] + I[y * (W + 1) + x]) / (s * s) - tm;
      let e = 0, n = 0;
      for (let j = 0; j < s; j += st) { const r = (y + j) * W + x, tr = j * s; for (let i = 0; i < s; i += st) { e += Math.abs(S[r + i] - off - T[tr + i]); n++; } }
      e /= n;
      if (e < best.err) best = {err: e, x, y, s};
    }
    await new Promise(r => setTimeout(r, 0));        // tussendoor de pagina laten ademen
  }
  return {x: (best.x + best.s / 2) / W, y: (best.y + best.s * FACE_IN_TILE) / H, err: best.err};
}
function saveFocus(e, manual, video){
  const f = video ? e.vfocus : e.focus;
  fetch("/api/art-focus", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"},
    body: JSON.stringify({id: video ? `${e.id}v` : e.id, x: f.x, y: f.y, manual: !!manual, v: video ? 3 : FOCUS_V})}).catch(() => {});
}
// De geanimeerde versie is soms anders uitgesneden of ingekleurd dan de stilstaande splash. Daarom zoekt
// Fritz het gezicht van de stilstaande versie (een uitsnede rond het gezicht) terug in een beeld uit de video.
// Vergelijken gaat met genormaliseerde correlatie, dus andere kleuren of helderheid maken niet uit.
// Twijfelachtig resultaat? Dan geldt gewoon de plek uit de stilstaande splash.
let vfChain = Promise.resolve();
function nccFind(frame, still, f, frac){
  const W = 128, H = Math.max(16, Math.round(W * frame.height / frame.width));
  const S = grayOf(frame, W, H);
  const I = new Float64Array((W + 1) * (H + 1)), I2 = new Float64Array((W + 1) * (H + 1));
  for (let y = 0; y < H; y++) { let r = 0, r2 = 0; for (let x = 0; x < W; x++) { const v = S[y * W + x]; r += v; r2 += v * v;
    I[(y + 1) * (W + 1) + x + 1] = I[y * (W + 1) + x + 1] + r; I2[(y + 1) * (W + 1) + x + 1] = I2[y * (W + 1) + x + 1] + r2; } }
  // uitsnede rond het gezicht in de stilstaande splash
  const sw = still.naturalWidth || still.width, sh = still.naturalHeight || still.height;
  const side = Math.round(sh * frac), cx = f.x * sw, cy = f.y * sh;
  const x0 = Math.max(0, Math.min(sw - side, cx - side / 2)), y0 = Math.max(0, Math.min(sh - side, cy - side * 0.4));
  const off = {x: (cx - x0) / side, y: (cy - y0) / side};
  const cut = document.createElement("canvas"); cut.width = side; cut.height = side;
  cut.getContext("2d").drawImage(still, x0, y0, side, side, 0, 0, side, side);
  const expect = frac * H;
  let best = {c: -2};
  for (let s = Math.max(8, Math.round(expect * 0.65)); s <= Math.min(H, W, Math.round(expect * 1.4)); s += 2) {
    const T = grayOf(cut, s, s);
    let m = 0; for (let i = 0; i < T.length; i++) m += T[i];
    m /= T.length;
    let sd = 0; for (let i = 0; i < T.length; i++) { T[i] -= m; sd += T[i] * T[i]; }
    sd = Math.sqrt(sd / T.length) || 1;
    const st = s > 40 ? 2 : 1;
    for (let y = 0; y + s <= H; y += st) for (let x = 0; x + s <= W; x += st) {
      const A = (y + s) * (W + 1) + x + s, B = y * (W + 1) + x + s, C = (y + s) * (W + 1) + x, D = y * (W + 1) + x;
      const n = s * s, mw = (I[A] - I[B] - I[C] + I[D]) / n, vw = (I2[A] - I2[B] - I2[C] + I2[D]) / n - mw * mw;
      if (vw < 4) continue;
      let dot = 0;
      for (let j = 0; j < s; j += st) { const r = (y + j) * W + x, tr = j * s; for (let i = 0; i < s; i += st) dot += S[r + i] * T[tr + i]; }
      const c = dot / ((n / (st * st)) * Math.sqrt(vw) * sd);
      if (c > best.c) best = {c, x, y, s};
    }
  }
  if (best.c < -1) return null;
  return {c: best.c, x: (best.x + off.x * best.s) / W, y: (best.y + off.y * best.s) / H};
}
function ensureVideoFocus(e){
  if (!e || !e.video || e.vfocus || e.vTried || REDUCED) return Promise.resolve();
  e.vTried = true;
  vfChain = vfChain.then(() => new Promise(res => {
    if (!e.focus || !e.still) return res();                // zonder gezicht in de stilstaande splash: die plek gebruiken
    const v = document.createElement("video");
    v.muted = true; v.preload = "auto"; v.playsInline = true;
    let done = false;
    const fin = () => { if (done) return; done = true; v.removeAttribute("src"); v.load(); res(); };
    setTimeout(fin, 15000);
    v.onloadedmetadata = () => { if (v.videoWidth) e.var = v.videoWidth / v.videoHeight; v.currentTime = Math.min(1.5, (v.duration || 3) / 3); };
    v.onseeked = async () => {
      try {
        const c = document.createElement("canvas");
        c.width = v.videoWidth; c.height = v.videoHeight;
        c.getContext("2d").drawImage(v, 0, 0);
        const still = await loadImg(e.still);
        const r = nccFind(c, still, e.focus, 0.42);
        const far = r && Math.hypot(r.x - e.focus.x, r.y - e.focus.y) > 0.3;
        e.vfocus = r && r.c >= 0.5 && !(far && r.c < 0.7) ? {x: r.x, y: r.y} : {x: e.focus.x, y: e.focus.y};
        saveFocus(e, false, true);
      } catch (err) {}
      fin();
    };
    v.onerror = fin;
    v.src = e.video;
  }));
  return vfChain;
}
// Waar komt de art in een vak? Te breed vak (anders valt het gezicht er makkelijk af)? Dan een 'paneel':
// de art iets kleiner zodat minstens minVis van de hoogte in beeld is, met zachte randen.
function frameRect(W, H, ar, f, at, maxZoom, minVis){
  const cl = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
  const z = Math.min(maxZoom || 1.5, Math.max(1, at.x / Math.max(f.x, 0.01), (1 - at.x) / Math.max(1 - f.x, 0.01)));
  let rw = W * z, rh = rw / ar;
  if (rh < H) { rh = H; rw = H * ar; }
  let panel = false;
  if (minVis && H / rh < minVis) { rh = H / minVis; rw = rh * ar; panel = rw < W - 2; if (!panel && rw < W) { rw = W; rh = W / ar; } }
  const L = panel ? cl(at.x * W - f.x * rw, 0, W - rw) : cl(at.x * W - f.x * rw, W - rw, 0);
  const T = cl(at.y * H - f.y * rh, H - rh, 0);
  return {L, T, rw, rh, panel, l: panel && L > 1, r: panel && L + rw < W - 1};
}
function panelMask(r){
  if (!r.panel) return "";
  const a = r.l ? "transparent 0, rgba(0,0,0,.6) 14%, #000 34%" : "#000 0";
  const b = r.r ? "#000 66%, rgba(0,0,0,.6) 86%, transparent 100%" : "#000 100%";
  return `linear-gradient(90deg, ${a}, ${b})`;
}
// Waar is in een vak nog plek zonder tekst? Daar hoort het gezicht (anders staat de tekst eroverheen).
function textSpan(el){
  if (!el) return null;
  const rg = document.createRange();
  rg.selectNodeContents(el);
  let l = Infinity, r = -Infinity;
  for (const b of rg.getClientRects()) if (b.width > 1 && b.height > 1) { l = Math.min(l, b.left); r = Math.max(r, b.right); }
  return r > l ? [l, r] : null;
}
function freeX(box, els, fallback){
  const b = box.getBoundingClientRect();
  if (!b.width) return fallback;
  const occ = els.map(textSpan).filter(Boolean).map(([l, r]) => [Math.max(b.left, l - 28), Math.min(b.right, r + 28)])
    .filter(([l, r]) => r > l).sort((x, y) => x[0] - y[0]);
  let best = null, cur = b.left;
  for (const [l, r] of occ.concat([[b.right, b.right]])) {
    if (l - cur > (best ? best[1] - best[0] : 0)) best = [cur, l];
    cur = Math.max(cur, r);
  }
  if (!best || best[1] - best[0] < b.width * 0.16) return fallback;
  return Math.max(0.12, Math.min(0.88, ((best[0] + best[1]) / 2 - b.left) / b.width));
}
function mediaFocus(e, m){
  const vid = m && m.tagName === "VIDEO";
  return {f: (vid && e.vfocus) || e.focus || FACE_DEFAULT, ar: (vid && e.var) || e.ar || 16 / 9};
}
async function ensureFocus(e){
  if (e.focusTried) return;
  e.focusTried = true;
  try {
    const still = await loadImg(e.still);
    e.ar = still.naturalWidth / still.naturalHeight;
    if (e.focus || !e.tile) return;
    const f = await findFace(still, await loadImg(e.tile));
    if (f.err < 26) { e.focus = {x: f.x, y: f.y}; saveFocus(e, false); }
  } catch (err) {}
}
async function ensureFocusAll(e){ await ensureFocus(e); await ensureVideoFocus(e); }
async function videoFocusAfter(e){ await ensureFocus(e); await ensureVideoFocus(e); }
const OV_VIS = 0.55;                      // Overzicht-banner: minstens 55% van de hoogte van de art in beeld
function placeLayer(layer){
  const e = layer._entry;
  if (!e || !layer.clientWidth) return;
  const W = layer.clientWidth, H = layer.clientHeight, v = layer.querySelector("video");
  const hero = $("hero");
  const at = {x: freeX(layer, [hero.querySelector(".phase"), hero.querySelector(".phase-sub"), hero.querySelector(".eyebrow"), hero.querySelector(".stats"), $("art-name")], FACE_AT.x), y: FACE_AT.y};
  const s = mediaFocus(e, null), rs = frameRect(W, H, s.ar, s.f, at, 1.5, OV_VIS);
  layer.style.backgroundSize = `${rs.rw.toFixed(0)}px ${rs.rh.toFixed(0)}px`;
  layer.style.backgroundPosition = `${rs.L.toFixed(0)}px ${rs.T.toFixed(0)}px`;
  const mv = mediaFocus(e, v), rv = frameRect(W, H, mv.ar, mv.f, at, 1.5, OV_VIS);
  const vs = v.style;
  vs.left = rv.L.toFixed(0) + "px"; vs.top = rv.T.toFixed(0) + "px"; vs.width = rv.rw.toFixed(0) + "px"; vs.height = rv.rh.toFixed(0) + "px";
  // zachte randen rond het paneel (in de coördinaten van de laag); links altijd uitfaden
  const r = e.video ? rv : rs;
  const a = Math.max(0, r.L), b = Math.min(W, r.L + r.rw), w = b - a;
  const mask = `linear-gradient(90deg, transparent ${a.toFixed(0)}px, #000 ${(a + w * 0.34).toFixed(0)}px${r.r ? `, #000 ${(b - w * 0.3).toFixed(0)}px, transparent ${b.toFixed(0)}px` : ""})`;
  layer.style.webkitMaskImage = layer.style.maskImage = mask;
  const f = e.video ? mv.f : s.f;
  layer.style.transformOrigin = `${(r.L + f.x * r.rw).toFixed(0)}px ${(r.T + f.y * r.rh).toFixed(0)}px`;
}
addEventListener("resize", () => layers.forEach(placeLayer));
function shuffle(a){ for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; }
async function loadShowcase(){
  showTry = Date.now();
  try {
    const d = await (await fetch("/api/showcase", {cache: "no-store"})).json();
    if (!showMode && d.list && d.list.length) showcaseStart(d.list);
    queueOwnId(d.list || []);
    if ((d.list || []).some(e => e.own && !e.champ)) setTimeout(recheckOwn, 20000);
  } catch (e) {}
}
function nextEntry(){
  for (let i = 0; i < SHOW.length; i++) {
    const e = SHOW[showPos++ % SHOW.length];
    if (!e.bad && e !== layers[front]._entry) return e;
  }
  return null;
}
function prepare(layer, e){
  const v = layer.querySelector("video");
  layer._entry = e; layer._bad = false;
  layer.style.backgroundImage = e.still ? `url('${e.still}')` : "none";
  v.classList.remove("on");
  v.onloadedmetadata = () => { if (v.videoWidth) { e.var = v.videoWidth / v.videoHeight; if (!e.ar) e.ar = e.var; placeLayer(layer); } };
  if (e.video) { v.src = e.video; v.load(); } else { v.removeAttribute("src"); v.load(); }
  placeLayer(layer);
  return ensureFocusAll(e).then(() => { if (layer._entry === e) placeLayer(layer); });
}
function reveal(layer, old){
  // nieuwe laag start op hetzelfde zoom-moment als de oude -> geen verschil in formaat
  const ref = old && old._t0 ? old._t0 : performance.now();
  layer._t0 = ref;
  layer.style.setProperty("--ph", `${(-(performance.now() - ref) / 1000).toFixed(2)}s`);
  layer.classList.add("act", "show");
  liveBgShow(layer._entry);
  if (tab === "overview" && !document.hidden && layer._entry.video) layer.querySelector("video").play().catch(() => {});
  $("art-name").textContent = layer._entry.name;
  ovColor(layer._entry);
  placeLayer(layer);
  if (old) {
    old.classList.remove("show");
    setTimeout(() => {
      if (old.classList.contains("show")) return;
      old.classList.remove("act");
      const ov = old.querySelector("video");
      ov.pause(); ov.classList.remove("on"); ov.removeAttribute("src"); ov.load();
    }, 1900);
  }
}
async function showcaseStart(list){
  SHOW = shuffle(list.slice()); showMode = true; artIdx = -1;
  clearTimeout(artTimer);
  const e = nextEntry();
  if (!e) return;
  // eerst weten waar het gezicht zit (max 3 s), dan pas tonen
  await Promise.race([prepare(layers[front], e), new Promise(r => setTimeout(r, 3000))]);
  squad.forEach((c, j) => { const sp = $("sp-" + j); if (sp) sp.classList.remove("show"); });
  reveal(layers[front], null);
  scheduleNext();
}
function scheduleNext(){
  clearTimeout(showTimer);
  // 5 s voor het wisselen de volgende al laden, dan pas overvloeien als die klaar is om te spelen
  showTimer = setTimeout(() => {
    const e = nextEntry();
    if (!e) return scheduleNext();
    prepare(layers[1 - front], e);
    waitReady(0);
  }, Math.max(3000, showRotate * 1000 - 5000));
}
function waitReady(tries){
  const layer = layers[1 - front], v = layer.querySelector("video");
  // klaar om te spelen -> overvloeien; video kapot of traag -> toch wisselen: dan zie je de
  // stilstaande art van die skin en komt de animatie erbij zodra hij binnen is
  if (tries >= 5 && (v.readyState >= 3 || layer._bad || !layer._entry.video || tries >= 12)) {
    const old = layers[front];
    front = 1 - front;
    reveal(layer, old);
    return scheduleNext();
  }
  showTimer = setTimeout(() => waitReady(tries + 1), 1000);
}
// Live-tab: dezelfde artwork als de banner, maar gedempt op de achtergrond
const liveBgLayers = [0, 1].map(() => {
  const w = document.createElement("div"), v = document.createElement("video");
  w.className = "lb"; v.muted = true; v.playsInline = true; v.loop = true; v.preload = "metadata";
  v.addEventListener("playing", () => v.classList.add("on"));
  w.appendChild(v);
  return w;
});
let liveBgFront = 0, liveBgEntry = null;
liveBgLayers.forEach(l => $("live-bg").appendChild(l));
function liveBgShow(e){
  if (!e || e === liveBgEntry) return;
  liveBgEntry = e;
  const old = liveBgLayers[liveBgFront];
  liveBgFront = 1 - liveBgFront;
  const nw = liveBgLayers[liveBgFront], v = nw.querySelector("video");
  const f = e.focus || FACE_DEFAULT, pos = `${(f.x * 100).toFixed(0)}% ${(f.y * 100).toFixed(0)}%`;
  nw.style.backgroundImage = e.still ? `url('${e.still}')` : "none";
  const fv = e.vfocus || f;
  nw.style.backgroundPosition = pos; v.style.objectPosition = `${(fv.x * 100).toFixed(0)}% ${(fv.y * 100).toFixed(0)}%`;
  v.classList.remove("on");
  if (e.video) v.src = e.video; else { v.removeAttribute("src"); v.load(); }
  if (tab === "live" && !document.hidden) v.play().catch(() => {});
  nw.classList.add("show"); old.classList.remove("show");
  setTimeout(() => {
    if (old.classList.contains("show")) return;
    const ov = old.querySelector("video");
    ov.pause(); ov.classList.remove("on"); ov.removeAttribute("src"); ov.load();
  }, 2100);
}
function resumeMedia(){
  const live = tab === "live" && !document.hidden, over = tab === "overview" && !document.hidden;
  layers.forEach(l => { const v = l.querySelector("video"); if (!l.classList.contains("show") || !v.getAttribute("src")) return; over ? v.play().catch(() => {}) : v.pause(); });
  document.querySelectorAll("#view-live .sl-art video").forEach(v => live ? v.play().catch(() => {}) : v.pause());
  const bv = liveBgLayers[liveBgFront].querySelector("video");
  if (bv.getAttribute("src")) live ? bv.play().catch(() => {}) : bv.pause();
}
document.addEventListener("visibilitychange", resumeMedia);
function bump(el, cls){
  if (!el) return;
  el.classList.remove(cls || "bump"); void el.offsetWidth; el.classList.add(cls || "bump");
}

// ---- squad + splash-art ----
let squad = [], artIdx = -1, artTimer = null, artLoaded = {}, artTries = 0, artRotate = 12;
function buildSquad(s){
  squad = s.lists.squad || []; artRotate = s.art_rotate || 12;
  VIDEOS = s.videos !== false;
  showRotate = s.showcase_rotate || 20;
  $("art").innerHTML = squad.map((c, i) => `<div class="sp" id="sp-${i}" style="background-position:center ${c.y}%"></div>`).join("");
  layers.forEach(l => $("art").appendChild(l));
}
function loadArt(){
  // splash-art komt uit je eigen League-client; lukt pas als die verbonden is
  squad.forEach((c, i) => {
    if (artLoaded[i]) return;
    const im = new Image();
    im.onload = () => { artLoaded[i] = true; $("sp-" + i).style.backgroundImage = `url(${im.src})`; if (i === artIdx && !showMode) showArt(i); squadFace(i, im); };
    im.src = "/splash/" + c.id + "?t=" + artTries + "&v=" + AV;
  });
  artTries++;
}
// vaste champions in de banner (als er geen geanimeerde art is): ook daar het gezicht in beeld
const SQUAD_E = {};
async function squadFace(i, im){
  const c = squad[i];
  if (!c) return;
  let e = SQUAD_E[i];
  if (!e) {
    const a = await champArt(c.id);
    const b = a.base;
    e = SQUAD_E[i] = {id: b ? b.id : c.id * 1000, still: im.src, tile: b ? b.tile : "", focus: b ? b.focus : null,
                      ar: im.naturalWidth / im.naturalHeight};
    await ensureFocus(e);
  }
  squadFit(i);
}
function squadFit(i){
  const sp = $("sp-" + i), e = SQUAD_E[i];
  if (!sp || !e || !sp.clientWidth) return;
  const hero = $("hero");
  const at = {x: freeX(sp, [hero.querySelector(".phase"), hero.querySelector(".phase-sub"), hero.querySelector(".eyebrow"), hero.querySelector(".stats"), $("art-name")], 0.62), y: FACE_AT.y};
  const r = frameRect(sp.clientWidth, sp.clientHeight, e.ar || 16 / 9, e.focus || FACE_DEFAULT, at, 1.4, OV_VIS);
  sp.style.backgroundSize = `${r.rw.toFixed(0)}px ${r.rh.toFixed(0)}px`;
  sp.style.backgroundPosition = `${r.L.toFixed(0)}px ${r.T.toFixed(0)}px`;
  sp.style.backgroundRepeat = "no-repeat";
  const W = sp.clientWidth, a = Math.max(0, r.L), b = Math.min(W, r.L + r.rw), w = b - a;
  sp.style.webkitMaskImage = sp.style.maskImage = r.panel
    ? `linear-gradient(90deg, transparent ${a.toFixed(0)}px, #000 ${(a + w * 0.34).toFixed(0)}px${r.r ? `, #000 ${(b - w * 0.3).toFixed(0)}px, transparent ${b.toFixed(0)}px` : ""})` : "";
  sp.style.transformOrigin = `${(r.L + (e.focus || FACE_DEFAULT).x * r.rw).toFixed(0)}px ${(r.T + (e.focus || FACE_DEFAULT).y * r.rh).toFixed(0)}px`;
}
addEventListener("resize", () => Object.keys(SQUAD_E).forEach(i => squadFit(+i)));
function showArt(i, manual){
  if (!squad.length || showMode) return;
  artIdx = i;
  squad.forEach((c, j) => {
    const sp = $("sp-" + j); if (sp) sp.classList.toggle("show", j === i && !!artLoaded[j]);
  });
  $("art-name").textContent = artLoaded[i] ? squad[i].name : "";
  clearTimeout(artTimer);
  artTimer = setTimeout(nextArt, (manual ? 2 : 1) * artRotate * 1000);
}
function nextArt(){
  if (showMode) return;
  const loaded = squad.map((c, i) => i).filter(i => artLoaded[i]);
  if (!loaded.length) { artTimer = setTimeout(nextArt, 3000); return; }
  const pos = loaded.indexOf(artIdx);
  showArt(loaded[(pos + 1) % loaded.length]);
}

// ---- Overzicht: autopilot-tegels ----
const OV_ICONS = {
  accept: `<svg viewBox="0 0 20 20"><circle cx="10" cy="10" r="7.5"/><path d="M6.3 10.2l2.5 2.5 5-5.2"/></svg>`,
  ban: `<svg viewBox="0 0 20 20"><circle cx="10" cy="10" r="7.5"/><path d="M4.8 4.8l10.4 10.4"/></svg>`,
  pick: `<svg viewBox="0 0 20 20"><circle cx="10" cy="10" r="7.5"/><circle cx="10" cy="10" r="3"/><path d="M10 1v4M10 15v4M1 10h4M15 10h4"/></svg>`,
  runes: `<svg viewBox="0 0 20 20"><path d="M10 1.8l6.5 8.2-6.5 8.2-6.5-8.2z"/><path d="M10 6l3.2 4-3.2 4-3.2-4z"/></svg>`,
  build: `<svg viewBox="0 0 20 20"><path d="M4 7h12l-1.2 10H5.2z"/><path d="M7 7V5.5a3 3 0 016 0V7"/></svg>`,
  notify: `<svg viewBox="0 0 20 20"><path d="M5 14V9a5 5 0 0110 0v5l1.5 1.5h-13z"/><path d="M8.3 17.5a1.8 1.8 0 003.4 0"/></svg>`};
const ROLE_SVG = {
  TOP: `<path d="M3 3h13l-4 4H7v5l-4 4z"/><rect x="10" y="10" width="7" height="7" opacity=".3"/>`,
  JUNGLE: `<path d="M10 2.5c-1.5 3.5-5.5 5.6-5.5 9.3A5.5 5.5 0 0010 17.5a5.5 5.5 0 005.5-5.7c0-3.7-4-5.8-5.5-9.3z"/>`,
  MIDDLE: `<path d="M3 13.5L13.5 3H17v3.5L6.5 17H3z"/><path d="M3 3h6L3 9zM17 17h-6l6-6z" opacity=".3"/>`,
  BOTTOM: `<path d="M17 17H4l4-4h5V8l4-4z"/><rect x="3" y="3" width="7" height="7" opacity=".3"/>`,
  UTILITY: `<path d="M10 3l2 4.5 4.5.6-3.3 3.1.8 4.6L10 13.6l-4 2.2.8-4.6L3.5 8.1 8 7.5z"/>`,
  FILL: `<path d="M3 3h6v6H3zM11 3h6v6h-6zM3 11h6v6H3zM11 11h6v6h-6z"/>`};
const roleIcon = r => `<svg class="rl-ic" viewBox="0 0 20 20">${ROLE_SVG[r] || ROLE_SVG.FILL}</svg>`;
const ROLE_FULL = {TOP: "Top", JUNGLE: "Jungle", MIDDLE: "Mid", BOTTOM: "Bot", UTILITY: "Support", FILL: "Fill"};
const OV_TILES = [["accept", "Auto-accept"], ["ban", "Auto-ban"], ["pick", "Auto-pick"], ["runes", "Auto-runes"], ["build", "Build & spells"], ["notify", "Discord"]];
let ovRole = "", ovLast = null;
function build(s){
  lists = s.lists;
  buildSquad(s);
  const body = {
    accept: `<div class="tl-big"><b id="acc-count">0</b><small>${esc(T("matches geaccepteerd"))}</small></div>`,
    ban: `<div class="tl-champs" id="ban-champs"></div><div class="tl-seg" id="ban-src"></div>`,
    pick: `<div class="tl-champs" id="pick-champs"></div><div class="tl-seg" id="pick-mode"></div><div class="tl-note" id="pick-note"></div>`,
    runes: `<div class="vs" id="runes-vs"><div class="desc">${esc(T("Kiest runes per matchup, zodra je tegenstander bekend is."))}</div></div><div class="tl-seg" id="learn-seg"></div>`,
    build: `<div class="tl-spells" id="pick-spells"></div><div class="tl-note">${esc(T("OP.GG-build als item set in de winkel"))}</div>`,
    notify: `<div class="nt-state" id="nt-state"></div><div class="nt-chips" id="nt-chips"></div>`};
  $("cards").innerHTML = OV_TILES.map(([k, t], i) => `<section class="tile${k === "notify" ? " nt-card" : ""}" id="card-${k}" style="--d:${i * 60}ms">
      <div class="tl-h"><span class="tl-ic">${OV_ICONS[k]}</span><span class="tl-t">${esc(T(t))}</span>
        <span class="toggle" id="tg-${k}" onclick="${k === "notify" ? "toggleNotifyCard()" : k === "build" ? "toggleBuild()" : `toggle('${k}')`}"></span></div>
      <div class="tl-b">${body[k]}</div></section>`).join("");
  $("ov-roles").innerHTML = ["TOP", "JUNGLE", "MIDDLE", "BOTTOM", "UTILITY"].map(r =>
    `<button data-r="${r}" onclick="setOvRole('${r}')" title="${ROLE_FULL[r]}">${roleIcon(r)}</button>`).join("");
  built = true;
}
function setOvRole(r){ ovRole = r; ovLast = null; if (lastStateOv) renderPilot(lastStateOv); }
async function quickSet(key, value){
  if (IS_OBS) return;
  try { await fetch("/api/quick", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"}, body: JSON.stringify({key, value})}); } catch (e) {}
  ovLast = null; CFG = null;
}
function toggleBuild(){ if (IS_OBS || !lastStateOv) return; const on = !lastStateOv.items_on; lastStateOv.items_on = on; $("tg-build").classList.toggle("on", on); $("card-build").classList.toggle("off", !on); quickSet("items", on); }
let lastStateOv = null;
const tcHtml = (c, i) => `<span class="tc${c.p ? " p" : ""}" data-id="${c.id}" title="${esc(c.name)}">${chImg(c.id)}<i>${i + 1}</i></span>`;
function renderPilot(s){
  const role = ovRole || (s.cs && s.role) || (s.queue_roles && s.queue_roles[0] !== "FILL" ? s.queue_roles[0] : "") || "MIDDLE";
  const sp = [(s.lists.role_spells || {})[role], s.lists.spell_icons, (s.lists.spell_custom || {})[role]];
  const key = JSON.stringify([role, s.lists.ban_by_role[role], s.lists.pick_by_role[role], sp, s.ban_source, s.learn_mode, s.items_on, s.pick_mode, LANG]);
  if (key === ovLast) return;
  ovLast = key;
  document.querySelectorAll("#ov-roles button").forEach(b => b.classList.toggle("on", b.dataset.r === role));
  $("ov-role-sub").textContent = TF("wat Fritz doet als {p0}", ROLE_FULL[role]);
  morph($("ban-champs"), (s.lists.ban_by_role[role] || []).slice(0, 4).map(tcHtml).join("") || `<span class="desc">${esc(T("Lege banlijst"))}</span>`);
  morph($("pick-champs"), (s.lists.pick_by_role[role] || []).slice(0, 4).map(tcHtml).join("") || `<span class="desc">${esc(T("Lege picklijst"))}</span>`);
  morph($("ban-src"), [["list", "Banlijst"], ["personal", "Persoonlijk"]].map(([k, l]) =>
    `<button class="${(s.ban_source || "list") === k ? "on" : ""}" onclick="quickSet('ban_source', '${k}')">${esc(T(l))}</button>`).join(""));
  morph($("learn-seg"), `<span>${esc(T("Leren"))}</span>` + [["off", "Uit"], ["suggest", "Tips"], ["auto", "Auto"]].map(([k, l]) =>
    `<button class="${s.learn_mode === k ? "on" : ""}" onclick="quickSet('learn', '${k}')">${esc(T(l))}</button>`).join(""));
  const pm = (s.pick_mode || {})[role] || "smart";
  morph($("pick-mode"), [["smart", "Slim"], ["order", "Vaste volgorde"]].map(([k, l]) =>
    `<button class="${pm === k ? "on" : ""}" onclick="quickSet('pick_mode', {${role}: '${k}'})" title="${esc(T(k === "smart"
      ? "Fritz kiest uit je picklijst wie het best past bij je team en de tegenstanders"
      : "Altijd de eerste uit je picklijst die beschikbaar is"))}">${esc(T(l))}</button>`).join(""));
  $("pick-note").textContent = TF("hovert na {p0} s · lockt bij < {p1} s", s.settings.pick_delay, s.settings.lock_at);
  morph($("pick-spells"), ovSpellsHtml(s, role));
  $("tg-build").classList.toggle("on", !!s.items_on);
  $("card-build").classList.toggle("off", !s.items_on);
}
// ---- Overzicht: summoner spells per rol, klik op D of F om te kiezen ----
const SPELL_ORDER = [4, 12, 14, 7, 3, 6, 21, 1, 11];
function spellIco(s, id){
  const ic = (s.lists.spell_icons || {})[id], nm = ((META && META.spells) || {})[id] || SPELL_FALLBACK[id] || "?";
  return ic ? `<img src="/asset?p=${encodeURIComponent(ic)}" alt="">` : `<span class="sp-ph">${esc(nm.charAt(0))}</span>`;
}
const SPELL_FALLBACK = {4: "Flash", 12: "Teleport", 11: "Smite", 14: "Ignite", 7: "Heal", 3: "Exhaust", 6: "Ghost", 21: "Barrier", 1: "Cleanse"};
const spellName = id => ((META && META.spells) || {})[id] || SPELL_FALLBACK[id] || String(id);
function ovSpellsHtml(s, role){
  const cur = (s.lists.role_spells || {})[role];
  if (!cur) return "";
  const own = (s.lists.spell_custom || {})[role] || [];
  return cur.map((id, i) => `<button class="sp-i sp-btn" data-key="${i ? "f" : "d"}" onclick="spPop(event, '${role}', ${i})"
      title="${esc(T("Klik om een andere spell te kiezen"))}">${spellIco(s, id)}<b>${i ? "F" : "D"}</b><small>${esc(spellName(id))}</small></button>`).join("")
    + (own.length ? `<span class="sp-own" title="${esc(TF("eigen: {p0}", own.join(", ")) + " · " + T("Deze champions hebben eigen spells (Instellingen > Champions). Daar verandert dit niets aan."))}">✦${own.length}</span>` : "");
}
let spPopEl = null;
function spClose(){ if (spPopEl) { spPopEl.remove(); spPopEl = null; } }
function spPop(ev, role, idx){
  ev.stopPropagation();
  if (IS_OBS || !lastStateOv) return;
  const again = spPopEl && spPopEl.dataset.k === role + idx;
  spClose();
  if (again) return;
  const s = lastStateOv, cur = (s.lists.role_spells || {})[role] || [4, 12];
  const el = document.createElement("div");
  el.className = "sp-pop"; el.dataset.k = role + idx;
  el.innerHTML = `<div class="sp-pop-h">${esc(TF("{p0}-toets als {p1}", idx ? "F" : "D", ROLE_FULL[role]))}</div><div class="sp-grid${role === "JUNGLE" ? "" : " n8"}">${SPELL_ORDER.filter(id => id !== SMITE || role === "JUNGLE").map(id => {
      const on = cur[idx] === id, other = cur[1 - idx] === id;
      return `<button class="${on ? "on" : ""}" onclick="spChoose('${role}', ${idx}, ${id})" title="${esc(other ? T("Staat nu op de andere toets: Fritz wisselt ze om") : "")}">
        ${spellIco(s, id)}<span>${esc(spellName(id))}</span>${other ? `<i>⇄</i>` : ""}</button>`; }).join("")}</div>
    <div class="sp-pop-n">${esc(role === "JUNGLE" ? T("In de jungle staat Smite altijd op D of F.") : T("Geldt voor alle champions in deze rol, behalve die met eigen spells."))}</div>`;
  document.body.appendChild(el);
  const r = ev.currentTarget.getBoundingClientRect(), k = STAGE.k || 1;
  const w = 300 * k, h = el.offsetHeight * k;
  el.style.left = Math.round(Math.min(innerWidth - w - 8, Math.max(8, r.left))) + "px";
  el.style.top = Math.round(r.bottom + 6 + h > innerHeight - 8 ? Math.max(8, r.top - 6 - h) : r.bottom + 6) + "px";
  requestAnimationFrame(() => el.classList.add("on"));
  spPopEl = el;
}
function spChoose(role, idx, id){
  const s = lastStateOv, cur = ((s.lists.role_spells || {})[role] || [4, 12]).slice();
  const old = cur[idx];
  if (cur[1 - idx] === id) cur[1 - idx] = old;            // stond al op de andere toets: omwisselen
  cur[idx] = id;
  if (role === "JUNGLE" && !cur.includes(SMITE)) cur[1 - idx] = SMITE;   // Smite blijft in de jungle
  s.lists.role_spells = Object.assign({}, s.lists.role_spells, {[role]: cur});
  spClose(); ovLast = null; renderPilot(s);
  quickSet("spells", {role, d: cur[0], f: cur[1]});
}
addEventListener("click", e => { if (spPopEl && !spPopEl.contains(e.target)) spClose(); });
addEventListener("keydown", e => { if (e.key === "Escape") spClose(); });
addEventListener("resize", spClose);
// ---- Overzicht: Vandaag ----
let todayKey = null;
function sparkPath(pts, w, h){
  if (pts.length < 2) return "";
  const lo = Math.min(...pts), hi = Math.max(...pts), span = Math.max(8, hi - lo);
  return pts.map((v, i) => `${i ? "L" : "M"}${(i / (pts.length - 1) * w).toFixed(1)},${(h - 3 - (v - lo) / span * (h - 6)).toFixed(1)}`).join(" ");
}
function renderToday(s){
  const ses = s.session;
  const key = JSON.stringify([ses && [ses.wins, ses.losses, ses.lp_delta, ses.results, ses.time, ses.streak, ses.lp_pts, ses.rank, ses.season, ses.champions], LANG]);
  if (key === todayKey) return;
  const first = todayKey === null;
  todayKey = key;
  const head = `<div class="ov-h"><span class="ov-t">${esc(T("Vandaag"))}</span><span class="ov-sub notr">${esc(ses && ses.rank || "")}</span></div>`;
  if (!ses || !(ses.wins + ses.losses)) {
    morph($("ov-today"), `<div class="ov-h"><span class="ov-t">${esc(T("Vandaag"))}</span></div><div class="td-empty">
      ${ses && ses.rank ? `<div class="td-rank notr">${esc(ses.rank)}</div>` : ""}
      ${ses && ses.season ? `<div class="td-season">${esc(TF("Dit seizoen: {p0}", ses.season))}</div>` : ""}
      <b>${esc(T("Nog geen games vandaag"))}</b><span>${esc(T("Start een game: Fritz houdt hier je W-L, LP, reeks en speeltijd bij."))}</span></div>`);
    return;
  }
  const n = ses.wins + ses.losses, wr = Math.round(100 * ses.wins / n);
  const lp = ses.lp_delta, pts = ses.lp_pts || [];
  const path = sparkPath(pts, 150, 44);
  const best = (ses.champions || []).slice().sort((a, b) => (b.wins - b.games / 2) - (a.wins - a.games / 2))[0];
  const st = ses.streak || 0;
  const hrs = Math.floor((ses.time || 0) / 3600), mins = Math.round(((ses.time || 0) % 3600) / 60);
  morph($("ov-today"), head + `
    <div class="td-top">
      <div class="td-wl"><b><span class="st-w">${ses.wins}</span><i>-</i><span class="st-l">${ses.losses}</span></b><small>${esc(TF("{p0}% gewonnen", wr))}</small></div>
      <div class="td-lp ${lp == null ? "" : lp >= 0 ? "up" : "down"}"><b>${lp == null ? "–" : (lp > 0 ? "+" : lp < 0 ? "−" : "") + Math.abs(lp)}<small> LP</small></b>
        ${path ? `<svg viewBox="0 0 150 44" preserveAspectRatio="none"><path class="ln" d="${path}"/><path class="ar" d="${path} L150,44 L0,44 Z"/></svg>` : ""}</div>
    </div>
    <div class="td-res">${(ses.results || []).map((r, i) => `<span class="${r.win ? "w" : "l"}" style="--d:${i * 50}ms" title="${esc(T(r.win ? "Winst" : "Verlies"))}">${chImg(r.champ)}</span>`).join("")}</div>
    <div class="td-champs">${(ses.champions || []).slice(0, 3).map(c => {
      const kda = ((c.k + c.a) / Math.max(1, c.d)).toFixed(1), w = Math.round(100 * c.wins / c.games);
      return `<div class="td-ch">${chImg(c.champ)}<span class="notr">${esc(c.name)}</span><em><i style="--w:${w}%"></i></em>
        <b class="${w >= 50 ? "st-w" : "st-l"}">${c.wins}-${c.games - c.wins}</b><small>${kda} KDA</small></div>`; }).join("")}</div>
    <div class="td-kpis">
      <div><small>${esc(T("Speeltijd"))}</small><b>${hrs ? hrs + "u " : ""}${mins}m</b></div>
      <div><small>${esc(T("Reeks"))}</small><b class="${st > 0 ? "st-w" : st < 0 ? "st-l" : ""}">${st ? Math.abs(st) + (st > 0 ? " W" : " L") : "–"}</b></div>
      <div class="td-best"><small>${esc(T("Beste champion"))}</small>${best ? `<b>${chImg(best.champ)}<span class="notr">${esc(best.name)}</span> <em>${best.wins}-${best.games - best.wins}</em></b>` : "<b>–</b>"}</div>
    </div>`);
  if (first) $("ov-today").classList.add("in");
}
// ---- Overzicht: hoofdbanner per fase ----
let heroKey = null, qBusy = false, qMsg = "", qMsgAt = 0, rolePick = null;
function ring(frac, inner, cls){
  const R = 46, C = 2 * Math.PI * R;
  return `<div class="ov-ring ${cls || ""}"><svg viewBox="0 0 104 104"><circle class="bg" cx="52" cy="52" r="${R}"/>
    <circle class="fg" cx="52" cy="52" r="${R}" style="stroke-dasharray:${C.toFixed(1)}; stroke-dashoffset:${(C * (1 - Math.max(0, Math.min(1, frac)))).toFixed(1)}"/></svg>
    <div class="ov-rv">${inner}</div></div>`;
}
function roleBtn(i, r){
  return `<button class="ov-rb" onclick="openRolePick(${i}, event)" title="${esc(T(i ? "Tweede rol" : "Eerste rol"))}">${roleIcon(r)}<span>${esc(ROLE_FULL[r])}</span><small>${i ? "2" : "1"}</small></button>`;
}
function openRolePick(i, ev){
  ev.stopPropagation();
  rolePick = rolePick === i ? null : i;
  heroKey = null;
  if (lastStateOv) renderOvHero(lastStateOv);
}
document.addEventListener("click", () => { if (rolePick !== null) { rolePick = null; heroKey = null; if (lastStateOv) renderOvHero(lastStateOv); } });
async function setQueueRole(i, r){
  if (IS_OBS) return;
  const roles = (lastStateOv.queue_roles || ["MIDDLE", "TOP"]).slice();
  roles[i] = r;
  if (roles[0] === roles[1] && r !== "FILL") roles[1 - i] = "FILL";
  lastStateOv.queue_roles = roles; rolePick = null; heroKey = null;
  renderOvHero(lastStateOv);
  try { await fetch("/api/queue", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"}, body: JSON.stringify({action: "roles", roles})}); } catch (e) {}
}
async function queueDo(action){
  if (IS_OBS || qBusy) return;
  qBusy = true; heroKey = null; if (lastStateOv) renderOvHero(lastStateOv);
  try {
    const r = await fetch("/api/queue", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"},
      body: JSON.stringify({action, roles: lastStateOv && lastStateOv.queue_roles})});
    const d = await r.json();
    qMsg = d.ok ? "" : (d.msg || T("Dat lukte niet.")); qMsgAt = Date.now();
  } catch (e) { qMsg = T("Dat lukte niet."); qMsgAt = Date.now(); }
  qBusy = false; heroKey = null;
}
function renderOvHero(s){
  const ph = s.connected ? s.phase : "offline";
  const post = ph !== "ChampSelect" && panelMode(s) === "post";
  const mode = !s.connected ? "offline" : post ? "post" : ["None", "Lobby"].includes(ph) || !ph ? "idle"
    : ph === "Matchmaking" ? "queue" : ph === "ReadyCheck" ? "ready" : ph === "ChampSelect" ? "cs"
    : ["GameStart", "InProgress", "Reconnect"].includes(ph) ? "game" : "other";
  const roles = s.queue_roles || ["MIDDLE", "TOP"];
  const lob = s.lobby;
  const msg = qMsg && Date.now() - qMsgAt < 8000 ? qMsg : "";
  let act = "", right = "", eye = T("Status");
  if (mode === "idle") {
    eye = lob && lob.queue_name ? lob.queue_name : T("Fritz staat paraat");
    const other = lob && lob.queue && lob.queue !== 420;
    act = `<div class="ov-q">${roleBtn(0, roles[0])}${roleBtn(1, roles[1])}
        <button class="ov-go${qBusy ? " busy" : ""}" onclick="queueDo('start')"${qBusy ? " disabled" : ""}><span class="pl">▶</span>
          <span><b>${esc(T(other ? "Naar Ranked Solo/Duo" : lob && lob.queue === 420 ? "Zoeken starten" : "Ranked Solo/Duo zoeken"))}</b>
          <small>${esc(other && lob.members > 1 ? T("je zit in een lobby met anderen") : T("lobby, rollen en zoeken in één klik"))}</small></span></button></div>
      ${msg ? `<div class="ov-msg">${esc(msg)}</div>` : ""}`;
  } else if (mode === "queue") {
    const q = s.queue || {time: 0, est: 0};
    eye = lob && lob.queue_name || T("Matchmaking");
    right = ring(q.est ? q.time / q.est : (q.time % 60) / 60, `<b>${fmt(q.time)}</b><small>${q.est ? esc(TF("verwacht {p0}", fmt(q.est))) : esc(T("zoeken"))}</small>`, "q");
    act = `<div class="ov-q">${lob && lob.pos1 ? `<span class="ov-rc">${roleIcon(lob.pos1)}${esc(ROLE_FULL[lob.pos1] || "")}</span>` : ""}${lob && lob.pos2 ? `<span class="ov-rc">${roleIcon(lob.pos2)}${esc(ROLE_FULL[lob.pos2] || "")}</span>` : ""}
      <button class="ov-ghost" onclick="queueDo('stop')">${esc(T("Stop met zoeken"))}</button></div>`;
  } else if (mode === "ready") {
    const rc = (s.queue && s.queue.rc) || {timer: 0, response: ""};
    const left = Math.max(0, 10 - rc.timer);
    eye = T("Ready check");
    right = ring(left / 10, `<b>${Math.ceil(left)}</b><small>${esc(T("seconden"))}</small>`, "rdy");
    act = rc.response === "Accepted" ? `<span class="ov-ok">✔ ${esc(T("Geaccepteerd, wachten op de rest..."))}</span>`
      : s.features.accept ? ""
      : `<div class="ov-q"><button class="ov-go" onclick="queueDo('accept')"><span class="pl">✔</span><span><b>${esc(T("Accepteren"))}</b></span></button>
          <button class="ov-ghost" onclick="queueDo('decline')">${esc(T("Weigeren"))}</button></div>`;
  } else if (mode === "cs") {
    const me = ((s.cs && s.cs.mine) || []).find(p => p.me) || {};
    const lane = s.intel && (s.intel.lanes || []).find(l => l.me);
    const pr = s.intel && s.intel.pred;
    eye = s.role ? TF("Jouw rol: {p0}", ROLE_FULL[s.role] || s.role) : T("Ranked Solo/Duo");
    right = `<div class="ov-vs">${me.champ ? chImg(me.champ) : `<i class="in-q">?</i>`}<em>vs</em>${lane && lane.enemy ? chImg(lane.enemy) : `<i class="in-q">?</i>`}
      ${pr ? `<div class="ov-wc"><b>${Math.round(pr.p * 100)}%</b><small>${esc(T("winkans"))}</small></div>` : ""}</div>`;
    act = `<button class="ov-ghost" onclick="setTab('live')">${esc(T("Bekijk Live"))} →</button>`;
  } else if (mode === "game") {
    const me = s.live && [...(s.live.mine || []), ...(s.live.theirs || [])].find(p => p.me);
    eye = "Summoner's Rift";
    if (me) right = `<div class="ov-vs">${chImg(me.champ)}<div class="ov-wc"><b class="notr">${me.k}/${me.d}/${me.a}</b><small>${me.cs} CS · lvl ${me.level}</small></div></div>`;
    act = `<button class="ov-ghost" onclick="setTab('live')">${esc(T("Bekijk Live"))} →</button>`;
  } else if (mode === "post") {
    const r = s.report;
    eye = T("Na de game");
    if (r) right = `<div class="ov-res ${r.win ? "w" : "l"}"><b>${esc(T(r.win ? "Winst" : "Verlies"))}</b>${r.lp != null ? `<small>${r.lp >= 0 ? "+" : "−"}${Math.abs(r.lp)} LP</small>` : ""}</div>`;
    act = `<button class="ov-ghost" onclick="setTab('live')">${esc(T("Rapportkaart bekijken"))} →</button>`;
  }
  // rollenmenu: los van de banner (die knipt alles af wat erbuiten valt)
  const menu = mode === "idle" && rolePick !== null ? `<div class="ov-rmenu" onclick="event.stopPropagation()">${QUEUE_ROLES_JS.map(r =>
      `<button class="${roles[rolePick] === r ? "on" : ""}" onclick="setQueueRole(${rolePick}, '${r}')">${roleIcon(r)}<span>${esc(ROLE_FULL[r])}</span></button>`).join("")}</div>` : "";
  const key = JSON.stringify([mode, act, right, eye, menu]);
  if (key === heroKey) return;
  heroKey = key;
  morph($("ov-menu"), menu);
  if (menu) {
    const btn = document.querySelectorAll(".ov-rb")[rolePick], view = $("view-overview");
    if (btn) {
      const k = (STAGE && STAGE.k) || 1, b = btn.getBoundingClientRect(), v = view.getBoundingClientRect();
      $("ov-menu").style.left = ((b.left - v.left) / k) + "px";
      $("ov-menu").style.top = ((b.bottom - v.top) / k + 6) + "px";
    }
  }
  $("ov-eye").textContent = eye;
  morph($("ov-act"), act);
  morph($("ov-r"), right);
  $("hero").dataset.mode = mode;
}
const QUEUE_ROLES_JS = ["TOP", "JUNGLE", "MIDDLE", "BOTTOM", "UTILITY", "FILL"];
function toggleLog(){
  const open = !$("ov-log").classList.contains("open");
  $("ov-log").classList.toggle("open", open);
  $("ov-logx-t").textContent = T(open ? "Inklappen" : "Uitklappen");
  if (open) requestAnimationFrame(logToBottom);
}

let lastSes = null, runesShown = false, runesKey = null, shownRole = null, lastAcc = null, lastTitle = null;
const lastCardHtml = {};
const ROLE_NL = {TOP: "top", JUNGLE: "jungle", MIDDLE: "mid", BOTTOM: "bot", UTILITY: "support"};
function storeWarn(st){
  const el = $("store-warn"); if (!el) return;
  if (!st || IS_OBS) { el.style.display = "none"; return; }
  const html = st.msg === "temp"
    ? `<b>${esc(T("Je instellingen worden niet bewaard."))}</b> ${esc(T("Fritz draait vanuit een tijdelijke map (waarschijnlijk rechtstreeks uit de zip). Pak de zip eerst helemaal uit (rechtsklik > Alles uitpakken) naar een vaste map, bijvoorbeeld C:\\AutoAccept, en start Fritz daar."))}`
    : `<b>${esc(T("Fritz kan je instellingen niet opslaan."))}</b> ${esc(T("Geen schrijfrechten in deze map. Zet de Fritz-map op een plek waar je zelf bestanden mag aanpassen, bijvoorbeeld C:\\AutoAccept, en start Fritz daar."))}`;
  el.innerHTML = html + ` <code class="notr">${esc(st.path)}</code>`;
  el.style.display = "block";
}
function update(s){
  lastStateOv = s;
  storeWarn(s.store);
  lists = s.lists;
  renderPilot(s);
  // verbinding
  if (VIDEOS && !REDUCED && !showMode && Date.now() - showTry > 5000) loadShowcase();
  $("pill").classList.toggle("on", s.connected);
  retryIcons();
  if (squad.length && Object.keys(artLoaded).length < squad.length && artTries < 12
      && (artTries === 0 || Date.now() - (window._artAt || 0) > (s.connected ? 5000 : 15000))) { window._artAt = Date.now(); loadArt(); }
  $("pill-text").innerHTML = s.connected ? `<b>Verbonden met League</b>` : `Wachten op League-client`;

  // fase
  let [title, sub] = s.connected ? (PHASES[s.phase] || [s.phase || "Verbonden", ""]) : ["Wachten op client", s.conn_msg];
  if (s.connected && s.phase === "Matchmaking" && s.queue)
    sub = `Al ${fmt(s.queue.time)} in de queue` + (s.queue.est ? ` · verwacht ${fmt(s.queue.est)}` : "");
  if (s.connected && s.phase === "ReadyCheck")
    sub = s.features.accept ? "Wordt automatisch geaccepteerd..." : "Auto-accept staat uit, klik zelf op accepteren!";
  if (s.connected && s.phase === "ChampSelect") {
    const latest = ["ban", "pick", "runes"].map(k => s.cards[k]).filter(c => c.text).sort((a, b) => b.t - a.t)[0];
    sub = latest ? latest.text : "Ik hou ban, pick en runes in de gaten.";
  }
  if (title !== lastTitle) { if (lastTitle !== null) bump($("phase"), "swap-in"); lastTitle = title; }
  $("phase").textContent = title;
  $("phase-sub").textContent = sub || "";
  $("hero").classList.toggle("alert", s.connected && s.phase === "ReadyCheck");

  // vandaag + hoofdbanner
  renderToday(s);
  renderOvHero(s);
  $("acc-count").textContent = s.accepted;
  if (lastAcc !== null && s.accepted > lastAcc) bump($("acc-count"), "pop");
  lastAcc = s.accepted;

  // kaarten
  for (const c of CARDS) {
    const on = !!s.features[c.k];
    $("tg-" + c.k).classList.toggle("on", on);
    $("card-" + c.k).classList.toggle("off", !on);
    const card = s.cards[c.k];
    if (c.k === "runes" && s.runes) continue;
    if (card && card.text) {
      // de melding zelf staat in het logboek; de tegel licht alleen even op als er iets gebeurt
      const h = `${card.kind}|${card.text}`;
      if (lastCardHtml[c.k] !== h) {
        const first = lastCardHtml[c.k] === undefined;
        lastCardHtml[c.k] = h;
        if (!first) bump($("card-" + c.k));
      }
    }
  }
  for (const [k, champ] of [["ban", s.ban_champ], ["pick", s.pick_champ]])
    document.querySelectorAll(`#card-${k} .tc`).forEach(el => el.classList.toggle("done", Number(el.dataset.id) === champ));

  // runes
  const r = s.runes, key = r ? JSON.stringify(r) : null;
  if (key !== runesKey) {
    runesKey = key;
    $("runes-vs").innerHTML = r
      ? `${chImg(r.vs)}<div><div class="name">vs <span class="notr">${esc(r.vs_name)}</span></div><div class="type">${esc(r.type)} · ${esc(r.role)}</div></div>`
      : `<div class="desc">${esc(T("Kiest runes per matchup, zodra je tegenstander bekend is."))}</div>`;
    if (r && r.perks && runesShown) bump($("card-runes"));
    runesShown = true;

  }

  // logboek
  if (s.connected && !champRe && Date.now() - champTry > 8000) { champTry = Date.now(); loadChamps(); }
  if (s.logs.length) {
    const box = $("log"), atBottom = box.scrollHeight - box.scrollTop - box.clientHeight < 40;
    for (const l of s.logs) {
      box.insertAdjacentHTML("beforeend", logRow(l, false));
      since = l.id;
      if (isImportant(l)) { recent.push(l); recent = recent.slice(-2); }
    }
    while (box.children.length > 500) box.removeChild(box.firstChild);
    if (atBottom) box.scrollTop = box.scrollHeight;
    else $("newmsg").style.display = "block";
  }
  $("log-info").textContent = s.connected && s.port ? `client-poort ${s.port}` : "";
  renderReport(s);
  updateAccent(s);
  renderNotifyCard(s.notify);
}
let ntKey = null, ntCur = null;
const NT_EVENTS = [["accept", "Match"], ["action", "Zelf kiezen"], ["report", "Rapport"]];
function renderNotifyCard(n){
  if (!n) return;
  ntCur = n;
  const key = JSON.stringify(n);
  if (key === ntKey) return;
  ntKey = key;
  const on = n.set && n.on;
  $("tg-notify").classList.toggle("on", on);
  $("card-notify").classList.toggle("off", n.set && !n.on);
  $("card-notify").classList.toggle("unset", !n.set);
  $("nt-state").innerHTML = n.set
    ? `<span class="nt-ico">✉</span><span>${esc(T(on ? "Meldingen gaan naar Discord." : "Meldingen staan uit."))}</span>`
    : `<span class="nt-ico">✉</span><span>${esc(T("Nog geen webhook ingesteld."))}</span>`;
  $("nt-chips").innerHTML = n.set
    ? NT_EVENTS.map(([k, l]) => `<button class="nt-chip${n.events[k] ? " on" : ""}"${on ? "" : " disabled"} onclick="toggleNotifyEvent('${k}')">${esc(T(l))}</button>`).join("")
    : `<button class="btn sm" onclick="openNotifySettings()">${esc(T("Instellen"))}</button>`;
  // een mislukte melding blijft wel zichtbaar op de tegel (anders merk je het niet)
  const last = n.last;
  $("card-notify").classList.toggle("bad", !!(last && !last.ok));
  $("card-notify").title = last && !last.ok ? `${T("Laatste melding mislukt:")} ${last.msg}` : "";
}
async function postNotify(body){
  try {
    const r = await fetch("/api/notify", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"}, body: JSON.stringify(body)});
    if (r.ok) { const d = await r.json(); NOTIFY = d; renderNotifyCard(d); }
  } catch (e) {}
}
function toggleNotifyCard(){
  if (IS_OBS || !ntCur) return;
  if (!ntCur.set) return openNotifySettings();
  postNotify({on: !ntCur.on});
}
function toggleNotifyEvent(k){
  if (IS_OBS || !ntCur || !ntCur.set || !ntCur.on) return;
  postNotify({events: Object.assign({}, ntCur.events, {[k]: !ntCur.events[k]})});
}
function openNotifySettings(){
  setPage = "general"; setTab("settings");
  setTimeout(() => { const el = $("nt-url"); if (el) { el.scrollIntoView({block: "center", behavior: "smooth"}); el.focus(); } }, 400);
}

// ---- tabs ----
let tab = "overview", lastPhaseSeen;
const LIVE_PHASES = ["ChampSelect", "GameStart", "InProgress", "Reconnect"];
const TABS = ["overview", "live", "stats", "settings"];
function setTab(t){
  tab = t;
  TABS.forEach(x => { $("view-" + x).classList.toggle("hidden", t !== x); $("tab-" + x).classList.toggle("active", t === x); });
  if (t === "overview") requestAnimationFrame(logToBottom);
  // verborgen tabbladen hebben geen afmetingen: bij openen de art opnieuw goed neerzetten
  requestAnimationFrame(() => {
    if (t === "overview") { layers.forEach(placeLayer); Object.keys(SQUAD_E).forEach(i => squadFit(+i)); }
    if (t === "live") Object.values(SLOT_ART).forEach(slotFit);
    if (t === "stats" && stg) stg.forEach(heroFit);
  });
  if (t === "settings") loadSettings();
  if (t === "stats") { statsFresh = true; heroAt = Date.now(); statsKey = null; loadStats(); }
  heroPlay();
  resumeMedia();
}
function autoTab(s){
  const ph = s.connected ? s.phase : null;
  if (ph !== lastPhaseSeen) {
    // champ select of game begint -> Live; terug in lobby/queue -> Overzicht
    if (LIVE_PHASES.includes(ph)) setTab("live");
    else if ((ph === "Matchmaking" || (["Lobby", "None", null].includes(ph) && panelMode(s) !== "post")) && lastPhaseSeen !== undefined && tab === "live") setTab("overview");
    lastPhaseSeen = ph;
  }
  $("tab-live").classList.toggle("has-live", LIVE_PHASES.includes(ph) || panelMode(s) === "post");
}

// ---- Live-weergave ----
const ROLE_SHORT = {TOP: "TOP", JUNGLE: "JGL", MIDDLE: "MID", BOTTOM: "BOT", UTILITY: "SUP"};
const CS_PHASE = {PLANNING: "Voorkeuze", BAN_PICK: "Bannen & kiezen", FINALIZATION: "Laatste voorbereiding", GAME_STARTING: "Game start"};
let liveKey = null, csDeadline = null, gameBase = null;
function chImg(id){ return id ? `<img src="/icon/${id}?v=${AV}" onerror="fb(this)" onload="this.classList.remove('fail')">` : ""; }
const BAN_AT = {}, SLOT_ART = {}, SLOT_STATE = {}, LOCK_AT = {};
let liveMode = null, enterAt = 0;
function bans(list){
  const now = performance.now();
  return list.map(id => {
    if (id && !(id in BAN_AT)) BAN_AT[id] = now;
    const el = id ? now - BAN_AT[id] : 1e9;
    return `<div class="bn${el < 900 ? " new" : ""}" style="--bd:-${Math.round(el)}ms"><span>?</span>${chImg(id)}</div>`;
  }).join("");
}
// Art per vakje blijft bestaan tussen updates, zodat video's niet steeds opnieuw beginnen.
function slotArt(k, p){
  const sig = p.champ ? `${p.champ}:${p.skin || 0}` : "";
  if (!sig) { delete SLOT_ART[k]; return null; }
  let a = SLOT_ART[k];
  if (a && a.sig === sig) {
    if (!a.e && a.retryAt && Date.now() > a.retryAt) slotLoad(k, a, p);
    return a.el;
  }
  const el = document.createElement("div");
  el._t0 = performance.now() - Math.random() * 30000;     // elk vakje op een ander moment in de beweging
  el.className = "sl-art kb";
  el.setAttribute("data-keep", "");
  const img = new Image();
  img.className = "sl-img"; img.alt = "";
  el.appendChild(img);
  a = SLOT_ART[k] = {sig, el, img, e: null, side: k.startsWith("theirs") ? "theirs" : "mine", retryAt: 0};
  slotLoad(k, a, p);
  return el;
}
// Art van de gekozen skin, met het gezicht in beeld (vakjes zijn heel breed en laag)
const ART_ALL = new Map();
function champArtAll(cid){        // alle officiële skins, ook als 'alleen mijn eigen artwork' aan staat
  if (!ART_ALL.has(cid)) ART_ALL.set(cid, fetch(`/api/champ-art/${cid}?all=1`, {cache: "no-store"}).then(r => r.json())
    .then(d => { if (!d.list || !d.list.length) ART_ALL.delete(cid); return d; }).catch(() => { ART_ALL.delete(cid); return {list: [], base: null}; }));
  return ART_ALL.get(cid);
}
function slotLoad(k, a, p){
  a.retryAt = Date.now() + 5000;
  champArtAll(p.champ).then(art => {
    if (SLOT_ART[k] !== a) return;
    const want = p.skin || p.champ * 1000;
    // gekozen skin, of de skin waar de gekozen chroma bij hoort
    const e = art.list.find(x => !x.own && x.id === want) || art.list.find(x => !x.own && (x.chromas || []).includes(want))
      || art.list.find(x => !x.own && x.id === p.champ * 1000) || art.base;
    if (!e) { a.img.src = `/splash/${p.champ}?skin=${p.skin || 0}&c=1&v=${AV}`; a.img.classList.add("ok"); return; }
    a.e = e; a.retryAt = 0;
    a.img.onload = () => { if (!e.ar) e.ar = a.img.naturalWidth / a.img.naturalHeight; a.img.classList.add("ok"); slotFit(a); ensureFocus(e).then(() => slotFit(a)); };
    a.img.src = e.still;
    a.el.style.setProperty("--bg", `url('${e.still}')`);
    if (e.video && VIDEOS && !REDUCED) {
      addVid(a.el, [e.video]);
      const v = a.el.querySelector("video");
      if (v) v.addEventListener("loadedmetadata", () => { if (v.videoWidth) e.var = v.videoWidth / v.videoHeight; slotFit(a); });
      videoFocusAfter(e).then(() => slotFit(a));
    }
  });
}
// Waar het gezicht komt: in de vrije ruimte naast de tekst. Eén keer per vakje en layout bepalen; anders
// verschuift de art bij elke nieuwe KDA/CS (andere tekstbreedte) een stukje heen en weer.
function slotFit(a, force){
  if (!a || !a.e || !a.el.isConnected) return;
  const node = a.el.parentNode;
  const mode = `${liveMode}|${Math.round(node.getBoundingClientRect().width)}`;
  if (force || a.fitMode !== mode || a.fitX == null) {
    a.fitMode = mode;
    a.fitX = freeX(a.el, [node.querySelector(".sl-info"), node.querySelector(".sl-extra"), node.querySelector(".sl-ch")], a.side === "theirs" ? 0.3 : 0.7);
  }
  fitFace(a.el, [a.img, a.el.querySelector("video")], a.e, {x: a.fitX, y: 0.4}, 1.2, 0.55);
}
addEventListener("resize", () => Object.values(SLOT_ART).forEach(a => slotFit(a, true)));
if (window.ResizeObserver) {
  let roT = null;
  const ro = new ResizeObserver(() => { clearTimeout(roT); roT = setTimeout(() => Object.values(SLOT_ART).forEach(a => slotFit(a)), 60); });
  const obs = () => ["team-mine", "team-theirs"].forEach(id => { const el = document.getElementById(id); if (el) ro.observe(el); });
  if (document.getElementById("team-mine")) obs(); else addEventListener("DOMContentLoaded", obs);
}
function addVid(el, urls){
  const v = document.createElement("video");
  let n = 0;
  v.muted = true; v.playsInline = true; v.autoplay = true; v.loop = urls.length === 1;
  v.src = urls[0];
  v.addEventListener("playing", () => { v.classList.add("on"); el.classList.add("has-vid"); });
  v.addEventListener("ended", () => { n = (n + 1) % urls.length; v.src = urls[n]; v.play().catch(() => {}); });
  v.addEventListener("error", () => { v.remove(); el.classList.remove("has-vid"); });
  el.appendChild(v);
  if (tab === "live") v.play().catch(() => {}); else v.pause();
}
function decorateSlots(side, list, game){
  const now = performance.now();
  document.querySelectorAll(`#team-${side} .slot`).forEach((node, i) => {
    const p = list[i], k = side + i;
    if (!p) return;
    const art = slotArt(k, p);
    // andere skin gekozen (of andere champion): de vorige laag rustig laten wegfaden, anders blijft hij erover liggen
    node.querySelectorAll(":scope > .sl-art").forEach(o => {
      if (o === art || o._gone) return;
      o._gone = true;
      o.classList.add("sl-gone");
      setTimeout(() => o.remove(), 900);
    });
    if (art && art.parentNode !== node) {
      // alleen (opnieuw) in de pagina zetten als hij er nog niet in zit: verplaatsen start de CSS-animatie
      // opnieuw. Door de 'fase' mee te geven loopt de beweging gewoon door waar hij was (geen terugspringen)
      art.style.setProperty("--ph", `${(-(performance.now() - art._t0) / 1000).toFixed(2)}s`);
      node.prepend(art);
      slotFit(SLOT_ART[k]);
      art.querySelectorAll("video").forEach(v => { if (v.paused && tab === "live") v.play().catch(() => {}); });
    }
    const en = now - enterAt - i * 70;
    if (en < 600) { node.classList.add("enter"); node.style.setProperty("--en", `${Math.round(-en)}ms`); }
    const st = game ? "game" : p.state;
    if (!game && st === "locked" && SLOT_STATE[k] && SLOT_STATE[k] !== "locked") LOCK_AT[k] = now;
    SLOT_STATE[k] = st;
    const lk = now - (LOCK_AT[k] || -1e9);
    if (!game && st === "locked" && lk < 1000) { node.classList.add("just-locked"); node.style.setProperty("--lk", `-${Math.round(lk)}ms`); }
  });
}
const CS_NOTE = "Tijdens de game geeft League de CS alleen in stappen van 10 door. De exacte CS zie je na de game.";
function fmtK(v){ v = v || 0; return Math.abs(v) >= 1000 ? (v / 1000).toLocaleString(LOCALE, {maximumFractionDigits: 1}) + "k" : String(Math.round(v)); }
// Eindstand na de game: exacte stats uit het eindscherm van League, skins uit de laatste game-gegevens
function postBoard(s){
  const pst = s.report.post, live = s.live || {};
  const skin = c => ((live.mine || []).concat(live.theirs || []).find(x => x.champ === c) || {}).skin || c * 1000;
  const conv = p => Object.assign({}, p, {post: true, champ_name: p.champ_name || nameOf(p.champ), skin: skin(p.champ), dmg_max: pst.dmg_max});
  return {mine: pst.board.mine.map(conv), theirs: pst.board.theirs.map(conv)};
}
function slotHtml(p, side, game){
  const badge = p.role ? `<span class="badge">${ROLE_SHORT[p.role]}</span>` : `<span class="badge dim">?</span>`;
  const over = !game && lastS && lastS.phase && lastS.phase !== "ChampSelect";     // champ select is voorbij
  if (over) p = Object.assign({}, p, {state: p.champ ? "locked" : "loading", acting: null});
  let cls = game ? ("locked" + (p.dead ? " dead" : "")) : p.state, sub, extra = "";
  if (game && p.post) {
    // eindstand: KDA en exacte CS, schade-balk en je plek in de game
    const pct = p.dmg_max ? p.dmg / p.dmg_max * 100 : 0;
    const rk = p.rank === 1 ? `<span class="sl-mvp" title="${esc(T("Beste prestatie van de game"))}">MVP</span>`
      : `<span class="sl-rank" title="${esc(TF("Plek {p0} van 10 · prestatiescore {p1}", p.rank, fmtNum(p.score, 1)))}">#${p.rank}</span>`;
    sub = `${badge}${esc(p.champ_name)}`;
    extra = `<div class="sl-stats"><div class="stat-col kda"><div class="v">${p.k}/${p.d}/${p.a}</div><div class="k">KDA</div></div>`
      + `<div class="stat-col cs"><div class="v">${p.cs}</div><div class="k">CS</div></div></div>`;
    return `<div class="slot locked post${p.me ? " me" : ""}">${rk}
      <div class="sl-ch"><span>${esc((p.champ_name || "?").charAt(0))}</span>${chImg(p.champ)}</div>
      <div class="sl-info"><div class="sl-name"><span class="notr">${esc(p.name)}</span>${p.me ? '<span class="you">jij</span>' : ""}</div><div class="sl-sub">${sub}</div>
        <div class="sl-dmg" title="${esc(T("Schade aan champions"))}"><i style="--w:${pct.toFixed(1)}%"></i><span>${fmtK(p.dmg)}</span></div></div>
      <div class="sl-extra">${extra}</div></div>`;
  }
  if (game) {
    sub = `${badge}${esc(p.champ_name)} · lvl ${p.level}`;
    // vaste kolommen (zelfde breedte en afstand in elk vakje), respawn-tijd op het portret
    extra = `<div class="sl-stats"><div class="stat-col kda"><div class="v">${p.k}/${p.d}/${p.a}</div><div class="k">KDA</div></div>`
      + `<div class="stat-col cs" title="${esc(T(CS_NOTE))}"><div class="v">~${p.cs}</div><div class="k">CS</div></div></div>`;
  } else {
    const what = p.state === "locked" ? esc(p.champ_name)
      : p.state === "hover" ? `<i>${esc(p.champ_name)} (hovert)</i>`
      : p.state === "loading" ? T("zie je in het laadscherm")
      : (side === "theirs" ? "nog niet gekozen" : "kiest nog");
    const prob = p.role_prob ? `<span class="prob">${Math.round(p.role_prob * 100)}%</span>` : "";
    const act = p.acting ? ` · <span class="act">${p.acting === "ban" ? "bant nu" : "kiest nu"}</span>` : "";
    sub = side === "theirs" ? `${what}${act}${prob}${badge}` : `${badge}${prob}${what}${act}`;
    extra = (p.spells || []).map(sp => `<img class="sp" src="/asset?p=${encodeURIComponent(sp)}" onerror="this.style.display='none'">`).join("")
      + (p.ban ? `<div class="sl-ban ${p.ban_state}" title="ban">${chImg(p.ban)}</div>` : "");
  }
  // tegenstanders: zelf aanwijzen wie je lane-tegenstander is (Fritz zet daar runes en playstyle op)
  const picked = side === "theirs" && (oppWant !== null ? oppWant === p.champ : !!p.picked);
  const opp = side === "theirs" && p.champ && oppAllowed()
    ? `<button class="sl-opp${picked ? " on" : ""}" onclick="oppPick(${picked ? 0 : p.champ})" title="${esc(T(picked
        ? "Jij hebt deze champion als lane-tegenstander gekozen. Klik om Fritz weer zelf te laten schatten."
        : "Is dit jouw lane-tegenstander? Klik, dan zet Fritz je runes, playstyle en matchup op deze champion."))}">${esc(T(picked ? "Jouw tegenstander" : "Mijn tegenstander"))}</button>` : "";
  if (picked && !game) sub = sub.replace(/<span class="prob">[^<]*<\/span>/, "");
  return `<div class="slot ${cls}${p.me ? " me" : ""}${p.acting && !game ? " acting" : ""}${picked ? " opp-on" : ""}">${opp}
    <div class="sl-ch"><span>${esc((p.champ_name || "?").charAt(0))}</span>${chImg(p.champ)}${game && p.dead ? `<b class="sl-rs">${p.respawn}</b>` : ""}</div>
    <div class="sl-info"><div class="sl-name"><span class="notr">${esc(p.name)}</span>${p.me ? '<span class="you">jij</span>' : ""}</div><div class="sl-sub">${sub}</div></div>
    <div class="sl-extra">${extra}</div></div>`;
}
let lastS = null, oppWant = null, oppTimer = null;
function oppAllowed(){
  const s = lastS; if (!s || IS_OBS) return false;
  const all = [...((s.cs || {}).mine || []), ...((s.live || {}).mine || [])];
  return all.some(p => p.me && p.role);
}
async function oppPick(cid){
  oppWant = cid; clearTimeout(oppTimer);
  oppTimer = setTimeout(() => { oppWant = null; liveKey = null; if (lastS) renderLive(lastS); }, 4000);
  liveKey = null; if (lastS) renderLive(lastS);
  try {
    const r = await fetch("/api/opp", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"}, body: JSON.stringify({cid})});
    if (!r.ok) { oppWant = null; liveKey = null; if (lastS) renderLive(lastS); }
  } catch (e) {}
}
function renderLive(s){
  lastS = s;
  const ph = s.connected ? s.phase : null;
  const game = s.live && ["InProgress", "Reconnect", "WaitingForStats", "PreEndOfGame", "EndOfGame"].includes(ph);
  const post = !game && ph !== "ChampSelect" && panelMode(s) === "post";
  const cs = s.cs;
  // timers lopen lokaal door
  if (game) { gameBase = {t: s.live.time, at: performance.now(), running: ph === "InProgress"}; csDeadline = null; }
  else if (cs && cs.left != null && ph === "ChampSelect") { csDeadline = performance.now() + cs.left * 1000; gameBase = null; }
  else { csDeadline = null; gameBase = null; }

  let sub;
  if (game) {
    $("cs-eyebrow").textContent = ph === "InProgress" ? "In game" : "Na de game";
    $("cs-title").innerHTML = `<span style="color:#5cb8ff">${s.live.kills_mine}</span> &nbsp;–&nbsp; <span style="color:#ff6b7f">${s.live.kills_theirs}</span> <span style="font-size:14px;color:var(--muted);letter-spacing:.14em">KILLS</span>`;
    sub = "Speeltijd";
  } else if (post && s.report) {
    const r = s.report;
    $("cs-eyebrow").textContent = T("Na de game");
    $("cs-title").innerHTML = `<span class="${r.win ? "st-w" : "st-l"}">${esc(T(r.win ? "Winst" : "Verlies"))}</span> <span class="notr" style="font-size:18px;color:var(--muted)">${esc(r.name)} · ${r.k}/${r.d}/${r.a}</span>`;
    sub = T("Hieronder zie je je rapportkaart en het goudverloop van de game.");
  } else if (cs) {
    $("cs-eyebrow").textContent = ph === "ChampSelect" ? "Champ select" : "Champ select (afgelopen)";
    const turn = cs.my_turn ? `<span class="myturn">Jouw ${cs.my_turn === "ban" ? "ban" : "pick"}-beurt</span>` : "";
    $("cs-title").innerHTML = esc(CS_PHASE[cs.phase] || "Champ select") + turn;
    const latest = ["ban", "pick", "runes"].map(k => s.cards[k]).filter(c => c.text).sort((a, b) => b.t - a.t)[0];
    sub = latest ? latest.text : "Ik hou ban, pick en runes in de gaten.";
  } else {
    $("cs-eyebrow").textContent = "Live";
    $("cs-title").textContent = "Nog geen champ select";
    sub = "Zodra je champ select ingaat, zie je hier beide teams.";
  }
  $("cs-sub").textContent = sub;

  const pb = post && s.report && s.report.post && s.report.post.board;
  const board = game || (post && (!!pb || !!s.live));
  // na de game is niemand meer dood: de laatste live-stand zonder grijze portretten en respawn-tijden
  const alive = d => d && Object.assign({}, d, {mine: (d.mine || []).map(p => Object.assign({}, p, {dead: false})),
    theirs: (d.theirs || []).map(p => Object.assign({}, p, {dead: false}))});
  const data = game ? s.live : pb ? postBoard(s) : board ? alive(s.live) : post ? null : cs;
  const key = JSON.stringify([board, data && data.mine, data && data.theirs, cs && cs.bans_mine, cs && cs.bans_theirs, oppWant, LANG, ph === "ChampSelect"]);
  if (key !== liveKey) {
    liveKey = key;
    const mode = board ? "game" : (data ? "cs" : "none");
    if (mode !== liveMode) {                          // nieuwe champ select of game: vakjes schuiven in beeld
      liveMode = mode; enterAt = performance.now();
      for (const o of [SLOT_ART, SLOT_STATE, LOCK_AT, BAN_AT]) for (const k in o) delete o[k];
    }
    morph($("team-mine"), data ? data.mine.map(p => slotHtml(p, "mine", board)).join("") : "");
    morph($("team-theirs"), data ? data.theirs.map(p => slotHtml(p, "theirs", board)).join("") : "");
    if (data) { decorateSlots("mine", data.mine, board); decorateSlots("theirs", data.theirs, board); }
    morph($("bans-mine"), cs && !board && !post ? bans(cs.bans_mine) : "");
    morph($("bans-theirs"), cs && !board && !post ? bans(cs.bans_theirs) : "");
  }
  $("score-mine").innerHTML = board ? `<b>${s.live.kills_mine}</b>` : "";
  $("score-theirs").innerHTML = board ? `<b>${s.live.kills_theirs}</b>` : "";
  $("live-main").classList.toggle("no-teams", !data && post);
  $("live-main").classList.toggle("wide-teams", !!board);       // in/na de game: ruimte voor KDA en CS
  $("live-main").classList.toggle("solo", !$("intel").classList.contains("on") && !$("mu").classList.contains("on"));
  renderMatchup(s);
  renderLivePanel(s);
  const mini = recent.map(l => logRow(l, true)).join("");
  if (mini !== miniKey) { miniKey = mini; $("mini-log").innerHTML = mini || logRow({t: "--:--:--", msg: T("Nog niets gebeurd."), kind: "info", cat: "system"}, true); }
}
// ---- Logboek in chat-stijl ----
const CAT = {accept: ["Accept", "#3ddc97"], ban: ["Ban", "#e84057"], pick: ["Pick", "#c8aa6e"],
             spells: ["Spells", "#f0a04b"], runes: ["Runes", "#b28cff"], items: ["Build", "#6fd3ff"],
             swap: ["Wissel", "#5cb8ff"], system: ["Systeem", "#8b8a84"]};
let champRe = null, champIds = {}, champTry = 0;
async function loadChamps(){
  try {
    const d = await (await fetch("/api/champions", {cache: "no-store"})).json();
    const names = Object.keys(d.names || {});
    if (!names.length) return;
    champIds = {};
    for (const n of names) champIds[esc(n)] = d.names[n];
    const parts = Object.keys(champIds).sort((a, b) => b.length - a.length).map(n => n.replace(/[.*+?^${}()|[\]\\]/g, "\\$&"));
    champRe = new RegExp(`(^|[^A-Za-zÀ-ÿ])(${parts.join("|")})(?![A-Za-zÀ-ÿ])`, "g");
  } catch (e) {}
}
function decorate(text){
  let h = esc(text);
  if (champRe) h = h.replace(champRe, (m, pre, name) =>
    `${pre}<span class="cn"><img src="/icon/${champIds[name]}?v=${AV}" onerror="this.remove()">${name}</span>`);
  return h;
}
function logRow(l, mini){
  const [label, color] = CAT[l.cat] || CAT.system;
  const msg = mini ? String(l.msg).split("\n")[0] : l.msg;
  return `<div class="lg k-${l.kind}" data-cat="${l.cat || "system"}"${mini ? ` title="${esc(l.msg)}"` : ""}>` +
    `<span class="lg-t">${l.t}</span><span class="lg-tag" style="--c:${color}">${label}</span>` +
    `<span class="lg-m notr">${decorate(msg)}</span></div>`;
}
function logToBottom(){ const b = $("log"); b.scrollTop = b.scrollHeight; $("newmsg").style.display = "none"; }
function buildChips(){
  let hidden = [];
  try { hidden = JSON.parse(localStorage.getItem("fritz_log_hidden") || "[]"); } catch (e) {}
  $("log-chips").innerHTML = Object.entries(CAT).map(([k, [label, color]]) =>
    `<button class="chip${hidden.includes(k) ? "" : " on"}" data-cat="${k}" style="--c:${color}">${label}</button>`).join("");
  hidden.forEach(k => $("log").classList.add("hide-" + k));
  $("log-chips").addEventListener("click", e => {
    const chip = e.target.closest(".chip"); if (!chip) return;
    const k = chip.dataset.cat, on = chip.classList.toggle("on");
    $("log").classList.toggle("hide-" + k, !on);
    try {
      const h = [...document.querySelectorAll("#log-chips .chip:not(.on)")].map(c => c.dataset.cat);
      localStorage.setItem("fritz_log_hidden", JSON.stringify(h));
    } catch (e) {}
  });
  $("log").addEventListener("scroll", () => {
    const b = $("log");
    if (b.scrollHeight - b.scrollTop - b.clientHeight < 40) $("newmsg").style.display = "none";
  });
}
buildChips();

// Zwevende vonken in de banner
(function embers(){
  const cv = $("fx");
  if (!cv || REDUCED) return;
  const ctx = cv.getContext("2d");
  let W = 0, H = 0, parts = [], last = 0;
  const spawn = init => ({x: W * (0.3 + Math.random() * 0.7), y: init ? Math.random() * H : H + 6,
    r: 0.6 + Math.random() * 1.6, vy: 7 + Math.random() * 18, vx: -4 + Math.random() * 8,
    a: 0.25 + Math.random() * 0.55, ph: Math.random() * 6.283, gold: Math.random() < 0.35});
  function frame(t){
    requestAnimationFrame(frame);
    if (tab !== "overview" || document.hidden) { last = t; return; }
    const dt = Math.min(0.05, (t - last) / 1000 || 0); last = t;
    if (!W) {
      const r = cv.getBoundingClientRect();
      W = cv.width = Math.round(r.width); H = cv.height = Math.round(r.height);
      if (!W) return;
      parts = Array.from({length: 34}, () => spawn(true));
    }
    ctx.clearRect(0, 0, W, H);
    for (const p of parts) {
      p.y -= p.vy * dt; p.x += p.vx * dt + Math.sin(t / 900 + p.ph) * 0.15;
      if (p.y < -6) Object.assign(p, spawn(false));
      const alpha = p.a * (0.6 + 0.4 * Math.sin(t / 300 + p.ph)) * Math.min(1, p.y / H * 1.6);
      ctx.beginPath(); ctx.arc(p.x, p.y, p.r, 0, 6.283);
      ctx.fillStyle = p.gold ? `rgba(240,200,120,${alpha})` : `rgba(10,220,200,${alpha})`;
      ctx.shadowColor = ctx.fillStyle; ctx.shadowBlur = 6;
      ctx.fill();
    }
  }
  addEventListener("resize", () => { W = 0; });
  requestAnimationFrame(frame);
})();

// Mini-logboek in de Live-tab: alleen de 2 belangrijkste, meest recente regels
let recent = [], miniKey = null;
function isImportant(l){
  if (/gehoverd|wachten tot|Ban-beurt gestart|Rol-statistieken|staat nu (aan|uit)/i.test(l.msg)) return false;
  return l.kind !== "info" || l.cat === "runes" || l.cat === "swap";
}
setInterval(() => {
  const el = $("cs-timer");
  if (csDeadline) {
    const left = Math.max(0, (csDeadline - performance.now()) / 1000);
    el.textContent = Math.ceil(left);
    el.classList.toggle("urgent", left < 10);
  } else if (gameBase) {
    el.textContent = fmt(gameBase.t + (gameBase.running ? (performance.now() - gameBase.at) / 1000 : 0));
    el.classList.remove("urgent");
  } else el.textContent = "";
}, 200);


// ======== Matchup-kaart, suggesties, rapportkaart, LP-grafiek, kleuraccent ========
const LOCALE = ({nl: "nl-NL", en: "en-US"})[LANG] || "en-US";
function TF(tpl, ...args){ return T(tpl).replace(/\{p(\d+)\}/g, (m, i) => args[+i] != null ? args[+i] : ""); }
const recTxt = r => r && (r.w + r.l) ? `${r.w}W ${r.l}L` : "–";
let muKey = null;
// ======== Vaste verhouding: alles is ontworpen voor 1280x720 en schaalt mee met het venster (tot 4K en verder) ========
const STAGE = {w: 1280, h: 720, k: 1};
function fitStage(){
  const wrap = document.querySelector(".wrap");
  if (!wrap) return;
  const k = Math.min(innerWidth / STAGE.w, innerHeight / STAGE.h) || 1;
  STAGE.k = k;
  wrap.style.transform = `scale(${k})`;
  wrap.style.left = `${Math.round(Math.max(0, (innerWidth - STAGE.w * k) / 2))}px`;     // hele pixels: randen blijven scherp
  wrap.style.top = `${Math.round(Math.max(0, (innerHeight - STAGE.h * k) / 2))}px`;
  document.documentElement.style.setProperty("--k", k);
}
addEventListener("resize", fitStage);
fitStage();

// ======== Soepel bijwerken: in plaats van alles opnieuw te tekenen past morph() alleen aan wat veranderd is ========
// Balkjes en ringen schuiven dan vloeiend naar hun nieuwe waarde (CSS-transities) en niets knippert of begint
// opnieuw te animeren. Elementen met data-keep (zoals de art in de vakjes) laat morph met rust.
function trOf(v){
  if (LANG === "nl") return v;
  const t = v.trim();
  return t && /\p{L}/u.test(t) ? v.replace(t, T(t)) : v;
}
function morphKids(a, b){
  const an = [...a.childNodes].filter(n => !(n.nodeType === 1 && n.hasAttribute("data-keep")));
  const bn = [...b.childNodes];
  for (let i = 0; i < bn.length; i++) {
    let x = an[i];
    const y = bn[i];
    const yk = y.nodeType === 1 ? (y.dataset.k || "") : "";
    if (yk && x && (x.nodeType !== 1 || (x.dataset.k || "") !== yk)) {
      // zelfde sleutel verderop? dan dat element hierheen verplaatsen in plaats van alles te vervangen
      const j = an.findIndex((n, q) => q > i && n && n.nodeType === 1 && n.dataset.k === yk && n.nodeName === y.nodeName);
      if (j > i) { const mv = an[j]; a.insertBefore(mv, x); an.splice(j, 1); an.splice(i, 0, mv); x = mv; }
      else { const nw = y.cloneNode(true); a.insertBefore(nw, x); an.splice(i, 0, nw); continue; }
    }
    if (!x) { a.appendChild(y.cloneNode(true)); continue; }
    if (x.nodeType !== y.nodeType || x.nodeName !== y.nodeName || (x.nodeType === 1 && (x.dataset.k || "") !== (y.dataset.k || ""))) {
      a.replaceChild(y.cloneNode(true), x); continue;
    }
    if (x.nodeType === 3 || x.nodeType === 8) {
      if (x.nodeValue !== y.nodeValue && x.nodeValue !== trOf(y.nodeValue)) x.nodeValue = y.nodeValue;
      continue;
    }
    if (x.nodeType !== 1) continue;
    // een icoon dat niet kon laden houdt zijn 'fail'-markering (letter zichtbaar, later opnieuw proberen)
    const keepFail = x.tagName === "IMG" && x.classList.contains("fail") && x.getAttribute("src") === y.getAttribute("src");
    for (const at of [...x.attributes]) if (!y.hasAttribute(at.name) && at.name !== "data-keep" && !(keepFail && at.name === "class")) x.removeAttribute(at.name);
    for (const at of y.attributes) {
      const cur = x.getAttribute(at.name);
      if (keepFail && at.name === "class") { x.className = (at.value + " fail").trim(); continue; }
      if (cur === at.value) continue;
      if ((at.name === "title" || at.name === "placeholder") && cur === trOf(at.value)) continue;
      if (at.name === "src" && x.src === y.src) continue;
      x.setAttribute(at.name, at.value);
    }
    if (x.tagName === "INPUT" || x.tagName === "SELECT" || x.tagName === "TEXTAREA") continue;
    morphKids(x, y);
  }
  for (let i = an.length - 1; i >= bn.length; i--) a.removeChild(an[i]);
}
// kaart te vol voor de ruimte? dan loopt de onderkant zacht uit (in plaats van hard afgesneden tekst)
function markOverflow(){
  document.querySelectorAll(".iv .it-body, .iv > .in-card:not(.in-tabs)").forEach(c => c.classList.toggle("ovf", c.scrollHeight > c.clientHeight + 2));
}
// gekozen tabblad onthouden; zolang je zelf niets kiest, kiest Fritz het nuttigste (gank-plan of lane per fase)
let ivUser = "", ivAuto = "", ivTab = "", ivSeen = {}, ivCompact = false;
// Past het open tabblad niet? Dan worden de lanes vanzelf een compacte strook (alles blijft zichtbaar);
// is er weer ruimte genoeg, dan komen de volledige rijen terug. Met wat marge, zodat het niet heen en weer springt.
function autoFit(){
  markOverflow();
  const iv = document.querySelector("#intel .iv");
  const body = iv && iv.querySelector(".it-body"), pane = body && body.querySelector(".it-pane.on");
  const rows = iv && iv.querySelector(".in-rows"), strip = iv && iv.querySelector(".in-strip");
  if (!pane || !rows || !strip) return;
  const gain = rows.scrollHeight - strip.scrollHeight;            // zoveel ruimte levert de compacte strook op
  const need = pane.scrollHeight + 20;
  const normal = body.clientHeight - (ivCompact ? gain : 0);       // ruimte voor het tabblad met volledige lanes
  const want = ivCompact ? need > normal - 14 : need > normal + 4;
  if (want !== ivCompact) {
    ivCompact = want;
    iv.classList.toggle("iv-compact", want);
    setTimeout(markOverflow, 450);
  }
}
function ivSet(k){
  ivTab = ivUser = k;
  document.querySelectorAll(".it-bar button").forEach(b => { b.classList.toggle("on", b.dataset.k === k); if (b.dataset.k === k) b.classList.remove("fresh"); });
  document.querySelectorAll(".it-pane").forEach(p => p.classList.toggle("on", p.dataset.k === k));
  inKey = null;
  if (lastIntelState) renderIntel(lastIntelState);
  requestAnimationFrame(autoFit);
}
addEventListener("resize", () => requestAnimationFrame(autoFit));
function morph(el, html){
  const tpl = document.createElement("template");
  tpl.innerHTML = html;
  morphKids(el, tpl.content);
}

// ======== Hovercards: info over een champion als je met je muis op het icoontje staat ========
const HC_CACHE = new Map();
let hcTimer = null, hcFor = null, hcEl = null;
const DMG_LBL = {phys: "AD", magic: "AP", mixed: "AD + AP"};
const CLS_LBL = {marksman: "Marksman", mage: "Mage", assassin: "Assassin", fighter: "Fighter", tank: "Tank", support: "Support"};
function hcEnsure(){
  if (hcEl) return hcEl;
  hcEl = document.createElement("div");
  hcEl.className = "hc"; hcEl.id = "hc";
  hcEl.addEventListener("mouseenter", () => clearTimeout(hcTimer));
  hcEl.addEventListener("mouseleave", hcHide);
  document.body.appendChild(hcEl);
  return hcEl;
}
function hcHide(){ clearTimeout(hcTimer); hcTimer = setTimeout(() => { if (hcEl) hcEl.classList.remove("on"); hcFor = null; }, 160); }
function hcData(cid, role, side){
  const k = `${cid}|${role || ""}|${side}|${LANG}`;
  if (!HC_CACHE.has(k)) HC_CACHE.set(k, fetch(`/api/champ-card?c=${cid}&role=${role || ""}&side=${side}`, {cache: "no-store"})
    .then(r => r.ok ? r.json() : null).catch(() => null).then(d => { if (!d) HC_CACHE.delete(k); return d; }));
  return HC_CACHE.get(k);
}
const cdTxt = cd => cd && cd.length ? (new Set(cd).size === 1 ? `${cd[0]}` : cd.join("/")) + " s" : "";
function hcHtml(d){
  const enemy = d.side === "enemy";
  const spells = d.spells.map(s => `<div class="hc-sp${s.mob ? " mob" : ""}${s.cc.some(c => HC_HARD.includes(c)) ? " cc" : ""}">
      <span class="hc-key">${s.key}</span><span class="hc-sn"><b>${esc(s.name)}</b>${s.cc.length || s.mob ? `<small>${[...s.cc.filter(c => c !== "slow" || s.cc.length === 1), ...(s.mob ? [T("dash")] : [])].map(esc).join(" · ")}</small>` : ""}</span>
      <span class="hc-cd">${esc(cdTxt(s.cd))}</span></div>`).join("");
  const chips = [...(d.cc || []).map(c => `<span class="hc-chip cc">${esc(c)}</span>`),
                 d.mob.length ? `<span class="hc-chip mob">${esc(TF("dash: {p0}", d.mob.join(" ")))}</span>` : `<span class="hc-chip">${esc(T("geen dash"))}</span>`,
                 d.heal ? `<span class="hc-chip heal">${esc(T("healing"))}</span>` : ""].join("");
  const tips = d.tips.length ? `<div class="hc-h">${esc(enemy ? TF("Tegen {p0}", d.name) : TF("Samen met {p0}", d.name))}</div>
      <ul class="hc-tips">${d.tips.map(t => `<li>${esc(t)}</li>`).join("")}</ul>` : "";
  const core = d.core.length ? `<div class="hc-h">${esc(T("Core items"))}</div><div class="hc-items">${d.core.map(i =>
      `<span class="hc-it" title="${esc(i.name)}">${i.icon ? `<img src="${i.icon}" alt="">` : ""}<small>${esc(i.name)}</small></span>`).join("")}</div>` : "";
  const rec = d.rec && d.rec.w + d.rec.l ? `<span>${esc(enemy ? TF("Jij tegen {p0}", d.name) : TF("Jij als {p0}", d.name))}: <b>${d.rec.w}W ${d.rec.l}L</b></span>` : "";
  const wr = d.wr != null ? `<span>OP.GG ${esc(ROLE_NL[d.role] || "")}: <b>${(d.wr * 100).toFixed(1)}%</b></span>` : "";
  const phase = ["vroeg", "midden", "laat"][d.curve.indexOf(Math.max(...d.curve))];
  return `<div class="hc-top ${enemy ? "enemy" : "ally"}">${chImg(d.id)}<div><b class="notr">${esc(d.name)}</b><small>${esc(d.title || "")}</small>
      <div class="hc-tags"><span>${esc(CLS_LBL[d.cls] || d.cls)}</span><span>${esc(DMG_LBL[d.dmg] || "")}</span><span>${esc(TF("sterk: {p0}", T(phase)))}</span></div></div></div>
    <div class="hc-chips">${chips}</div>
    <div class="hc-spells">${d.passive && d.passive.name ? `<div class="hc-sp"><span class="hc-key">P</span><span class="hc-sn"><b>${esc(d.passive.name)}</b></span><span class="hc-cd"></span></div>` : ""}${spells}</div>
    ${tips}${core}${rec || wr ? `<div class="hc-foot">${rec}${wr}</div>` : ""}`;
}
const HC_HARD = ["knock-up", "stun", "root", "charm", "fear", "taunt", "suppress", "sleep", "knockback", "pull", "polymorph"];
function hcPlace(img){
  const k = STAGE.k, r = img.getBoundingClientRect(), el = hcEnsure(), w = (el.offsetWidth || 340) * k, h = (el.offsetHeight || 300) * k;
  let x = r.right + 12, y = r.top - 10;
  if (x + w > innerWidth - 8) x = r.left - w - 12;
  if (x < 8) x = Math.min(innerWidth - w - 8, Math.max(8, r.left));
  if (y + h > innerHeight - 8) y = innerHeight - h - 8;
  el.style.left = Math.max(8, x) + "px"; el.style.top = Math.max(8, y) + "px";
}
document.addEventListener("mouseover", ev => {
  const img = ev.target.closest && ev.target.closest("#view-live img[src^='/icon/'], #mu img[src^='/icon/'], .hc-ok img[src^='/icon/']");
  if (!img || img.closest("#hc")) return;
  const cid = +((img.getAttribute("src").match(/\/icon\/(\d+)/) || [])[1] || 0);
  if (!cid) return;
  const side = img.closest(".team.red, .in-en, .mu-opp, [data-side='enemy'], .ba-item") ? "enemy" : "ally";
  const role = (img.closest("[data-role]") || {}).dataset ? (img.closest("[data-role]") || {dataset: {}}).dataset.role || "" : "";
  clearTimeout(hcTimer);
  const key = `${cid}|${side}`;
  if (hcFor === key && hcEl && hcEl.classList.contains("on")) return;
  hcTimer = setTimeout(async () => {
    hcFor = key;
    const el = hcEnsure();
    el.innerHTML = `<div class="hc-load">${chImg(cid)}<span class="mu-load">${esc(T("laden..."))}</span></div>`;
    el.classList.add("on"); hcPlace(img);
    const d = await hcData(cid, role, side);
    if (hcFor !== key) return;
    if (!d) { el.classList.remove("on"); return; }
    el.innerHTML = hcHtml(d); hcPlace(img);
  }, 260);
});
document.addEventListener("mouseout", ev => {
  const img = ev.target.closest && ev.target.closest("img[src^='/icon/']");
  if (img && !(ev.relatedTarget && ev.relatedTarget.closest && ev.relatedTarget.closest("#hc"))) hcHide();
});
addEventListener("scroll", () => { if (hcEl) hcEl.classList.remove("on"); }, true);

// ======== Live-tabblad: paneel onder de teams (champ select / in game / na de game) ========
let lpKeyPanel = null;
function panelMode(s){
  const ph = s.connected ? s.phase : null;
  if (ph === "ChampSelect") return "cs";
  if (["GameStart", "InProgress", "Reconnect"].includes(ph)) return "game";
  const r = s.report;
  if (["WaitingForStats", "PreEndOfGame", "EndOfGame"].includes(ph)) return "post";
  if (r && Date.now() / 1000 - r.t < 3 * 3600 && postGone !== r.id) return "post";
  return null;
}
let postGone = null;
// Tussen champ select en de game (laadscherm): wat Fritz voor je klaarzette + het begin van je gameplan
function loadingPanelHtml(s){
  const c = s.cards || {};
  const rows = [["pick", T("Pick")], ["runes", T("Runes")], ["ban", T("Ban")]].filter(([k]) => c[k] && c[k].text)
    .map(([k, l], i) => `<div class="ld-row ${c[k].kind || "info"}" style="--d:${i * 90}ms"><span class="ld-k">${esc(l)}</span><span class="ld-t">${esc(c[k].text)}</span></div>`).join("");
  const plan = ((s.intel || {}).gameplan || []).slice(0, 2).map(sec => `<div class="gpn-sec ${sec.k}"><div class="gpn-h">${esc(sec.title)}</div>
      <ul>${sec.items.slice(0, 2).map(t => `<li>${esc(t)}</li>`).join("")}</ul></div>`).join("");
  return `<div class="iv iv-load"><div class="in-card ld-card"><div class="in-h">${esc(T("De game laadt"))}<span>${esc(T("het volledige Live-scherm verschijnt zodra de game begint"))}</span></div>
      <div class="ld-bar"><i></i></div>${rows ? `<div class="ld-rows">${rows}</div>` : ""}
      ${plan ? `<div class="gpn ld-plan">${plan}</div>` : ""}</div></div>`;
}
function renderLivePanel(s){
  const mode = panelMode(s);
  if (mode === "cs") return renderIntel(s);
  const el = $("intel");
  const key = JSON.stringify([mode, mode === "game" ? (s.live && s.live.panel ? [s.live.panel, s.live.mine, s.live.theirs, s.live.obj] : ["load", s.cards, s.intel && s.intel.gameplan]) : mode === "post" ? [s.report, s.live && s.live.mine && 1, s.post_state] : null, LANG]);
  if (key === lpKeyPanel && key === inKey) return;
  lpKeyPanel = inKey = key;
  if (mode === "game" && s.live && s.live.panel) { morph(el, gameIntelHtml(s)); el.classList.add("on"); requestAnimationFrame(autoFit); return; }
  if (mode === "game") { morph(el, loadingPanelHtml(s)); el.classList.add("on"); return; }
  if (mode === "post") { const fresh = !el.querySelector(".pg-v"); morph(el, postPanelHtml(s)); el.classList.add("on"); if (fresh) countUp(el); return; }
  el.innerHTML = ""; el.classList.remove("on");
}
// past het paneel niet, dan vallen de onderste tips weg (nooit zelf groter hoeven maken)
function gpFit(el){
  const tl = el.querySelector(".gp-tl"); if (!tl) return;
  let n = tl.children.length;
  while (el.scrollHeight > el.clientHeight + 2 && n > 1) { tl.lastElementChild.remove(); n--; }
  const g = el.querySelector(".gb-sit");
  while (g && el.scrollHeight > el.clientHeight + 2 && g.children.length > 1) g.lastElementChild.remove();
}
function meter(lbl, v, marks, d){
  const vals = [v, ...marks.map(m => m.v)].filter(x => x != null);
  const max = Math.max(...vals, 1) * 1.15;
  return `<div class="gp-m"><div class="gp-ml"><span>${esc(lbl)}</span><b>${v == null ? "–" : fmtNum(v, d)}</b></div>
    <div class="gp-bar"><i style="--w:${v == null ? 0 : (v / max * 100).toFixed(1)}%"></i>${marks.filter(m => m.v != null).map(m =>
      `<em class="${m.cls}" style="left:${(m.v / max * 100).toFixed(1)}%" title="${esc(m.lbl)}: ${fmtNum(m.v, d)}"></em>`).join("")}</div>
    <div class="gp-leg">${marks.filter(m => m.v != null).map(m => `<span class="${m.cls}">${esc(m.lbl)} ${fmtNum(m.v, d)}</span>`).join("")}</div></div>`;
}
function gamePanelHtml(p){
  const you = `<div class="in-card gp-you"><div class="in-h">${esc(T("Jij"))}<span class="notr">${esc(p.kda)} · lvl ${p.level || 1}</span></div>
      ${meter("CS/min", p.cs_min, [{v: p.avg_cs, lbl: T("jouw gemiddelde"), cls: "avg"}, {v: p.goal_cs, lbl: T("doel"), cls: "goal"}], 1)}
      <div class="gp-gold"><span>${esc(T("Goud"))}</span><b>${p.gold == null ? "–" : p.gold.toLocaleString(LOCALE)}</b></div></div>`;
  const tips = p.tips.length ? `<div class="in-card gp-tips gp-wide"><div class="in-h">${esc(T("Tips voor deze game"))}</div>
      <ul class="gp-tl">${p.tips.slice(0, 3).map((t, i) => `<li class="${t.kind}" style="--d:${i * 110}ms"><span>${esc(T(TIP_KIND[t.kind] || ""))}</span>${esc(t.text)}</li>`).join("")}</ul></div>` : "";
  return `<div class="gp-grid">${you}${oppCardHtml(p.opp)}${buildCardHtml(p.build, p.gold)}${tips}</div>`;
}
const ROMAN = {1: "I", 2: "II", 3: "III", 4: "IV"};
function rankTxt(pr){
  if (!pr || !pr.tier) return T("Geen Solo/Duo-rang dit seizoen");
  const t = pr.tier.charAt(0) + pr.tier.slice(1).toLowerCase();
  const hi = ["MASTER", "GRANDMASTER", "CHALLENGER"].includes(pr.tier);
  return `${t}${hi ? "" : " " + (ROMAN[pr.div] || pr.div || "")}${pr.lp != null ? ` · ${pr.lp} LP` : ""}`;
}
function oppCardHtml(o){
  if (!o) return `<div class="in-card gp-opp"><div class="in-h">${esc(T("Jouw tegenstander"))}</div>
      <div class="st-sub">${esc(T("Nog niet bekend wie jouw lane-tegenstander is. Wijs hem aan met 'Mijn tegenstander' bij de tegenstanders."))}</div></div>`;
  const diff = (v, unit) => v ? `<span class="${v > 0 ? "st-w" : "st-l"}">${v > 0 ? "+" : "−"}${Math.abs(v).toLocaleString(LOCALE)} ${unit}</span>` : `<span>±0 ${unit}</span>`;
  let prof = "";
  if (o.bot) prof = `<div class="gp-o-note">${esc(T("Dit is een bot: geen profiel om op te zoeken."))}</div>`;
  else if (o.hidden) prof = `<div class="gp-o-note">${esc(T("Naam verborgen (streamer mode): Fritz zoekt niets op."))}</div>`;
  else if (o.profile && o.profile.loading) prof = `<div class="gp-o-note mu-load">${esc(T("OP.GG-profiel laden..."))}</div>`;
  else if (o.profile && o.profile.ok) {
    const pr = o.profile, n = pr.w + pr.l, c = pr.champ;
    prof = `<div class="gp-o-prof"><b class="notr">${esc(rankTxt(pr))}</b>${n ? `<span>${Math.round(pr.w / n * 100)}% · ${esc(TF("{p0} games", n))}</span>` : ""}${pr.src === "client" ? `<span class="gp-src" title="${esc(T("Rechtstreeks uit je League-client"))}">${esc(T("client"))}</span>` : ""}</div>
      <div class="gp-o-champ">${c && c.recent ? esc(TF("Op {p0}: {p1} van zijn laatste {p2} games, {p3} gewonnen", o.champ_name, c.n, (pr.recent || {}).n || 20, c.w))
        : c ? esc(TF("Op {p0}: {p1} games · {p2}% gewonnen · KDA {p3}", o.champ_name, c.n, Math.round(c.w / c.n * 100), c.kda))
        : pr.recent ? esc(TF("Speelde {p0} niet in zijn laatste {p1} games.", o.champ_name, pr.recent.n))
        : esc(TF("Speelt {p0} zelden.", o.champ_name))}</div>
      ${pr.recent ? `<div class="gp-o-champ">${esc(TF("Laatste {p0} games: {p1} gewonnen", pr.recent.n, pr.recent.w))}</div>` : ""}`;
  } else if (o.profile) prof = `<div class="gp-o-note">${esc(T("Geen OP.GG-profiel gevonden."))}</div>`;
  const items = o.items && o.items.length ? `<div class="gp-o-items" title="${esc(T("Zijn items"))}">${o.items.map(i => `<span title="${esc(i.name)}">${i.icon ? `<img src="${i.icon}" alt="">` : ""}</span>`).join("")}</div>` : "";
  return `<div class="in-card gp-opp" data-side="enemy"><div class="in-h">${esc(T("Jouw tegenstander"))}<span>${esc(T(o.picked ? "door jou gekozen" : "geschat door Fritz"))}</span></div>
      <div class="gp-o-top">${chImg(o.champ)}<div class="gp-o-who"><b class="notr">${esc(o.champ_name || "")}</b>${o.profile && o.profile.hot
          ? `<span class="gp-hot" title="${esc(T("Hij is aan het winnen: meerdere games op rij gewonnen"))}">${esc(T("winreeks"))}</span>` : ""}
        <small>lvl ${o.level || 1} · ${o.k}/${o.d}/${o.a} · ~${o.cs} CS</small></div>
        <div class="gp-o-diff" title="${esc(T("Verschil in itemwaarde en level met jou"))}">${diff(o.gold_diff, T("goud"))}${diff(o.lvl_diff, "lvl")}</div></div>
      ${prof}
      <div class="gp-o-riot">${o.riot ? `<span class="notr">${esc(o.riot)}</span>` : ""}${items}${o.url ? `<button class="btn sm" onclick="openExt('${esc(o.url)}')">OP.GG ↗</button>` : ""}</div></div>`;
}
const NEED_LBL = {antiheal: "anti-heal", mr: "magic resist", armor: "armor", pen: "penetratie", burst: "overleven", cc: "tegen CC", option: "optie"};
function buildCardHtml(b, gold){
  if (!b) return "";
  if (b.loading && !b.path.length) return `<div class="in-card gp-build gp-wide"><div class="in-h">${esc(T("Aanbevolen build"))}</div><div class="mu-load">${esc(T("Build ophalen bij OP.GG..."))}</div></div>`;
  const it = (x, i) => {
    const nxt = b.next === x.id;
    // wat je nog moet betalen: prijs min de components die je al hebt (berekend door Fritz), min je goud
    const need = x.need != null ? x.need : x.price;
    const left = nxt && gold != null && need != null ? Math.max(0, Math.round(need - gold)) : null;
    const done = x.price ? Math.min(100, (x.price - need + (gold || 0)) / x.price * 100) : 0;
    const tip = `${x.name}${x.why ? " · " + x.why : ""}${x.have && x.have.length ? " · " + TF("al in je inventory: {p0}", x.have.join(", ")) : ""}`;
    return `${i ? `<span class="gb-arr">›</span>` : ""}<div class="gb-it${x.own ? " own" : ""}${nxt ? " next" : ""}" title="${esc(tip)}">
      ${x.icon ? `<img src="${x.icon}" alt="">` : ""}${x.own ? `<i class="gb-ok">✓</i>` : ""}<small>${esc(x.name)}</small>
      ${nxt && x.price && gold != null ? `<div class="gp-bar"><i style="--w:${Math.max(0, done).toFixed(1)}%"></i></div><em>${esc(left ? TF("nog {p0} goud", left.toLocaleString(LOCALE)) : T("nu te koop!"))}</em>` : ""}</div>`;
  };
  const sit = b.situational.length ? `<div class="gb-h">${esc(T(b.comp_known ? "Daarna, afgestemd op hun team" : "Daarna (situationeel)"))}</div>
      <div class="gb-sit">${b.situational.slice(0, 3).map(x => `<div class="gb-s${x.own ? " own" : ""}">${x.icon ? `<img src="${x.icon}" alt="">` : ""}
        <div title="${esc(x.why || T("veel gekozen als 4e-6e item"))}"><b>${esc(x.name)}${x.own ? " ✓" : ""}</b><small>${x.why ? `<span class="gb-tag">${esc(T(NEED_LBL[x.kind] || ""))}</span>${esc(x.why)}` : esc(T("veel gekozen als 4e-6e item"))}</small></div></div>`).join("")}</div>` : "";
  const bootWhy = (b.path.find(x => x.kind === "boots" && x.why) || {}).why;
  return `<div class="in-card gp-build gp-wide"><div class="in-h">${esc(T("Aanbevolen build"))}<span>${esc(T("OP.GG-core, aangevuld op wat het andere team doet"))}</span></div>
      <div class="gb-path">${b.path.map(it).join("")}</div>${bootWhy ? `<div class="st-sub gb-bw">${esc(TF("Laarzen: {p0}.", bootWhy))}</div>` : ""}${sit}</div>`;
}
async function openExt(url){
  try { await fetch("/api/open", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"}, body: JSON.stringify({url})}); } catch (e) {}
}
const TIP_KIND = {lane: "lane", item: "items", gank: "gank", self: "jij", jungle: "jungle", plan: "plan"};
// ======== In de game: zelfde opbouw als in champ select (alle lanes + tabbladen) ========
let gvUser = "";
function gvSet(k){ gvUser = k; lpKeyPanel = null; inKey = null; if (lastS) renderLivePanel(lastS); requestAnimationFrame(autoFit); }
function gameIntelHtml(s){
  const g = s.live, p = g.panel || {};
  const ROLES5 = ["TOP", "JUNGLE", "MIDDLE", "BOTTOM", "UTILITY"];
  const lbl = {win: "voor", even: "gelijk", lose: "achter"};
  // goudverschil per lane: waarde van de items (zoals het scorebord); CS geeft League maar per 10 door
  const gk = v => { const a = Math.abs(v); return a >= 1000 ? (a / 1000).toLocaleString(LOCALE, {maximumFractionDigits: 1}) + "k" : String(Math.round(a)); };
  const lanes = ROLES5.map(r => {
    const a = (g.mine || []).find(x => x.role === r), e = (g.theirs || []).find(x => x.role === r);
    const d = a && e ? (a.gold || 0) - (e.gold || 0) : null, dl = a && e ? (a.level || 1) - (e.level || 1) : 0;
    const st = d == null ? null : (d >= 500 || (d >= 0 && dl >= 2)) ? "win" : (d <= -500 || (d <= 0 && dl <= -2)) ? "lose" : "even";
    return {r, a, e, d, dl, st, me: !!(a && a.me)};
  });
  const kda = x => x ? `<small class="in-kda" title="${esc(T(CS_NOTE))}">${x.k}/${x.d}/${x.a} · ~${x.cs || 0} CS</small>` : "";
  const rows = lanes.map((l, i) => {
    const w = l.d == null ? 0 : Math.max(4, Math.min(96, 50 + l.d / 60));
    const bar = l.d == null ? `<span class="in-bar none"><em></em></span><b class="in-wr">–</b>`
      : `<span class="in-bar ${l.st}"><i style="--w:${w.toFixed(1)}%"></i><em></em></span><b class="in-wr ${l.st}" title="${esc(TF("Itemwaarde {p0} tegen {p1} goud", (l.a.gold || 0).toLocaleString(LOCALE), (l.e.gold || 0).toLocaleString(LOCALE)))}">${l.d > 0 ? "+" : l.d < 0 ? "−" : "±"}${gk(l.d)}</b>`;
    const tags = l.st ? `<span class="in-tags"><small class="in-st ${l.st}">${esc(T(lbl[l.st]))}</small>${l.dl ? `<small class="in-lv">${l.dl > 0 ? "+" : "−"}${Math.abs(l.dl)} lvl</small>` : ""}</span>` : "";
    return `<div class="in-row${l.me ? " me" : ""}" style="--d:${80 + i * 60}ms" data-role="${l.r}">
      <span class="in-role">${ROLE_SHORT[l.r]}</span>
      <span class="in-al">${l.a ? chImg(l.a.champ) : `<i class="in-q">?</i>`}<span class="notr">${esc(l.a ? l.a.champ_name : "")}</span>${kda(l.a)}</span>
      <span class="in-mid">${bar}${tags}</span>
      <span class="in-en">${kda(l.e)}<span class="notr">${esc(l.e ? l.e.champ_name : "")}</span>${l.e ? chImg(l.e.champ) : `<i class="in-q">?</i>`}</span></div>`;
  }).join("");
  const strip = lanes.map(l => `<div class="in-sc ${l.st || ""}${l.me ? " me" : ""}" data-k="${l.r}"><span class="r">${ROLE_SHORT[l.r]}</span>
      ${l.a ? chImg(l.a.champ) : `<i class="in-q">?</i>`}<b>${l.d == null ? "–" : (l.d > 0 ? "+" : l.d < 0 ? "−" : "") + gk(l.d)}</b>${l.e ? chImg(l.e.champ) : `<i class="in-q">?</i>`}</div>`).join("");
  const o = g.obj || {drag: [0, 0], baron: [0, 0], herald: [0, 0]};
  const tg = (g.mine || []).reduce((t, x) => t + (x.gold || 0), 0) - (g.theirs || []).reduce((t, x) => t + (x.gold || 0), 0);
  const objPill = `<div class="in-objs" title="${esc(T("Objectives zoals op het scorebord: jullie – zij"))}">
      <span title="${esc(T("Verschil in itemwaarde tussen beide teams"))}"><small>${esc(T("Team"))}</small><b class="${tg > 0 ? "m" : tg < 0 ? "t" : ""}"><i class="${tg >= 0 ? "m" : "t"}">${tg > 0 ? "+" : tg < 0 ? "−" : "±"}${gk(tg)}</i></b></span>
      <span><small>${esc(T("Drakes"))}</small><b><i class="m">${o.drag[0]}</i> – <i class="t">${o.drag[1]}</i></b></span>
      ${o.herald[0] + o.herald[1] ? `<span><small>Herald</small><b><i class="m">${o.herald[0]}</i> – <i class="t">${o.herald[1]}</i></b></span>` : ""}
      ${o.baron[0] + o.baron[1] ? `<span><small>Baron</small><b><i class="m">${o.baron[0]}</i> – <i class="t">${o.baron[1]}</i></b></span>` : ""}</div>`;
  const lanesCard = `<div class="in-card in-lanes"><div class="in-h in-lh"><span class="in-lt">${esc(T("Alle lanes"))}<span>${esc(T("goudverschil per lane (waarde van de items)"))}</span></span>${objPill}</div>
    <div class="in-rows">${rows}</div><div class="in-strip">${strip}</div></div>`;
  // tabbladen
  const plan = p.plan && !p.plan.length ? `<div class="mu-none">${esc(T("Nog geen gameplan: Fritz weet nog niet welke rol jij speelt of welke champions er meedoen."))}</div>`
    : p.plan && p.plan.length ? `<div class="gpn">${p.plan.map((sec, i) => `<div class="gpn-sec ${sec.k}" style="--d:${i * 90}ms">
      <div class="gpn-h">${esc(sec.title)}</div><ul>${sec.items.map(t => `<li>${esc(t)}</li>`).join("")}</ul></div>`).join("")}</div>`
    : `<div class="mu-load">${esc(T("Gameplan maken uit de draft..."))}</div>`;
  const me = (g.mine || []).find(x => x.me) || {};
  const meStrip = `<div class="gp-mestrip"><span>${esc(T("Jij"))} <b class="notr">${esc(p.kda || "")}</b> · lvl ${p.level || 1}</span>
      <span title="${esc(T(CS_NOTE))}">CS/min <b>${p.cs_min == null ? "–" : "≈" + fmtNum(p.cs_min, 1)}</b>${p.avg_cs != null ? ` <small>(${esc(TF("gem. {p0}", fmtNum(p.avg_cs, 1)))})</small>` : ""}</span>
      <span>${esc(T("Goud"))} <b class="gold">${p.gold == null ? "–" : p.gold.toLocaleString(LOCALE)}</b></span></div>`;
  const build = meStrip + (buildCardHtml(p.build, p.gold) || `<div class="mu-load">${esc(T("Build ophalen bij OP.GG..."))}</div>`);
  const oppE = p.opp ? (g.theirs || []).find(x => x.champ === p.opp.champ) : null;
  const sums = oppE && oppE.sums && oppE.sums.filter(Boolean).length
    ? `<div class="gp-o-sums">${esc(TF("Summoners: {p0}", oppE.sums.filter(Boolean).join(" + ")))}</div>` : "";
  const opp = oppCardHtml(p.opp).replace(/<\/div>$/, sums + "</div>");
  const comp = (s.intel && s.intel.comp) ? compHtml(s.intel.comp) : "";
  const tabs = [["plan", T("Gameplan"), plan], ["build", T("Build"), build], ["opp", T("Tegenstander"), opp]];
  if (comp) tabs.push(["comp", T("Teams"), comp]);
  const cur = tabs.some(t => t[0] === gvUser) ? gvUser : "plan";
  const tabHtml = `<div class="in-card in-tabs"><div class="it-bar">${tabs.map(([k, l]) => `<button data-k="${k}" class="${k === cur ? "on" : ""}" onclick="gvSet('${k}')">${esc(l)}</button>`).join("")}</div>
    <div class="it-body">${tabs.map(([k, , h]) => `<div class="it-pane${k === cur ? " on" : ""}" data-k="${k}">${h}</div>`).join("")}</div></div>`;
  return `<div class="iv iv-game${ivCompact ? " iv-compact" : ""}">${lanesCard}${tabHtml}</div>`;
}
function goldSvg(g){
  if (!g || !g.diff || g.diff.length < 3) return "";
  const W = 640, H = 170, P = 26, n = g.diff.length - 1;
  const max = Math.max(1500, ...g.diff.map(Math.abs)) * 1.12;
  const X = i => P + (W - 2 * P) * i / n, Y = v => H / 2 - (H / 2 - 14) * v / max;
  const pts = g.diff.map((v, i) => `${X(i).toFixed(1)},${Y(v).toFixed(1)}`).join(" ");
  const area = `M${X(0)},${H / 2} L${pts.replace(/ /g, " L")} L${X(n)},${H / 2} Z`;
  const ICON = {dragon: "🐉", baron: "👑", herald: "◆", grubs: "•", atakhan: "✦", fb: "🩸"};
  const ev = g.events.map(e => `<g class="ge ${e.mine ? "mine" : "theirs"}" transform="translate(${X(Math.min(n, e.m)).toFixed(1)},${e.mine ? 12 : H - 12})">
      <title>${esc(T(EV_LBL[e.type] || e.type))} · ${Math.floor(e.m)}:${String(Math.round((e.m % 1) * 60)).padStart(2, "0")}</title>
      <text text-anchor="middle" dy="4">${ICON[e.type] || "•"}</text></g>`).join("");
  const ticks = [5, 10, 15, 20, 25, 30, 35, 40].filter(m => m < n).map(m => `<text class="gx" x="${X(m)}" y="${H - 2}" text-anchor="middle">${m}</text>`).join("");
  const last = g.diff[n];
  return `<div class="gg"><div class="gg-h">${esc(T("Goudverschil"))}<span class="${last >= 0 ? "st-w" : "st-l"}">${last >= 0 ? "+" : "−"}${Math.abs(last).toLocaleString(LOCALE)}</span>
      <small>${esc(T(g.approx ? "boven = jouw team voor · bijgehouden tijdens de game (waarde van de items)" : "boven = jouw team voor"))}</small></div>
    <svg viewBox="0 0 ${W} ${H}" preserveAspectRatio="none" class="gg-svg">
      <defs><linearGradient id="ggUp" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#3ddc97" stop-opacity=".45"/><stop offset=".5" stop-color="#3ddc97" stop-opacity="0"/>
        <stop offset=".5" stop-color="#e84057" stop-opacity="0"/><stop offset="1" stop-color="#e84057" stop-opacity=".45"/></linearGradient></defs>
      <line x1="${P}" x2="${W - P}" y1="${H / 2}" y2="${H / 2}" class="g0"/>
      <path d="${area}" fill="url(#ggUp)"/><polyline points="${pts}" class="gl"/>${ev}${ticks}</svg></div>`;
}
const EV_LBL = {dragon: "Dragon", baron: "Baron", herald: "Rift Herald", grubs: "Voidgrubs", atakhan: "Atakhan", fb: "First blood"};
const BADGE_META = {penta: ["Pentakill", "5 kills achter elkaar"], quadra: ["Quadrakill", "4 kills achter elkaar"],
  perfect: ["Perfecte game", "gewonnen zonder te sterven"], farmer: ["Farmmachine", "9+ CS per minuut"],
  comeback: ["Comeback", "gewonnen na 5k goud achter"], streak5: ["Op dreef", "5 wins op rij"],
  vision: ["Ziener", "2+ vision score per minuut"], carry: ["Carry", "KDA van 10 of meer"]};
function badgesHtml(list){
  if (!list || !list.length) return "";
  return `<div class="bd-row">${list.map((b, i) => `<span class="bd ${b}" style="--d:${300 + i * 140}ms" title="${esc(T((BADGE_META[b] || [])[1] || ""))}">
    <i>${BADGE_ICON[b] || "★"}</i>${esc(T((BADGE_META[b] || [b])[0]))}</span>`).join("")}</div>`;
}
const BADGE_ICON = {penta: "✋", quadra: "✌", perfect: "◇", farmer: "⚘", comeback: "↻", streak5: "🔥", vision: "◉", carry: "♛"};
let pgUser = "";
function pgSet(k){ pgUser = k; lpKeyPanel = inKey = null; if (lastS) renderLivePanel(lastS); }
function postPanelHtml(s){
  const r = s.report;
  if (!r) {
    const ps0 = s.post_state;
    if (ps0 && ps0.state === "none") return `<div class="in-card"><div class="in-h">${esc(T("Na de game"))}</div><div class="st-sub">${esc(ps0.why || "")}</div></div>`;
    return `<div class="in-card"><div class="in-h">${esc(T("Na de game"))}</div><div class="st-sub"><span class="mu-load">${esc(T("Fritz maakt je rapportkaart..."))}</span></div></div>`;
  }
  const ps = r.post;
  // --- uitslag: groot, met je plek in de game
  const lp = r.lp_state === "pending" ? `<span class="pg-lp wait">LP …</span>`
    : r.lp != null ? `<span class="pg-lp ${r.lp >= 0 ? "up" : "down"}">${r.lp >= 0 ? "+" : "−"}<span class="gr-count" data-to="${Math.abs(r.lp)}">${Math.abs(r.lp)}</span> LP</span>` : "";
  const ring = ps ? (() => {
    const f = Math.max(.04, Math.min(1, ps.score / 10)), C = 2 * Math.PI * 30;
    return `<div class="pg-ring ${ps.mvp ? "mvp" : ""}" title="${esc(T("Prestatiescore: schade, KDA, kill participation, goud, vision en objectives tegenover de rest van de game"))}">
      <svg viewBox="0 0 72 72"><circle cx="36" cy="36" r="30" class="bg"/><circle cx="36" cy="36" r="30" class="fg" style="stroke-dasharray:${(C * f).toFixed(1)} ${C.toFixed(1)}"/></svg>
      <div><b>${ps.mvp ? "MVP" : "#" + ps.rank}</b>${ps.mvp ? "" : `<small>${esc(T("van 10"))}</small>`}</div></div>`;
  })() : "";
  const sub = ps ? (ps.mvp ? T("Beste speler van de game") : ps.team_best ? T("Beste speler van je team") : TF("Prestatiescore {p0} van 10", fmtNum(ps.score, 1))) : "";
  const hero = `<div class="in-card pg-hero ${r.win ? "win" : "loss"}">
      <div class="pg-hero-art">${chImg(r.champ)}</div>
      <div class="pg-hero-main"><div class="pg-res">${esc(T(r.win ? "Winst" : "Verlies"))}</div>
        <div class="pg-meta"><span class="notr">${esc(r.name)}</span>${r.role ? " · " + esc(ROLE_NL[r.role] || "") : ""} · ${fmt(r.dur)}${r.queue ? " · " + esc(r.queue) : ""}</div>
        ${sub ? `<div class="pg-sub">${esc(sub)}</div>` : ""}</div>
      <div class="pg-kda notr">${r.k}<i>/</i><span class="st-l">${r.d}</span><i>/</i>${r.a}<small>KDA ${fmtNum(r.kda, 2)}</small></div>
      ${lp}${ring}</div>`;
  // --- tabbladen
  const tabs = [];
  if (ps && ps.duel && ps.duel.length) tabs.push(["duel", ps.opp ? TF("Jij vs {p0}", ps.opp.name) : T("Duel"), duelHtml(r, ps)]);
  if (ps) tabs.push(["hl", T("Hoogtepunten"), highlightsHtml(ps)]);
  tabs.push(["rep", T("Rapport"), `<div class="report pg-repbody">${r.change ? `<div class="gr-change ${r.change.kind}">${esc(r.change.text)}</div>` : ""}${badgesHtml(r.badges)}<div class="gr-rows">${reportHtml(r, false).split('<div class="gr-rows">').slice(1).join('<div class="gr-rows">')}</div>`]);
  tabs.push(["gold", T("Goudverloop"), r.gold ? goldSvg(r.gold)
    : r.gold_state === "none" ? `<div class="st-sub">${esc(T("Voor deze game heeft League geen goudverloop gegeven, en Fritz kon het tijdens de game niet bijhouden."))}</div>`
    : `<div class="st-sub gg-wait">${esc(T("De goudgrafiek komt eraan zodra de client de tijdlijn heeft..."))}</div>`]);
  const cur = tabs.some(t => t[0] === pgUser) ? pgUser : tabs[0][0];
  const body = `<div class="in-card in-tabs pg-tabs"><div class="it-bar">${tabs.map(([k, l]) => `<button data-k="${k}" class="${k === cur ? "on" : ""}" onclick="pgSet('${k}')">${esc(l)}</button>`).join("")}
      <span class="pg-close"><button class="btn sm" onclick="postGone=${esc(JSON.stringify(r.id))}; inKey=lpKeyPanel=null; renderLive(lastS)">${esc(T("Sluiten"))}</button></span></div>
    <div class="it-body">${tabs.map(([k, , h]) => `<div class="it-pane${k === cur ? " on" : ""}" data-k="${k}">${h}</div>`).join("")}</div></div>`;
  return `<div class="iv pg-v">${hero}${body}</div>`;
}
const PG_FMT = {kp: v => v + "%", cc: v => Math.round(v) + "s"};
function duelHtml(r, ps){
  const head = `<div class="dl-head"><div class="dl-side me">${chImg(r.champ)}<b class="notr">${esc(r.name)}</b></div>
      <div class="dl-score"><b>${ps.won}</b><span>–</span><b>${ps.duel.length - ps.won}</b><small>${esc(T("onderdelen gewonnen"))}</small></div>
      <div class="dl-side opp"><b class="notr">${esc(ps.opp ? ps.opp.name : "")}</b>${ps.opp ? chImg(ps.opp.champ) : ""}</div></div>`;
  const rows = ps.duel.map((x, i) => {
    const m = Math.max(x.me, x.opp) || 1, f = PG_FMT[x.k] || fmtK;
    const w = x.me > x.opp ? "me" : x.opp > x.me ? "opp" : "";
    return `<div class="dl-row ${w}" style="--d:${120 + i * 70}ms">
      <span class="dl-v me">${f(x.me)}</span>
      <span class="dl-bar me"><i style="--w:${(x.me / m * 100).toFixed(1)}%"></i></span>
      <span class="dl-l">${esc(x.label)}</span>
      <span class="dl-bar opp"><i style="--w:${(x.opp / m * 100).toFixed(1)}%"></i></span>
      <span class="dl-v opp">${f(x.opp)}</span></div>`;
  }).join("");
  return head + `<div class="dl-rows">${rows}</div>`;
}
function highlightsHtml(ps){
  const tiles = ps.highlights.map((h, i) => `<div class="hl-tile ${h.scope}" style="--d:${100 + i * 90}ms">
      <span class="hl-medal">${h.scope === "game" ? "★" : "✦"}</span><b>${(PG_FMT[h.k] || fmtK)(h.v)}</b>
      <span>${esc(h.label)}</span><small>${esc(T(h.scope === "game" ? "de beste van de game" : "de beste van je team"))}</small></div>`).join("");
  const share = [["dmg", T("van de schade van je team")], ["gold", T("van het goud van je team")], ["kp", T("kill participation")]]
    .map(([k, l], i) => `<div class="hl-share" style="--d:${300 + i * 90}ms"><div class="hl-pie" style="--p:${Math.min(100, ps.share[k])}"><b>${ps.share[k]}%</b></div><span>${esc(l)}</span></div>`).join("");
  return `<div class="hl-shares">${share}</div>${tiles ? `<div class="hl-grid">${tiles}</div>` : `<div class="st-sub">${esc(T("Deze keer was je op geen enkel onderdeel de beste van je team."))}</div>`}`;
}

// ---- Statistieken: doel en badges ----
const DIV_IDS = ["IV", "III", "II", "I"];
function goalHtml(d){
  const g = d.goal || {}, tiers = d.tier_ids || [];
  const tierSel = `<select class="inp" id="gl-tier"><option value="">${esc(T("Geen rank-doel"))}</option>${tiers.map((t, i) =>
    `<option value="${t}"${g.tier === t ? " selected" : ""}>${esc(d.tiers[i])}</option>`).join("")}</select>`;
  const divSel = `<select class="inp" id="gl-div">${DIV_IDS.map(x => `<option${(g.division || "IV") === x ? " selected" : ""}>${x}</option>`).join("")}</select>`;
  const form = `<div class="gl-form">${tierSel}${divSel}<input class="inp" id="gl-date" type="date" value="${esc(g.date || "")}" title="${esc(T("Uiterlijk op"))}">
      <label class="gl-cs">CS/min <input class="inp" id="gl-cs" type="number" min="3" max="14" step="0.5" value="${g.cs || ""}" placeholder="7"></label>
      <button class="btn sm" onclick="saveGoal()">${esc(T("Opslaan"))}</button></div>`;
  if (!g.tier) return `<div class="st-sub">${esc(T("Stel een doel in, bijvoorbeeld Platinum IV voor 1 januari. Fritz houdt bij hoe snel je erheen gaat."))}</div>${form}`;
  let prog = "";
  if (g.cur != null) {
    const steps = Math.max(1, Math.min(12, Math.ceil((g.left || 0) / 100)));
    const startAbs = g.target - steps * 100;
    const segs = Array.from({length: steps}, (_, i) => {
      const lo = startAbs + i * 100, f = Math.max(0, Math.min(1, (g.cur - lo) / 100));
      return `<span class="gl-seg"><i style="--w:${(f * 100).toFixed(0)}%"></i></span>`;
    }).join("");
    let eta = "";
    if (g.reached) eta = `<b class="st-w">${esc(T("Doel gehaald!"))}</b>`;
    else if (g.eta) {
      const when = new Date(g.eta * 1000), late = g.date && when > new Date(g.date + "T23:59:59");
      eta = `<span class="${late ? "st-l" : "st-w"}">${esc(TF("Met dit tempo: {p0}", when.toLocaleDateString(LOCALE, {day: "numeric", month: "long"})))}</span>${late ? ` <small>${esc(T("(na je deadline)"))}</small>` : ""}`;
    } else if (g.rate != null) eta = `<span class="st-l">${esc(T("Je LP gaat de laatste twee weken niet omhoog."))}</span>`;
    prog = `<div class="gl-head"><b>${esc(g.label)}</b>${g.date ? `<span class="st-sub">${esc(TF("voor {p0}", new Date(g.date).toLocaleDateString(LOCALE, {day: "numeric", month: "long"})))}</span>` : ""}
        <span class="gl-left">${g.reached ? "" : esc(TF("nog {p0} LP", g.left))}</span></div>
      <div class="gl-ladder">${segs}</div>
      <div class="gl-meta">${g.rate != null ? `<span>${esc(TF("{p0} LP per dag", (g.rate >= 0 ? "+" : "") + g.rate))}</span>` : `<span class="st-sub">${esc(T("Na een paar dagen spelen rekent Fritz je tempo uit."))}</span>`}${eta}</div>`;
  } else prog = `<div class="st-sub">${esc(T("Speel een ranked game, dan weet Fritz waar je staat."))}</div>`;
  return prog + form;
}
async function saveGoal(){
  const body = {tier: $("gl-tier").value, division: $("gl-div").value, date: $("gl-date").value, cs: $("gl-cs").value};
  try { await fetch("/api/goal", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"}, body: JSON.stringify(body)}); } catch (e) {}
  statsKey = null; loadStats();
}
function badgeWall(counts){
  return `<div class="bd-wall">${Object.keys(BADGE_META).map((b, i) => `<div class="bd-tile${counts[b] ? " got" : ""}" style="--d:${i * 60}ms" title="${esc(T(BADGE_META[b][1]))}">
      <i>${BADGE_ICON[b]}</i><b>${esc(T(BADGE_META[b][0]))}</b><small>${counts[b] ? "× " + counts[b] : esc(T(BADGE_META[b][1]))}</small></div>`).join("")}</div>`;
}

// ======== Champ select: ban-advies, teamsamenstelling, lane per fase, eigen lessen ========
function banAdviceHtml(b){
  if (!b || !b.items || !b.items.length) return "";
  return `<div class="mu-st">${esc(T("Ban-advies"))}<span> · ${esc(b.planned_name ? TF("voor jouw {p0}", b.planned_name) : T("op basis van je eigen games"))}</span></div>
    <div class="ba-list">${b.items.map((i, n) => `<div class="ba-item" style="--d:${n * 110}ms" data-side="enemy">${chImg(i.id)}<div><b class="notr">${esc(i.name)}</b><small>${esc(i.why)}</small></div></div>`).join("")}</div>`;
}
function compHtml(c){
  if (!c) return "";
  const bar = (t, lbl) => `<div class="cp-team ${t === c.mine ? "mine" : "theirs"}"><div class="cp-l">${esc(lbl)}</div>
      <div class="cp-dmg"><i class="ad" style="--w:${(t.ad * 100).toFixed(0)}%"></i><i class="ap" style="--w:${(t.ap * 100).toFixed(0)}%"></i></div>
      <div class="cp-nums"><span>AD ${Math.round(t.ad * 100)}%</span><span>AP ${Math.round(t.ap * 100)}%</span>
        <span>${esc(T("frontline"))} ${t.front}</span><span>CC ${t.cc}</span>${t.heal ? `<span>${esc(T("healing"))} ${t.heal}</span>` : ""}</div></div>`;
  const curve = ["vroeg", "midden", "laat"].map((ph, i) => {
    const a = c.mine.curve[i], b = c.theirs.curve[i], d = a - b;
    return `<div class="cv-col"><div class="cv-bars"><i class="mine" style="--h:${(a * 100).toFixed(0)}%"></i><i class="theirs" style="--h:${(b * 100).toFixed(0)}%"></i></div>
      <small class="${d > 0.04 ? "st-w" : d < -0.04 ? "st-l" : ""}">${esc(T(ph))}</small></div>`;
  }).join("");
  const word = c.curve_mine === c.curve_theirs ? TF("Beide teams zijn het sterkst in het {p0} van de game.", T(c.curve_mine === "vroeg" ? "begin" : c.curve_mine))
    : TF("Jouw team is het sterkst {p0}, de vijand {p1}.", T(CURVE_WHEN[c.curve_mine]), T(CURVE_WHEN[c.curve_theirs]));
  return `<div class="in-card in-comp"><div class="in-h">${esc(T("Teams"))}<span>${esc(T("schade, frontline, crowd control en wanneer elk team sterk is"))}</span></div>
      <div class="cp-wrap"><div>${bar(c.mine, T("Jouw team"))}${bar(c.theirs, T("Tegenstanders"))}</div>
        <div class="cv"><div class="cv-cols">${curve}</div><div class="cv-txt">${esc(word)}</div></div></div>
      ${c.advice.length ? `<ul class="mu-tips in-tips cp-adv">${c.advice.map(t => `<li>${esc(t)}</li>`).join("")}</ul>` : ""}</div>`;
}
const CURVE_WHEN = {vroeg: "vroeg in de game", midden: "in het midden van de game", laat: "laat in de game"};
function phasesHtml(m){
  const ph = m.phases || [], pers = m.personal || [];
  if (!ph.length && !pers.length) return "";
  const LBL = {"1-5": "Level\u00a01\u20115", "6": "Level\u00a06", item: T("Eerste item")};
  return `<div class="in-card in-phase"><div class="in-h">${esc(ph.length ? T("Lane per fase") : T("Jouw lessen"))}</div>
      ${ph.length ? `<ol class="ph-list">${ph.map((p, i) => `<li style="--d:${i * 110}ms"><span class="ph-t">${esc(LBL[p.phase] || p.phase)}</span><p>${esc(p.text)}</p></li>`).join("")}</ol>` : ""}
      ${pers.length ? `${ph.length ? `<div class="in-h sub">${esc(T("Jouw lessen"))}<span>${esc(T("uit je eigen games"))}</span></div>` : ""}
        <ul class="mu-tips in-tips ps-l">${pers.map(t => `<li>${esc(t)}</li>`).join("")}</ul>` : ""}</div>`;
}

// ---- Game-inzicht (champ select): winkans, alle lanes, gank-plan / vijandelijke jungler ----
let inKey = null;
const pctTxt = (v, d) => v == null ? "–" : `${(v * 100).toFixed(d == null ? 1 : d)}%`;
const sgnPct = v => `${v >= 0 ? "+" : "−"}${Math.abs(v * 100).toFixed(1)}%`;
function intelPart(x, m){
  const lane = m.lanes.find(l => l.me) || {};
  if (x.k === "lane") return TF("Jouw lane: {p0} vs {p1}", m.champ_name, lane.enemy_name || "?");
  if (x.k === "champ") return TF("{p0} als {p1} (OP.GG)", m.champ_name, ROLE_NL[m.role] || "");
  if (x.k === "team") return TF("Andere lanes ({p0})", x.n);
  if (x.k === "own") return TF("Jouw ervaring: {p0} games", x.n);
  return T("Synergie met je team");
}
let lastIntelState = null;
function renderIntel(s){
  lastIntelState = s;
  const el = $("intel");
  if (!el) return;
  const m = s.connected && s.phase === "ChampSelect" ? s.intel : null;
  const sgx = m && s.suggest && s.suggest.items && s.suggest.items.length ? s.suggest : null;
  const bax = m && s.banadv && s.banadv.items && s.banadv.items.length ? s.banadv : null;
  const meSlot = ((s.cs && s.cs.mine) || []).find(p => p.me);
  const banDone = !!(meSlot && meSlot.ban_state === "locked");
  const key = JSON.stringify([m, sgx, bax, banDone, LANG]);
  if (key === inKey) return;
  inKey = key;
  if (!m) { el.innerHTML = ""; el.classList.remove("on"); ivUser = ivAuto = ""; ivSeen = {}; return; }
  const p = m.pred;
  // 1. winkans
  const R = 36, C = 2 * Math.PI * R;
  const pv = p ? p.p : null, tone = pv == null ? "" : pv >= 0.52 ? "up" : pv <= 0.48 ? "down" : "even";
  const parts = p ? p.parts.map((x, i) => {
    const w = Math.min(50, Math.abs(x.d) * 500);
    return `<div class="in-pt" style="--d:${300 + i * 120}ms"><span class="in-pl">${esc(intelPart(x, m))}</span>
      <span class="in-pb"><i class="${x.d >= 0 ? "up" : "down"}" style="--w:${w.toFixed(1)}%"></i></span>
      <b class="${x.d >= 0 ? "st-w" : "st-l"}">${sgnPct(x.d)}</b></div>`;
  }).join("") : `<div class="in-pt in-msg"><span class="in-pl">${esc(T(m.loading ? "OP.GG-gegevens laden..." : "Nog te weinig gegevens voor een schatting."))}</span></div>`;
  const ring = cls => `<div class="in-ring ${tone} ${cls}"><svg viewBox="0 0 84 84"><circle class="bg" cx="42" cy="42" r="${R}"/>
        <circle class="fg" cx="42" cy="42" r="${R}" style="stroke-dasharray:${C.toFixed(1)}; stroke-dashoffset:${(C * (1 - (pv || 0))).toFixed(1)}"/></svg>
        <div class="in-rv"><b>${pv == null ? "–" : Math.round(pv * 100)}</b><small>%</small></div></div>`;
  // compact rondje rechts in de kop van 'Alle lanes'; de uitleg staat in het tabblad Winkans
  const winPill = `<button class="in-winpill ${tone}" onclick="ivSet('win')" title="${esc(T("Winkans"))}: ${esc(T("schatting van Fritz"))}">${ring("mini")}
      <span><b>${esc(T("Winkans"))}</b><small>${p ? esc(TF("zekerheid: {p0}", T(p.conf))) : esc(T("schatting van Fritz"))}</small></span></button>`;
  const predTab = `<div class="in-pred-tab">${ring("")}<div><div class="in-conf">${p ? esc(TF("zekerheid: {p0}", T(p.conf))) : esc(T("schatting van Fritz"))}</div>
      <div class="in-parts">${parts}</div></div></div>`;
  // 2. alle lanes
  const lbl = {win: "voordeel", even: "gelijk", lose: "lastig"};
  const rows = m.lanes.map((l, i) => {
    const prio = m.plan && m.plan.lanes.find(x => x.prio === 1 && (x.role === l.role || (x.role === "BOTTOM" && l.role === "UTILITY")));
    const bar = l.wr != null
      ? `<span class="in-bar ${l.state}"><i style="--w:${Math.max(4, Math.min(96, (l.wr - 0.4) / 0.2 * 100)).toFixed(1)}%"></i><em></em></span><b class="in-wr ${l.state}">${pctTxt(l.wr)}</b>`
      : `<span class="in-bar none"><em></em></span><b class="in-wr">${l.ally && l.enemy && m.loading ? `<span class="mu-load">…</span>` : "–"}</b>`;
    const unsure = l.prob != null && l.prob < 0.9 ? `<small class="in-prob${l.prob < 0.5 ? " low" : ""}" title="${esc(T("Hoe zeker Fritz is dat deze tegenstander in deze lane speelt"))}">${Math.round(l.prob * 100)}%</small>` : "";
    return `<div class="in-row${l.me ? " me" : ""}" style="--d:${120 + i * 80}ms" data-role="${l.role}">
      <span class="in-role">${ROLE_SHORT[l.role]}</span>
      <span class="in-al">${l.ally ? chImg(l.ally) : `<i class="in-q">?</i>`}<span class="notr">${esc(l.ally_name || "")}</span></span>
      <span class="in-mid">${bar}${l.state || prio ? `<span class="in-tags">${l.state ? `<small class="in-st ${l.state}">${esc(T(lbl[l.state]))}</small>` : ""}${prio ? `<small class="in-gank">${esc(T("gank hier"))}</small>` : ""}</span>` : ""}</span>
      <span class="in-en">${unsure}<span class="notr">${esc(l.enemy_name || "")}</span>${l.enemy ? chImg(l.enemy) : `<i class="in-q">?</i>`}</span></div>`;
  }).join("");
  // compacte strook: verschijnt vanzelf als een tabblad meer ruimte nodig heeft
  const strip = m.lanes.map(l => `<div class="in-sc ${l.state || ""}${l.me ? " me" : ""}" data-k="${l.role}"><span class="r">${ROLE_SHORT[l.role]}</span>
      ${l.ally ? chImg(l.ally) : `<i class="in-q">?</i>`}<b>${l.wr != null ? pctTxt(l.wr) : "–"}</b>${l.enemy ? chImg(l.enemy) : `<i class="in-q">?</i>`}</div>`).join("");
  const lanes = `<div class="in-card in-lanes"><div class="in-h in-lh"><span class="in-lt">${esc(T("Alle lanes"))}<span>${esc(T("OP.GG-winrate van je teamgenoot tegen zijn lane-tegenstander"))}</span></span>${winPill}</div>
    <div class="in-rows">${rows}</div><div class="in-strip">${strip}</div></div>`;
  // 3. jungle: gank-plan; anders: vijandelijke jungler
  let side = "";
  if (m.plan) {
    const nm = ids => ids.map(c => (m.lanes.find(l => l.ally === c) || {}).ally_name).filter(Boolean).join(" + ");
    const items = m.plan.lanes.map((x, i) => {
      const a = nm(x.allies), e = x.enemies.map(c => (m.lanes.find(l => l.enemy === c) || {}).enemy_name).filter(Boolean).join(" + ");
      const txt = !e ? TF("{p0}: tegenstander nog niet bekend.", a)
        : x.state === "win" ? TF("{p0} staat sterk tegen {p1}: een gank hier zet de lane op voorsprong.", a, e)
        : x.state === "lose" ? TF("{p0} heeft het lastig tegen {p1}: kom vroeg helpen voordat de lane wegloopt.", a, e)
        : x.state === "even" ? TF("Gelijke lane tegen {p0}: gank als ze ver naar voren staan.", e)
        : TF("Nog geen OP.GG-gegevens voor {p0} tegen {p1}.", a, e);
      const syn = x.syn != null ? `<small>${esc(TF("Jij + {p0} winnen samen {p1}", a, pctTxt(x.syn)))}</small>` : "";
      return `<li class="${x.state || ""}" style="--d:${250 + i * 120}ms"><span class="in-n">${x.prio}</span>
        <div><b>${esc(ROLE_NL[x.role] || x.role)}${x.prio === 1 && x.state ? ` · ${esc(T("eerst hier"))}` : ""}</b><p>${esc(txt)}</p>${syn}
        ${(x.notes || []).map(n => `<small class="in-note">${esc(n)}</small>`).join("")}</div></li>`;
    }).join("");
    const ej = m.lanes.find(l => l.role === "JUNGLE") || {};
    const duel = !m.plan.duel || !ej.enemy_name ? "" : `<div class="in-duel ${m.plan.duel}">${chImg(ej.enemy)}<p>${esc(
      m.plan.duel === "win" ? TF("Jij bent sterker dan {p0}: invaden en counterjungle kan lonen.", ej.enemy_name)
      : m.plan.duel === "lose" ? TF("{p0} wint het 1-tegen-1: ward je buffs en vermijd vroege gevechten in je jungle.", ej.enemy_name)
      : TF("Jungle-duel tegen {p0} is gelijk: speel mee met je laners.", ej.enemy_name))}</p></div>`;
    side = `<div class="in-card in-side"><div class="in-h">${esc(T("Gank-plan"))}<span>${esc(T("waar je ganks het meest opleveren"))}</span></div>
      ${items ? `<ol class="in-plan">${items}</ol>` : `<div class="mu-none">${esc(T("Wachten op meer picks..."))}</div>`}${duel}</div>`;
  } else {
    const ej = m.enemy_jg, myJg = m.lanes.find(l => l.role === "JUNGLE") || {};
    const tips = (m.jg_tips || []).map((t, i) => `<li style="--d:${i * 120}ms" title="${esc(t)}">${esc(t)}</li>`).join("");
    side = `<div class="in-card in-side"><div class="in-h">${esc(T("Jungle"))}<span>${esc(T("wie komt er ganken?"))}</span></div>
      ${ej ? `<div class="in-jg">${chImg(ej.champ)}<div><small>${esc(T("Vijandelijke jungler"))}</small><b class="notr">${esc(ej.name)}</b></div></div>
        ${tips ? `<ul class="mu-tips in-tips">${tips}</ul>` : m.loading ? "" : `<div class="mu-none">${esc(T("Geen tips gevonden."))}</div>`}`
        : `<div class="mu-none">${esc(T("De vijandelijke jungler is nog niet bekend."))}</div>`}
      ${myJg.ally && myJg.syn != null ? `<div class="in-syn">${chImg(myJg.ally)}<p>${esc(TF("Jij + {p0} winnen samen {p1}", myJg.ally_name, pctTxt(myJg.syn)))}</p></div>` : ""}</div>`;
  }
  const tabs = [];
  if (sgx) tabs.push(["sug", T("Suggesties"), `<div class="it-mu">${suggestHtml(sgx)}</div>`]);
  if (bax) tabs.push(["ban", T("Ban-advies"), `<div class="it-mu">${banAdviceHtml(bax)}</div>`]);
  if (m.plan) tabs.push(["plan", T("Gank-plan"), side]);
  const ph = phasesHtml(m);
  if (ph) tabs.push(["phase", T((m.phases || []).length ? "Lane per fase" : "Jouw lessen"), ph]);
  if (m.comp) tabs.push(["comp", T("Teams"), compHtml(m.comp)]);
  if (!m.plan) tabs.push(["jungle", T("Jungle"), side]);
  tabs.push(["win", T("Winkans"), predTab]);
  // Welk tabblad: wat jij aanklikte blijft staan. Anders kiest Fritz één keer een begin-tabblad en blijft
  // daarbij; alleen als dat tabblad verdwijnt (bijv. ban-advies na de ban-fase) gaat hij naar het volgende.
  const has = k => tabs.some(t => t[0] === k);
  if (ivAuto === "ban" && banDone) ivAuto = "";          // jouw ban is gedaan: door naar het volgende
  let want = ivUser && has(ivUser) ? ivUser : ivAuto && has(ivAuto) ? ivAuto : "";
  if (!want) {
    want = ["sug", banDone ? "" : "ban", "plan", "phase", "comp", "jungle", "win"].find(k => k && has(k)) || (tabs[0] && tabs[0][0]);
    ivAuto = want;
  }
  ivTab = want;
  // nieuwe info in een ander tabblad: rustig een stipje op dat tabblad, niet erheen springen
  for (const [k, , h] of tabs) if (k === ivTab || !(k in ivSeen)) ivSeen[k] = h;
  const fresh = k => k !== ivTab && ivSeen[k] !== tabs.find(t => t[0] === k)[2] && k !== "win";
  const tabHtml = `<div class="in-card in-tabs"><div class="it-bar">${tabs.map(([k, l]) => `<button data-k="${k}" class="${k === ivTab ? "on" : ""}${fresh(k) ? " fresh" : ""}" onclick="ivSet('${k}')">${esc(l)}</button>`).join("")}</div>
    <div class="it-body">${tabs.map(([k, , h]) => `<div class="it-pane${k === ivTab ? " on" : ""}" data-k="${k}">${h}</div>`).join("")}</div></div>`;
  morph(el, `<div class="iv${ivCompact ? " iv-compact" : ""}">${lanes}${tabHtml}</div>`);
  el.classList.add("on");
  requestAnimationFrame(autoFit);
}

function renderMatchup(s){
  const ph = s.connected ? s.phase : null;
  const inCs = ph === "ChampSelect";
  const m = inCs && !s.intel ? s.matchup : null, sg = inCs ? s.suggest : null, ba = inCs ? s.banadv : null;
  const key = JSON.stringify([m, sg, ba, !!s.intel, LANG]);
  if (key === muKey) return;
  muKey = key;
  const el = $("mu");
  let h = "";
  if (m) {
    const wr = m.loading ? `<span class="mu-load">${esc(T("laden..."))}</span>`
      : m.wr != null ? `<b class="${m.wr >= .5 ? "st-w" : "st-l"}">${(m.wr * 100).toFixed(1)}%</b>` : `<b class="st-sub">–</b>`;
    const tips = m.tips && m.tips.length
      ? `<ul class="mu-tips">${m.tips.map((t, i) => `<li style="--d:${i * 120}ms" title="${esc(t)}">${esc(t)}</li>`).join("")}</ul>`
      : m.loading ? "" : `<div class="mu-none">${esc(T("Geen tips gevonden voor deze matchup."))}</div>`;
    const sure = m.prob != null && m.prob < .9 ? ` · ${Math.round(m.prob * 100)}% ${esc(ROLE_NL[m.role] || "")}` : "";
    h = `<div class="mu-h">${chImg(m.champ)}<span class="mu-x">vs</span><span class="mu-opp">${chImg(m.opp)}</span>
        <div class="mu-tt"><div class="mu-t"><span class="notr">${esc(m.champ_name)}</span> vs <span class="notr">${esc(m.opp_name)}</span></div>
        <div class="mu-s">${esc(T(m.type))}${sure}</div></div></div>
      <div class="mu-chips">
        <span class="mu-chip" title="${esc(T("Winrate van jouw champion tegen deze tegenstander (OP.GG)"))}"><i>OP.GG</i>${wr}</span>
        <span class="mu-chip"><i>${esc(TF("Jij vs {p0}", m.opp_name))}</i><b>${recTxt(m.vs)}</b></span>
        <span class="mu-chip"><i>${esc(TF("Jij als {p0}", m.champ_name + " " + (ROLE_NL[m.role] || "")))}</i><b>${recTxt(m.champ_rec)}</b></span>
      </div>${tips}`;
  } else if (s.intel) {
    h = "";        // er is game-inzicht: suggesties en ban-advies staan dan als tabblad in de middenkolom
  } else if (sg && sg.items && sg.items.length) {
    h = `<div class="mu-st">${esc(TF("Suggesties voor {p0}", ROLE_NL[sg.role] || ""))}<span> · ${esc(T("klik om te hoveren, locken doe je zelf"))}</span></div>
      <div class="sg-list">${sg.items.map((i, n) => `<button class="sg" style="--d:${n * 110}ms" onclick="hoverSuggest(${i.id}, this)">${chImg(i.id)}
        <div><b class="notr">${esc(i.name)}</b><small>${esc(i.reason)}</small></div></button>`).join("")}</div>`;
  } else if (ba && ba.items && ba.items.length) {
    h = banAdviceHtml(ba);
  }
  morph(el, h);
  el.classList.toggle("on", !!h);
}
async function suggestHtml(sg){
  return `<div class="mu-st">${esc(TF("Suggesties voor {p0}", ROLE_NL[sg.role] || ""))}<span> · ${esc(T("klik om te hoveren, locken doe je zelf"))}</span></div>
    <div class="sg-list">${sg.items.map((i, n) => `<button class="sg" style="--d:${n * 110}ms" onclick="hoverSuggest(${i.id}, this)">${chImg(i.id)}
      <div><b class="notr">${esc(i.name)}</b><small>${esc(i.reason)}</small></div></button>`).join("")}</div>`;
}
async function hoverSuggest(id, btn){
  document.querySelectorAll(".sg").forEach(b => b.classList.toggle("on", b === btn));
  try { await fetch("/api/hover", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"}, body: JSON.stringify({champ: id})}); } catch (e) {}
}

// ---- rapportkaart ----
const fmtNum = (v, d) => v == null ? "–" : Number(v).toLocaleString(LOCALE, {maximumFractionDigits: d, minimumFractionDigits: d});
function reportHtml(r, close, withGold){
  const c = r.cmp;
  const base = !c ? "" : c.base === "champ" ? TF("jouw gemiddelde op {p0}", r.name)
    : c.base === "role" ? TF("jouw gemiddelde als {p0}", ROLE_NL[r.role] || "") : T("jouw gemiddelde");
  const rows = [["KDA", r.kda, c && c.kda, 2], ["CS/min", r.cs_min, c && c.cs_min, 1],
                [T("Vision/min"), r.vis_min, c && c.vis_min, 2], [T("Schade/min"), r.dmg_min, c && c.dmg_min, 0]];
  const bars = rows.filter(x => x[1] != null).map(([lbl, v, avg, d], i) => {
    const max = Math.max(v, avg || 0) * 1.18 || 1;
    const diff = avg != null ? v - avg : null;
    const cls = diff == null ? "" : diff >= 0 ? "up" : "down";
    const dtxt = diff == null ? "" : `${diff >= 0 ? "▲ +" : "▼ −"}${fmtNum(Math.abs(diff), d)}`;
    return `<div class="gr-row" style="--d:${200 + i * 110}ms"><span class="gr-l">${esc(lbl)}</span>
      <span class="gr-bar"><i class="${cls}" style="--w:${(v / max * 100).toFixed(1)}%"></i>${avg != null ? `<b style="left:${(avg / max * 100).toFixed(1)}%" title="${esc(base)}: ${fmtNum(avg, d)}"></b>` : ""}</span>
      <span class="gr-v">${fmtNum(v, d)}</span><span class="gr-d ${cls}">${dtxt}</span></div>`;
  }).join("");
  const lp = r.lp_state === "pending" ? `<span class="gr-lp wait">LP …</span>`
    : r.lp != null ? `<span class="gr-lp ${r.lp >= 0 ? "up" : "down"}">${r.lp >= 0 ? "+" : "−"}<span class="gr-count" data-to="${Math.abs(r.lp)}">${Math.abs(r.lp)}</span> LP</span>` : "";
  return `<div class="gr-head">${chImg(r.champ)}
      <div><div class="gr-res ${r.win ? "st-w" : "st-l"}">${r.win ? T("Winst") : T("Verlies")}</div>
        <div class="gr-meta"><span class="notr">${esc(r.name)}</span>${r.role ? " · " + esc(ROLE_NL[r.role] || "") : ""} · ${fmt(r.dur)}${r.queue ? " · " + esc(r.queue) : ""}</div></div>
      <div class="gr-kda notr">${r.k} / <span class="st-l">${r.d}</span> / ${r.a}</div>
      <div class="sp"></div>${lp}${r.rank ? `<span class="gr-rank notr">${esc(r.rank)}</span>` : ""}
      ${close ? `<button class="gr-x" onclick="dismissReport()" title="${esc(T("Sluiten"))}">×</button>` : ""}</div>
    ${r.change ? `<div class="gr-change ${r.change.kind}">${esc(r.change.text)}</div>` : ""}${badgesHtml(r.badges)}
    <div class="gr-rows">${bars}</div>
    <div class="gr-foot">${c ? esc(TF("Streepje = {p0} ({p1} games)", base, c.n)) : esc(T("Nog geen eerdere games om mee te vergelijken."))}</div>${withGold && r.gold ? `<div class="gr-gold">${goldSvg(r.gold)}</div>` : ""}`;
}
function countUp(root){
  root.querySelectorAll(".gr-count").forEach(el => {
    const to = +el.dataset.to, t0 = performance.now();
    if (REDUCED || !to) return;
    (function step(t){ const k = Math.min(1, (t - t0) / 900); el.textContent = Math.round(to * (1 - Math.pow(1 - k, 3))); if (k < 1) requestAnimationFrame(step); })(t0);
  });
}
let reportKey = null, reportGone = null;
function renderReport(s){
  const ph = s.connected ? s.phase : null;
  const r = s.report;
  const show = !!r && !["ChampSelect", "GameStart", "InProgress", "Reconnect"].includes(ph) && reportGone !== r.id;
  const key = show ? JSON.stringify([r, LANG]) : null;
  if (key === reportKey) return;
  const fresh = show && (!reportKey || JSON.parse(reportKey)[0].id !== r.id);
  reportKey = key;
  const el = $("report");
  el.style.display = show ? "" : "none";
  if (!show) return;
  el.innerHTML = reportHtml(r, true);
  if (fresh) { el.classList.remove("in"); void el.offsetWidth; el.classList.add("in"); }
  countUp(el);
}
async function dismissReport(){
  const r = JSON.parse(reportKey || "null");
  reportGone = r && r[0] ? r[0].id : null;
  reportKey = null;
  $("report").style.display = "none";
  try { await fetch("/api/report-dismiss", {method: "POST", headers: {"X-Token": TOKEN}}); } catch (e) {}
}

// ---- LP-grafiek ----
let lpRange = 30, lastStatsData = null;
function setLpRange(d){ lpRange = d; if (lastStatsData) $("lp-chart").innerHTML = lpChart(lastStatsData); }
function rankLabel(tiers, p){ const t = tiers[["IRON","BRONZE","SILVER","GOLD","PLATINUM","EMERALD","DIAMOND","MASTER","GRANDMASTER","CHALLENGER"].indexOf(p.tier)] || p.tier; return `${t}${p.div && p.abs < 2800 ? " " + p.div : ""} · ${p.lp} LP`; }
function lpChart(d){
  const tiers = d.tiers || [];
  const all = (d.lp || []).map(p => Object.assign({}, p, {ms: p.t * 1000}));
  const btns = [[7, "7 dagen"], [30, "30 dagen"], [0, "Alles"]].map(([v, l]) =>
    `<button class="${lpRange === v ? "on" : ""}" onclick="setLpRange(${v})">${esc(T(l))}</button>`).join("");
  if (all.length < 2) {
    const cur = all[0] ? `<div class="lp-now">${esc(rankLabel(tiers, all[0]))}</div>` : "";
    return `<div class="lp-empty">${cur}<div class="st-sub">${esc(T("Fritz houdt vanaf nu je LP bij. Na een paar ranked games verschijnt hier je grafiek."))}</div></div>`;
  }
  const now = Date.now(), from = lpRange ? now - lpRange * 864e5 : all[0].ms;
  let pts = all.filter(p => p.ms >= from);
  const before = all.filter(p => p.ms < from).pop();
  if (before) pts.unshift(Object.assign({}, before, {ms: from, carry: true}));
  if (!pts.length) pts = [Object.assign({}, all[all.length - 1], {ms: from, carry: true})];
  pts.push(Object.assign({}, pts[pts.length - 1], {ms: now, carry: true}));
  const W = 1000, H = 240, L = 92, R = 18, TP = 16, B = 28;
  const t0 = pts[0].ms, t1 = now;
  const vs = pts.map(p => p.abs);
  let lo = Math.min(...vs), hi = Math.max(...vs);
  const pad = Math.max(30, (hi - lo) * .18); lo -= pad; hi += pad;
  const X = t => L + (t - t0) / Math.max(1, t1 - t0) * (W - L - R), Y = v => TP + (hi - v) / Math.max(1, hi - lo) * (H - TP - B);
  let grid = "";
  const DIVS = ["IV", "III", "II", "I"];
  for (let v = Math.ceil(lo / 100) * 100; v <= hi; v += 100) {
    if (v > 2800) break;
    const tierLine = v % 400 === 0;
    if (!tierLine && hi - lo > 1000) continue;
    const ti = Math.min(Math.floor(v / 400), 7);
    const lbl = v >= 2800 ? tiers[7] || "Master" : `${tiers[ti] || ""} ${DIVS[(v % 400) / 100]}`;
    grid += `<line x1="${L}" x2="${W - R}" y1="${Y(v)}" y2="${Y(v)}" class="${tierLine ? "lp-tl" : "lp-dl"}"/>
      <text x="${L - 8}" y="${Y(v) + 4}" text-anchor="end" class="${tierLine ? "lp-tt" : "lp-dt"}">${esc(lbl)}</text>`;
  }
  let path = `M${X(pts[0].ms).toFixed(1)},${Y(pts[0].abs).toFixed(1)}`;
  for (let i = 1; i < pts.length; i++) path += ` L${X(pts[i].ms).toFixed(1)},${Y(pts[i].abs).toFixed(1)}`;
  const area = `${path} L${X(now).toFixed(1)},${H - B} L${X(t0).toFixed(1)},${H - B} Z`;
  let marks = "", lastLabelX = -1e9;
  for (let i = 0; i < pts.length; i++) {
    const p = pts[i], prev = pts[i - 1];
    if (p.carry && i) continue;
    const when = new Date(p.ms).toLocaleString(LOCALE, {day: "numeric", month: "short", hour: "2-digit", minute: "2-digit"});
    let cls = "lp-pt", r = 3, label = "";
    if (prev && !p.carry) {
      if (p.tier !== prev.tier) { cls = p.abs > prev.abs ? "lp-promo big" : "lp-demo big"; r = 7; label = p.abs > prev.abs ? T("Promotie") : T("Degradatie"); }
      else if (p.div !== prev.div) { cls = p.abs > prev.abs ? "lp-promo" : "lp-demo"; r = 5; label = p.abs > prev.abs ? T("Promotie") : T("Degradatie"); }
    }
    marks += `<circle cx="${X(p.ms).toFixed(1)}" cy="${Y(p.abs).toFixed(1)}" r="${r}" class="${cls}"><title>${esc(when)} · ${esc(rankLabel(tiers, p))}${label ? " · " + esc(label) : ""}</title></circle>`;
    if (r === 7 && X(p.ms) - lastLabelX > 110 && (lastLabelX = X(p.ms))) marks += `<text x="${X(p.ms).toFixed(1)}" y="${(Y(p.abs) + (p.abs > prev.abs ? -13 : 22)).toFixed(1)}" text-anchor="middle" class="${cls.split(" ")[0]}-t">${p.abs > prev.abs ? "▲" : "▼"} ${esc(tiers[["IRON","BRONZE","SILVER","GOLD","PLATINUM","EMERALD","DIAMOND","MASTER","GRANDMASTER","CHALLENGER"].indexOf(p.tier)] || p.tier)}</text>`;
  }
  const dl = ms => new Date(ms).toLocaleDateString(LOCALE, {day: "numeric", month: "short"});
  const lastP = all[all.length - 1], diff = lastP.abs - pts[0].abs;
  return `<div class="lp-top"><div class="lp-now">${esc(rankLabel(tiers, lastP))}</div>
      <span class="lp-diff ${diff >= 0 ? "st-w" : "st-l"}">${diff >= 0 ? "+" : "−"}${Math.abs(diff)} LP</span><div class="sp"></div><div class="lp-btns">${btns}</div></div>
    <svg class="lp-svg" viewBox="0 0 ${W} ${H}" preserveAspectRatio="none">
      <defs><linearGradient id="lpg" x1="0" y1="0" x2="0" y2="1"><stop offset="0" style="stop-color:rgb(var(--acc2)); stop-opacity:.35"/><stop offset="1" style="stop-color:rgb(var(--acc2)); stop-opacity:0"/></linearGradient></defs>
      ${grid}<path d="${area}" fill="url(#lpg)"/><path d="${path}" class="lp-line"/>${marks}
      <text x="${L}" y="${H - 8}" class="lp-dt">${esc(dl(t0))}</text><text x="${W - R}" y="${H - 8}" text-anchor="end" class="lp-dt">${esc(T("nu"))}</text>
    </svg>`;
}

// ---- kleuraccent uit de splash art van je champion ----
let accentFor = null;
function dominantColor(img){
  const c = document.createElement("canvas"), w = 64, h = 36;
  c.width = w; c.height = h;
  const g = c.getContext("2d");
  g.drawImage(img, 0, 0, w, h);
  let px;
  try { px = g.getImageData(0, 0, w, h).data; } catch (e) { return null; }
  const bins = Array.from({length: 24}, () => [0, 0, 0, 0]);
  for (let i = 0; i < px.length; i += 4) {
    const r = px[i], gg = px[i + 1], b = px[i + 2];
    const mx = Math.max(r, gg, b), mn = Math.min(r, gg, b), sat = mx ? (mx - mn) / mx : 0, val = mx / 255;
    if (sat < .28 || val < .3) continue;
    let hue;
    if (mx === r) hue = ((gg - b) / (mx - mn)) % 6; else if (mx === gg) hue = (b - r) / (mx - mn) + 2; else hue = (r - gg) / (mx - mn) + 4;
    const bi = (Math.floor(((hue * 60) + 360) % 360 / 15)) % 24, wt = sat * sat * val;
    bins[bi][0] += wt; bins[bi][1] += r * wt; bins[bi][2] += gg * wt; bins[bi][3] += b * wt;
  }
  const best = bins.reduce((a, x) => x[0] > a[0] ? x : a);
  if (best[0] < 4) return null;
  let rgb = [best[1], best[2], best[3]].map(v => v / best[0]);
  const m = Math.max(...rgb) || 1;
  return rgb.map(v => Math.round(Math.min(255, v * 235 / m)));
}
function updateAccent(s){
  const ph = s.connected ? s.phase : null;
  const want = s.accent && s.my_champ && ["ChampSelect", "GameStart", "InProgress", "Reconnect", "WaitingForStats", "PreEndOfGame", "EndOfGame"].includes(ph) ? s.my_champ : null;
  if (want === accentFor) return;
  accentFor = want;
  if (!want) { document.body.classList.remove("accent"); return; }
  const img = new Image();
  img.onload = () => {
    if (accentFor !== want) return;
    const rgb = dominantColor(img);
    if (!rgb) return;
    document.documentElement.style.setProperty("--acc", rgb.join(","));
    document.body.classList.add("accent");
  };
  img.src = `/splash/${want}?v=${AV}`;
}

// ======== Statistieken ========
let statsAt = 0;
const ROLE_LBL = {TOP: "Top", JUNGLE: "Jungle", MIDDLE: "Mid", BOTTOM: "Bot", UTILITY: "Support", ALL: "Alle rollen"};
const pct = (w, n) => n ? Math.round(w * 100 / n) : 0;
let statsScope = (() => { try { return localStorage.getItem("fritz_scope") || "all"; } catch (e) { return "all"; } })();
let profKey = null, recKey = null;
async function loadStats(){
  statsAt = Date.now();
  try { renderStats(await (await fetch("/api/stats?scope=" + statsScope, {cache: "no-store"})).json()); } catch (e) {}
}
function setScope(s){
  statsScope = s;
  try { localStorage.setItem("fritz_scope", s); } catch (e) {}
  document.querySelectorAll("#pf-scope button").forEach(b => b.classList.toggle("on", b.dataset.k === s));
  const m = $("pf-main"); if (m) m.classList.add("pf-dim-out");
  loadStats();
}
// ---- Profiel: speelstijl, wist je dat, wanneer je wint, met/tegen wie, records ----
const PF_EMB = {carry: "✸", fighter: "⚔", wall: "⬢", brain: "◎", survivor: "❖", objective: "♜"};
const txtIc = c => c + "\uFE0E";            // altijd als tekensymbool, nooit als gekleurde emoji
function pfCols(list, label, best){
  const ok = list.filter(b => b.n >= 3);
  const top = ok.length ? Math.max(...ok.map(b => b.wr)) : null;
  return `<div class="pf-cols">${list.map(b => {
      const has = b.n >= 3, c = !has ? "120,120,120" : b.wr >= 50 ? "61,220,151" : "232,64,87";
      return `<div class="pf-col${has ? "" : " none"}${has && b.wr === top && best ? " best" : ""}" style="--c:${c}; --h:${has ? Math.max(4, b.wr) : 18}" title="${b.n} games">
        <b>${has ? b.wr + "%" : "–"}</b><i></i></div>`;
    }).join("")}</div>
    <div class="pf-xl">${list.map(b => `<span>${esc(label(b.k))}<small>${b.n}</small></span>`).join("")}</div>`;
}
function pfPeople(list, kind){
  if (!list || !list.length) return `<div class="pf-none">${esc(T(kind === "duos" ? "Nog niemand met wie je vaker samen speelde." : "Nog te weinig games (minstens 3 met dezelfde champion)."))}</div>`;
  return list.map(v => {
    const wr = pct(v.wins, v.games), lose = wr < 50;
    return `<div class="pf-row${lose ? " lose" : ""}">${v.champ ? chImg(v.champ) : "<span></span>"}
      <span class="n notr">${esc(v.name)}<small>${v.games} ${esc(T("games"))} · ${v.wins}-${v.games - v.wins}</small></span>
      <em><i style="--w:${wr}%"></i></em><b class="${lose ? "r" : "g"}">${wr}%</b></div>`;
  }).join("");
}
function renderProfile(p){
  const main = $("pf-main"), recBox = $("pf-rec");
  if (!main) return;
  const key = JSON.stringify([Object.assign({}, p, {records: null}), LANG]);
  if (key !== profKey) {
    const first = profKey === null;
    profKey = key;
    main.classList.remove("pf-dim-out");
    main.classList.toggle("st-anim", first);
    morph(main, profileHtml(p));
    if (first) countUp(main);
  }
  const rk = JSON.stringify([p.records || [], LANG]);
  if (rk !== recKey) {
    recKey = rk;
    recBox.innerHTML = recordsHtml(p.records || []);
    artFits(recBox);
  }
}
function profileHtml(p){
  const scope = [["all", T("Alle games")], ["ranked", "Ranked Solo/Duo"], ["30d", T("30 dagen")]];
  const run = p.pending > 0;
  const bar = `<div class="pf-bar">
      <div class="pf-status">${p.n ? `<span><b>${p.n}</b> ${esc(T("games"))} · <b>${p.rich}</b> ${esc(T("geanalyseerd"))}</span>` : ""}
        ${run ? `<span class="pf-prog run"><i style="--w:${pct(p.rich, p.rich + p.pending)}%"></i></span><span>${esc(T("Fritz analyseert de rest op de achtergrond"))}</span>` : ""}</div>
      <div class="st-seg" id="pf-scope">${scope.map(([k, l]) => `<button data-k="${k}" class="${statsScope === k ? "on" : ""}" onclick="setScope('${k}')">${esc(l)}</button>`).join("")}</div></div>`;
  if (!p.n) return bar + `<div class="pf-wait"><div><b>${esc(T("Nog geen games"))}</b>${esc(T("Speel een paar games op Summoner's Rift, dan laat Fritz hier zien wat voor speler je bent."))}</div></div>`;
  const o = p.overview || {};
  // speelstijl
  let style;
  if (p.style) {
    const dims = p.style.dims.slice(), ranked = dims.slice().sort((a, b) => b.pct - a.pct);
    const hi = new Set(ranked.slice(0, 3).map(d => d.key)), lo = new Set(ranked.slice(-2).map(d => d.key));
    style = `<div class="pf-style">
      <div class="pf-arch"><svg class="pf-emb" viewBox="0 0 100 100"><polygon points="50,4 90,27 90,73 50,96 10,73 10,27"/><polygon points="50,14 81,32 81,68 50,86 19,68 19,32"/>
        <text x="50" y="52">${txtIc(PF_EMB[p.style.key] || "✦")}</text></svg>
        <div class="pf-eye">${esc(T("Jouw speelstijl"))}</div>
        <div class="pf-title">${esc(p.style.title)}</div>
        <div class="pf-desc">${esc(p.style.desc)}</div>
        <div class="pf-also">${esc(T("met een vleugje"))} <b>${esc(p.style.also)}</b></div>
        <div class="pf-kpis">
          <div class="pf-kpi"><b class="gr-count" data-to="${o.games}">${o.games}</b><span>${esc(T("games"))}</span></div>
          <div class="pf-kpi ${o.wr >= 50 ? "g" : "r"}"><b>${o.wr}%</b><span>${esc(T("Winrate"))}</span></div>
          <div class="pf-kpi"><b>${fmtNum(o.kda, 2)}</b><span>KDA</span></div>
          <div class="pf-kpi"><b>${o.kp != null ? o.kp + "%" : "–"}</b><span>${esc(T("Kill part."))}</span></div>
          <div class="pf-kpi"><b class="gr-count" data-to="${o.hours}">${o.hours}</b><span>${esc(T("uur"))}</span></div>
        </div></div>
      <div class="st-panel pf-dims"><div class="pf-dh"><b>${esc(T("Jij vs. je lobby"))}</b><span class="st-sub">${esc(T("je gemiddelde plek tussen de 10 spelers (1 = beste)"))}</span></div>
        ${dims.map(d => `<div class="pf-dim${hi.has(d.key) ? " hi" : lo.has(d.key) ? " lo" : ""}"><span class="l">${esc(d.label)}</span>
          <span class="pf-trk">${"<span></span>".repeat(10)}<i style="--w:${Math.max(3, d.pct)}%; width:${Math.max(3, d.pct)}%"></i></span>
          <span class="v">#${fmtNum(d.place, 1)}</span><span class="t">${esc(TF("top 2: {p0}%", d.top))}</span></div>`).join("")}
      </div></div>`;
  } else {
    style = run ? `<div class="pf-wait"><span class="pf-prog run" style="width:160px"><i style="--w:${pct(p.rich, p.rich + p.pending)}%"></i></span>
      <div><b>${esc(T("Je speelstijl wordt berekend"))}</b>${esc(T("Fritz haalt je games één voor één op en vergelijkt je met de andere 9 spelers. Na 3 games zie je hier je profiel."))}</div></div>`
      : `<div class="pf-wait"><div><b>${esc(T("Jouw speelstijl"))}</b>${esc(T("Zodra Fritz 3 complete games van je heeft kunnen ophalen, zie je hier wat voor speler je bent."))}</div></div>`;
  }
  // wist je dat
  const cards = (p.cards || []).length ? `<div class="pf-cards">${p.cards.map((c, i) => `
      <div class="pf-card ${c.tone}" style="--d:${i * 60}ms"><span class="ic">${txtIc(c.icon)}</span>
        <div class="big notr">${esc(c.big)}</div><div class="tt">${esc(c.title)}</div><div class="sb">${esc(c.sub)}</div>
        ${c.bars && c.bars.length ? `<div class="pf-vs">${c.bars.map(b => `<div><span>${esc(b.l)}</span><em><i style="--w:${b.v}%; width:${b.v}%"></i></em><b>${b.v}%</b></div>`).join("")}</div>` : ""}
      </div>`).join("")}</div>`
    : `<div class="pf-wait"><div><b>${esc(T("Nog even spelen"))}</b>${esc(T("Na een stuk of tien games vindt Fritz de eerste patronen in je spel."))}</div></div>`;
  // wanneer win je
  const w = p.when || {};
  const dayL = k => T(["Ochtend", "Middag", "Avond", "Nacht"][k]);
  const wkL = k => new Date(2024, 0, 1 + k).toLocaleDateString(LOCALE, {weekday: "short"}).replace(".", "");
  const sesL = k => k >= 5 ? "5+" : String(k);
  const lenL = k => ["<25", "25-30", "30-35", "35+"][k];
  const when = `<div class="pf-when">
      <div class="st-panel pf-chart"><div class="ct">${esc(T("Dagdeel"))}</div>${pfCols(w.day || [], dayL, true)}</div>
      <div class="st-panel pf-chart"><div class="ct">${esc(T("Dag van de week"))}</div>${pfCols(w.week || [], wkL, true)}</div>
      <div class="st-panel pf-chart"><div class="ct">${esc(T("Game in je sessie"))}</div>${pfCols(w.session || [], sesL, true)}</div>
      <div class="st-panel pf-chart"><div class="ct">${esc(T("Lengte (minuten)"))}</div>${pfCols(w.length || [], lenL, true)}</div></div>`;
  // met en tegen wie
  const pp = p.people || {};
  const people = `<div class="pf-people">
      <div class="st-panel pf-list"><div class="ct">${esc(T("Vaste teamgenoten"))}</div>${pfPeople(pp.duos, "duos")}
        ${pp.rivals && pp.rivals.length ? `<div class="pf-sub2"><div class="ct">${esc(T("Kwam je vaker tegen"))}</div>${pfPeople(pp.rivals, "rivals")}</div>` : ""}</div>
      <div class="st-panel pf-list"><div class="ct">${esc(T("Beste bondgenoten"))}</div>${pfPeople(pp.allies, "allies")}</div>
      <div class="st-panel pf-list"><div class="ct">${esc(T("Lastigste tegenstanders"))}</div>${pfPeople(pp.nemesis, "nemesis")}</div></div>`;
  const H = (t, sub) => `<div class="pf-h"><div class="st-t">${esc(t)}</div><div class="st-sub">${esc(sub)}</div></div>`;
  return bar + `<div class="pf-sec">${style}</div>
    <div class="pf-sec">${H(T("Wist je dat…?"), T("de opvallendste dingen uit jouw games"))}${cards}</div>
    <div class="pf-sec">${H(T("Wanneer win je?"), T("winrate · het getal eronder is het aantal games"))}${when}</div>
    <div class="pf-sec">${H(T("Met en tegen wie"), T("winrate als ze in je team zitten of tegen je spelen"))}${people}</div>`;
}
function recordsHtml(list){
  if (!list.length) return "";
  return `<div class="pf-sec"><div class="pf-h"><div class="st-t">${esc(T("Persoonlijke records"))}</div></div><div class="pf-recs">${list.map(r => `
    <div class="rc" data-art="${r.champ}" data-at='{"x":0.62,"y":0.34}' data-zoom="1.25" data-vis="0.55"><span class="rc-art"><img class="fit" alt=""></span>
      <div><div class="k">${esc(r.label)}</div><div class="v notr">${esc(r.val)}</div>
      <div class="w"><span class="notr">${esc(r.name)}</span> · <span class="${r.win ? "st-w" : "st-l"}">${esc(T(r.win ? "Winst" : "Verlies"))}</span>${r.t ? " · " + esc(new Date(r.t * 1000).toLocaleDateString(LOCALE, {day: "numeric", month: "short"})) : ""}</div></div></div>`).join("")}</div></div>`;
}
function renderStats(d){
  lastStatsData = d;
  const key = JSON.stringify([Object.assign({}, d, {profile: null}), LANG]);
  const body = $("stats-body");
  if (!$("st-hero")) {
    body.innerHTML = `<section class="st-hero" id="st-hero">
        <div class="sh-media" id="sh-media"></div>
        <canvas class="sh-fx" id="sh-fx"></canvas>
        <div class="sh-shade"></div>
        <div class="sh-wm notr" id="sh-wm"></div>
        <div class="sh-sweep"></div><i class="sh-cut" id="sh-cut"></i>
        <div class="sh-body">
          <div class="sh-left">
            <div class="sh-eyebrow">${esc(T("Vandaag"))}<span id="sh-rank" class="sh-rank"></span></div>
            <div class="sh-kpis">
              <div class="sh-ring"><svg viewBox="0 0 84 84"><circle class="bg" cx="42" cy="42" r="36"/><circle class="fg" id="sh-arc" cx="42" cy="42" r="36"/></svg>
                <div class="sh-ring-v"><b id="sh-wr">0</b><small>%</small><span>${esc(T("Winrate"))}</span></div></div>
              <div class="sh-kpi"><b><span id="sh-w" class="st-w">0</span><i>-</i><span id="sh-l" class="st-l">0</span></b><span>${esc(T("Vandaag"))}</span></div>
              <div class="sh-kpi"><b id="sh-lp">–</b><span>${esc(T("LP vandaag"))}</span></div>
              <div class="sh-kpi"><b><span id="sh-rw">0</span><i>-</i><span id="sh-rl">0</span></b><span>${esc(T("Ranked vandaag"))}</span></div>
            </div>
            <div class="sh-streak" id="sh-streak"></div>
          </div>
          <div class="sh-right" onmouseenter="heroHover = true" onmouseleave="heroHover = false">
            <div class="sh-ct">${esc(T("Champion van de dag"))}</div>
            <div class="sh-cn notr" id="sh-cn"></div>
            <div class="sh-cs" id="sh-cs"></div>
            <div class="sh-nav">
              <span class="sh-nav" id="sh-nav"><button onclick="heroStep(-1)" title="‹">‹</button><span id="sh-dots"></span><button onclick="heroStep(1)" title="›">›</button></span></div>
          </div>
        </div>
      </section><div id="st-prof"><div id="pf-main"></div><div id="pf-rec"></div></div><div id="st-rest"></div>`;
    statsKey = null; profKey = null; recKey = null;
  }
  renderHero(d);
  renderProfile(d.profile || {});
  if (key === statsKey) return;
  const first = statsKey === null || statsFresh;
  statsKey = key; statsFresh = false;
  const rest = $("st-rest");
  rest.classList.toggle("st-anim", first);
  const ses = d.session;

  // champions van vandaag als kaarten
  const champs = ses && ses.champions.length ? `<div class="sc-grid">` + ses.champions.map((c, i) => {
      const wr = pct(c.wins, c.games), kda = ((c.k + c.a) / Math.max(1, c.d)).toFixed(2);
      return `<button class="sc-card${c.champ === heroChamp ? " on" : ""}" style="--d:${i * 70}ms" data-art="${c.champ}" data-at='{"x":0.5,"y":0.36}'
          onclick="heroShow(${c.champ})" onmouseenter="cardHover(this, true)" onmouseleave="cardHover(this, false)" title="${esc(T("In de banner zetten"))}">
        <img class="sc-bg fit" alt="">
        <div class="sc-body"><div class="sc-n">${chImg(c.champ)}<b class="notr">${esc(c.name)}</b></div>
          <div class="sc-row"><span>${c.games} ${esc(T(c.games === 1 ? "game" : "games"))}</span><span><span class="st-w">${c.wins}</span>-<span class="st-l">${c.games - c.wins}</span></span></div>
          <div class="sc-bar"><i style="--w:${wr}%"></i></div>
          <div class="sc-row"><span class="${wr >= 50 ? "st-w" : "st-l"}">${wr}%</span><span>KDA ${kda}</span></div></div></button>`;
    }).join("") + `</div>`
    : `<div class="st-sub">${esc(T("Vandaag nog geen games gespeeld."))}</div>`;

  const learnMode = {off: "uit", suggest: "alleen tips", auto: "automatisch gebruiken"}[d.learn_mode] || d.learn_mode;
  const learn = d.learn.length ? d.learn.map(L => `
    <div class="lr-blk"><div class="st-ch">${chImg(L.champ)}<b class="notr">${esc(L.name)}</b> <span class="st-sub">${ROLE_LBL[L.role] || ""} · ${L.games} ${esc(T(L.games === 1 ? "game" : "games"))}</span></div>
    <table class="st-tbl">${L.pages.map((p, i) => `<tr><td class="st-wr" style="width:46%">${esc(p.label)}${i === 0 && p.ready ? '<span class="st-best">BESTE</span>' : ""}</td>
      <td>${p.games} ${esc(T(p.games === 1 ? "game" : "games"))}</td><td><span class="st-bar"><i style="width:${pct(p.wins, p.games)}%"></i></span>${pct(p.wins, p.games)}%</td>
      <td class="st-sub">${p.ready ? "" : `nog ${d.min_games - p.games} game${d.min_games - p.games === 1 ? "" : "s"}`}</td></tr>`).join("")}</table></div>`).join("")
    : `<div class="st-sub">Nog geen games met runes bekend. Na elke game leert Fritz welke rune pages voor jou het beste werken.</div>`;

  const rtf = window.Intl && Intl.RelativeTimeFormat ? new Intl.RelativeTimeFormat(LOCALE, {numeric: "auto"}) : null;
  const ago = t => {
    if (!t || !rtf) return "";
    const s = (t * 1000 - Date.now()) / 1000;
    const a = Math.abs(s);
    return a < 3600 ? rtf.format(Math.round(s / 60), "minute") : a < 86400 ? rtf.format(Math.round(s / 3600), "hour") : rtf.format(Math.round(s / 86400), "day");
  };
  const recent = d.recent.length ? `<div class="rg-list">` + d.recent.map((g, i) => {
      const open = openGames.has(g.id);
      return `<div class="rg ${g.win ? "win" : "loss"}${open ? " open" : ""}" style="--d:${i * 45}ms" data-id="${esc(String(g.id))}">
        <div class="rg-row" onclick="toggleGame(this.parentNode)">
          <span class="rg-art" data-art="${g.champ}" data-at='{"x":0.62,"y":0.42}' data-zoom="1.3" data-vis="0.5"><img class="fit" alt=""></span>
          <span class="rg-res">${esc(T(g.win ? "Winst" : "Verlies"))}</span>
          <span class="rg-ch">${chImg(g.champ)}<span><b class="notr">${esc(g.name)}</b><small>${esc(g.queue)}${g.role ? " · " + esc(ROLE_LBL[g.role] || "") : ""}</small></span></span>
          <span class="rg-vs">${g.opp ? `<i>vs</i>${chImg(g.opp)}<span class="notr">${esc(g.opp_name)}</span>` : ""}</span>
          <span class="rg-kda notr">${esc(g.kda)}</span>
          <span class="rg-runes st-sub">${esc(g.runes || "")}</span>
          <span class="rg-ago st-sub">${esc(ago(g.t))}</span>
          <span class="rg-arrow">▾</span>
        </div>
        <div class="rg-more"><div>${gameDetail(g)}</div></div>
      </div>`;
    }).join("") + `</div>` : `<div class="st-sub">${esc(T("Nog geen games."))}</div>`;

  rest.innerHTML = `
    <div class="st-sec st-two" style="--i:1">
      <div><div class="st-h"><div class="st-t">Champions vandaag</div><div class="st-sub">${esc(T("klik op een champion voor de banner"))}</div></div><div class="st-panel">${champs}</div></div>
      <div><div class="st-h"><div class="st-t">Wat werkt voor jou</div><div class="st-sub">leren: ${esc(learnMode)} · vanaf ${d.min_games} games</div></div><div class="st-panel">${learn}</div></div>
    </div>
    <div class="st-sec" style="--i:2"><div class="st-h"><div class="st-t">LP-verloop</div><div class="st-sub">Ranked Solo/Duo</div></div><div class="st-panel" id="lp-chart">${lpChart(d)}</div></div>
    ${d.last_report ? `<div class="st-sec" style="--i:3"><div class="st-h"><div class="st-t">Laatste game</div><div class="st-sub">${esc(new Date(d.last_report.t * 1000).toLocaleString(LOCALE, {weekday: "short", hour: "2-digit", minute: "2-digit"}))}</div></div><div class="st-panel report">${reportHtml(d.last_report, false, true)}</div></div>` : ""}
    <div class="st-sec" style="--i:4"><div class="st-h"><div class="st-t">Laatste games</div><div class="st-sub">${esc(T("klik op een game voor details"))}</div></div><div class="st-panel rg-panel">${recent}</div></div>`;
  if (first) countUp(rest);
  artFits(rest);
}

// ---- details van één game (openklappen) ----
let openGames = new Set();
function gameDetail(g){
  const r = g.rates, c = g.cmp;
  if (!r) return `<div class="st-sub rg-none">${esc(T("Voor deze game heeft Fritz geen extra statistieken."))}</div>`;
  const rows = [["KDA", r.kda, c && c.kda, 2], ["CS/min", r.cs_min, c && c.cs_min, 1], [T("Vision/min"), r.vis_min, c && c.vis_min, 2], [T("Schade/min"), r.dmg_min, c && c.dmg_min, 0]];
  const base = !c ? "" : c.base === "champ" ? TF("jouw gemiddelde op {p0}", g.name) : c.base === "role" ? TF("jouw gemiddelde als {p0}", ROLE_NL[g.role] || "") : T("jouw gemiddelde");
  return `<div class="gr-rows">` + rows.map(([lbl, v, avg, dd], i) => {
      const max = Math.max(v, avg || 0) * 1.18 || 1, diff = avg != null ? v - avg : null, cls = diff == null ? "" : diff >= 0 ? "up" : "down";
      return `<div class="gr-row" style="--d:${i * 70}ms"><span class="gr-l">${esc(lbl)}</span><span class="gr-bar"><i class="${cls}" style="--w:${(v / max * 100).toFixed(1)}%"></i>${avg != null ? `<b style="left:${(avg / max * 100).toFixed(1)}%"></b>` : ""}</span>
        <span class="gr-v">${fmtNum(v, dd)}</span><span class="gr-d ${cls}">${diff == null ? "" : (diff >= 0 ? "▲ +" : "▼ −") + fmtNum(Math.abs(diff), dd)}</span></div>`;
    }).join("") + `</div><div class="gr-foot">${g.dur ? esc(T("Duur")) + " " + fmt(g.dur) + " · " : ""}${c ? esc(TF("Streepje = {p0} ({p1} games)", base, c.n)) : ""}</div>`;
}
function toggleGame(el){
  const id = el.dataset.id;
  el.classList.toggle("open");
  if (el.classList.contains("open")) openGames.add(isNaN(+id) ? id : +id); else { openGames.delete(+id); openGames.delete(id); }
}

// ---- banner met geanimeerde splash art ----
let statsKey = null, statsFresh = true, heroChamp = null, heroList = [], heroAt = 0, heroHover = false, heroMediaFor = null;
function heroChamps(d){
  const out = [];
  const add = c => { if (c && !out.includes(c)) out.push(c); };
  ((d.session || {}).champions || []).forEach(c => add(c.champ));
  if (d.last_report) add(d.last_report.champ);
  (d.recent || []).forEach(g => add(g.champ));
  return out.slice(0, 6);
}
function animNum(el, to, opts){
  if (!el) return;
  const o = opts || {};
  const from = el.dataset.v != null ? +el.dataset.v : 0;
  el.dataset.v = to;
  const show = v => el.textContent = (o.sign && v > 0 ? "+" : o.sign && v < 0 ? "−" : "") + Math.abs(Math.round(v));
  if (REDUCED || from === to) return show(to);
  const t0 = performance.now(), dur = o.dur || 900;
  (function step(t){ const k = Math.min(1, (t - t0) / dur), e = 1 - Math.pow(1 - k, 3); show(from + (to - from) * e); if (k < 1) requestAnimationFrame(step); })(t0);
}
function renderHero(d){
  const ses = d.session || {wins: 0, losses: 0, ranked_wins: 0, ranked_losses: 0, champions: []};
  const n = ses.wins + ses.losses, wr = n ? Math.round(ses.wins * 100 / n) : 0;
  animNum($("sh-w"), ses.wins); animNum($("sh-l"), ses.losses);
  animNum($("sh-rw"), ses.ranked_wins); animNum($("sh-rl"), ses.ranked_losses);
  animNum($("sh-wr"), wr);
  const arc = $("sh-arc"), C = 2 * Math.PI * 36;
  arc.style.strokeDasharray = C;
  requestAnimationFrame(() => { arc.style.strokeDashoffset = C * (1 - (n ? wr / 100 : 0)); });
  arc.classList.toggle("good", n && wr >= 50); arc.classList.toggle("bad", n && wr < 50);
  const lpEl = $("sh-lp");
  if (ses.lp_delta == null) { lpEl.textContent = "–"; delete lpEl.dataset.v; lpEl.className = ""; }
  else { animNum(lpEl, ses.lp_delta, {sign: true}); lpEl.className = ses.lp_delta > 0 ? "st-w" : ses.lp_delta < 0 ? "st-l" : ""; }
  $("sh-rank").textContent = ses.rank ? " · " + ses.rank : "";
  // laatste games als bolletjes + reeks
  const games = (d.recent || []).slice(0, 10);
  let streak = 0;
  for (const g of games) { if (g.win === games[0].win) streak++; else break; }
  const pills = games.slice().reverse().map((g, i) => `<span class="sh-pill ${g.win ? "w" : "l"}" style="--d:${i * 60}ms" title="${esc(g.name)} · ${esc(g.kda)}">${g.win ? "W" : "L"}</span>`).join("");
  const sKey = JSON.stringify(games.map(g => [g.id, g.win]));
  const st = $("sh-streak");
  if (st.dataset.k !== sKey) {
    st.dataset.k = sKey;
    st.innerHTML = games.length ? `<span class="sh-pills">${pills}</span>${streak >= 2 ? `<span class="sh-run ${games[0].win ? "w" : "l"}">${esc(TF(games[0].win ? "{p0} op rij gewonnen" : "{p0} op rij verloren", streak))}</span>` : ""}` : "";
  }
  heroList = heroChamps(d);
  if (!heroList.includes(heroChamp)) heroChamp = heroList[0] || null;
  heroPaint(d);
}
function heroPaint(d){
  d = d || lastStatsData;
  const right = document.querySelector(".sh-right");
  if (!heroChamp) { right.style.visibility = "hidden"; stgInit(); return; }
  right.style.visibility = "";
  const c = ((d.session || {}).champions || []).find(x => x.champ === heroChamp);
  const g = (d.recent || []).find(x => x.champ === heroChamp);
  heroName(c ? c.name : g ? g.name : (d.last_report && d.last_report.champ === heroChamp ? d.last_report.name : String(nameOf(heroChamp))));
  $("sh-cs").textContent = c ? `${c.games} ${T(c.games === 1 ? "game" : "games")} · ${pct(c.wins, c.games)}% · KDA ${((c.k + c.a) / Math.max(1, c.d)).toFixed(2)}` : g ? `${T("Laatste game")}: ${g.kda}` : "";
  $("sh-dots").innerHTML = heroList.length > 1 ? heroList.map(x => `<i class="${x === heroChamp ? "on" : ""}" onclick="heroShow(${x})"></i>`).join("") : "";
  $("sh-nav").style.display = heroList.length > 1 ? "" : "none";
  document.querySelectorAll(".sc-card").forEach(el => el.classList.toggle("on", +el.dataset.art === heroChamp));
  heroMedia(heroChamp);
}
function heroShow(cid){ heroChamp = cid; heroAt = Date.now(); heroPaint(); }
function heroStep(dir){
  if (heroList.length < 2) return;
  const i = heroList.indexOf(heroChamp);
  heroShow(heroList[(i + dir + heroList.length) % heroList.length]);
}


// ======== Kunstpodium: gezicht in beeld, filmische overgang, vonken, diepte ========
const sleep = ms => new Promise(r => setTimeout(r, ms));
const ART_CACHE = new Map();
function champArt(cid){
  if (!ART_CACHE.has(cid)) ART_CACHE.set(cid, fetch(`/api/champ-art/${cid}`, {cache: "no-store"}).then(r => r.json())
    .then(d => { queueOwnId(d.list || []); return d; }).catch(() => ({list: [], base: null})));
  return ART_CACHE.get(cid);
}
// ---- Eigen artwork: welke skin is het? Fritz zoekt het portretje van elke skin terug in jouw afbeelding ----
// (genormaliseerde correlatie, dus helderheid/kleurfilters maken weinig uit). Lukt het niet, dan blijft
// het gewoon de championnaam. Het resultaat wordt per bestand onthouden.
const OWN_Q = [], OWN_SEEN = new Set();
let ownBusy = false, ownRechecks = 0;
function recheckOwn(){     // championlijst was er bij het opstarten nog niet (client nog dicht): blijven kijken
  if (ownRechecks++ > 240) return;
  fetch("/api/showcase?own=1", {cache: "no-store"}).then(r => r.json()).then(d => {
    const list = d.list || [];
    for (const n of list) {          // namen in de lopende diashow bijwerken (anders blijft 'jinx 2' staan)
      for (const e of SHOW) if (e.id === n.id) { e.name = n.name; e.champ = n.champ; e.need_id = n.need_id; e.sig = n.sig; }
      for (const l of layers) if (l._entry && l._entry.id === n.id) l._entry.name = n.name;
    }
    const f = layers[front] && layers[front]._entry;
    if (f && f.own) $("art-name").textContent = f.name;
    queueOwnId(SHOW.filter(e => e.own));
    if (list.some(e => !e.champ)) setTimeout(recheckOwn, 30000);
  }).catch(() => setTimeout(recheckOwn, 30000));
}
function queueOwnId(list){
  for (const e of list) if (e && e.own && e.need_id && e.champ && !OWN_SEEN.has(e.id)) { OWN_SEEN.add(e.id); OWN_Q.push(e); }
  if (OWN_Q.length && !ownBusy) setTimeout(runOwnQ, 1500);
}
async function runOwnQ(){
  if (ownBusy) return;
  ownBusy = true;
  while (OWN_Q.length) {
    const e = OWN_Q.shift();
    try { await identifyOwn(e); } catch (err) {}
    await sleep(200);
  }
  ownBusy = false;
}
function ownFrame(e){
  if (e.still) return loadImg(e.still).then(im => im);
  return new Promise(res => {
    const v = document.createElement("video");
    v.muted = true; v.preload = "auto"; v.playsInline = true;
    let done = false;
    const fin = c => { if (done) return; done = true; v.removeAttribute("src"); v.load(); res(c); };
    setTimeout(() => fin(null), 15000);
    v.onloadedmetadata = () => { v.currentTime = Math.min(1.5, (v.duration || 3) / 3); };
    v.onseeked = () => { const c = document.createElement("canvas"); c.width = v.videoWidth; c.height = v.videoHeight; c.getContext("2d").drawImage(v, 0, 0); fin(c); };
    v.onerror = () => fin(null);
    v.src = e.video;
  });
}
function tileNcc(src, tile){ return Math.max(tileNccAt(src, tile, 112), tileNccAt(src, tile, 144)); }   // twee schalen: stabieler
function tileNccAt(src, tile, W){
  const H = Math.max(16, Math.round(W * (src.naturalHeight || src.height) / (src.naturalWidth || src.width)));
  const S = grayOf(src, W, H);
  const I = new Float64Array((W + 1) * (H + 1)), I2 = new Float64Array((W + 1) * (H + 1));
  for (let y = 0; y < H; y++) { let r = 0, r2 = 0; for (let x = 0; x < W; x++) { const v = S[y * W + x]; r += v; r2 += v * v;
    I[(y + 1) * (W + 1) + x + 1] = I[y * (W + 1) + x + 1] + r; I2[(y + 1) * (W + 1) + x + 1] = I2[y * (W + 1) + x + 1] + r2; } }
  let best = -1;
  for (let s = Math.max(10, Math.round(Math.min(W, H) * 0.35)); s <= Math.min(W, H); s += 2) {   // kleine uitsneden geven toevalstreffers
    const T = grayOf(tile, s, s);
    let m = 0; for (let i = 0; i < T.length; i++) m += T[i];
    m /= T.length;
    let sd = 0; for (let i = 0; i < T.length; i++) { T[i] -= m; sd += T[i] * T[i]; }
    sd = Math.sqrt(sd / T.length) || 1;
    const st = s > 40 ? 2 : 1;
    for (let y = 0; y + s <= H; y += st) for (let x = 0; x + s <= W; x += st) {
      const A = (y + s) * (W + 1) + x + s, B = y * (W + 1) + x + s, C = (y + s) * (W + 1) + x, D = y * (W + 1) + x;
      const n = s * s, mw = (I[A] - I[B] - I[C] + I[D]) / n, vw = (I2[A] - I2[B] - I2[C] + I2[D]) / n - mw * mw;
      if (vw < 4) continue;
      let dot = 0;
      for (let j = 0; j < s; j += st) { const r = (y + j) * W + x, tr = j * s; for (let i = 0; i < s; i += st) dot += S[r + i] * T[tr + i]; }
      const c = dot / ((n / (st * st)) * Math.sqrt(vw) * sd);
      if (c > best) best = c;
    }
  }
  return best;
}
async function identifyOwn(e){
  const src = await ownFrame(e).catch(() => null);
  if (!src) return;
  const art = await fetch(`/api/champ-art/${e.champ}?all=1`, {cache: "no-store"}).then(r => r.json()).catch(() => null);
  const skins = ((art && art.list) || []).filter(x => !x.own && x.tile);
  let best = {c: -1, sk: null}, second = -1, seen = 0;
  for (const sk of skins) {
    let t;
    try { t = await loadImg(sk.tile); } catch (err) { continue; }
    seen++;
    const c = tileNcc(src, t);
    if (c > best.c) { second = best.c; best = {c, sk}; } else if (c > second) second = c;
    await sleep(0);
  }
  if (!seen) { OWN_SEEN.delete(e.id); return; }   // League-client (nog) niet bereikbaar: later opnieuw, niets onthouden
  const ok = best.sk && best.c >= 0.75 && best.c - second >= 0.1;      // getest: echte splash ~0.82-0.99, verkeerde skin < 0.68
  const name = ok ? best.sk.name : null;
  try {
    await fetch("/api/own-name", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"},
      body: JSON.stringify({id: e.id, sig: e.sig, name, skin: ok ? best.sk.id : null})});
  } catch (err) {}
  if (name) {
    for (const l of layers) if (l._entry && l._entry.id === e.id) l._entry.name = name;
    e.name = name;
    if (layers[front] && layers[front]._entry && layers[front]._entry.id === e.id) $("art-name").textContent = name;
  }
  e.need_id = false;
}
// Plaatst media zo in 'box' dat het gezicht op punt 'at' (0..1) staat; zoomt hooguit 'maxZoom' in.
function fitFace(box, media, e, at, maxZoom, minVis, originEl){
  const W = box.clientWidth, H = box.clientHeight;
  if (!W || !H || !e) return;
  let main = null;
  for (const m of media) {
    if (!m) continue;
    const {f, ar} = mediaFocus(e, m), r = frameRect(W, H, ar, f, at, maxZoom, minVis), st = m.style;
    st.left = r.L.toFixed(0) + "px"; st.top = r.T.toFixed(0) + "px"; st.width = r.rw.toFixed(0) + "px"; st.height = r.rh.toFixed(0) + "px";
    st.webkitMaskImage = st.maskImage = panelMask(r);
    if (!main || m.tagName === "VIDEO") main = {r, f};
  }
  if (!main) return;
  const o = originEl || box;
  o.style.setProperty("--fx", (main.r.L + main.f.x * main.r.rw).toFixed(0) + "px");
  o.style.setProperty("--fy", (main.r.T + main.f.y * main.r.rh).toFixed(0) + "px");
}
// Vonken die opstijgen in de kleur van de artwork (canvas, ~30 fps, alleen als zichtbaar).
function fxAttach(cv, opts){
  const o = Object.assign({count: 60, alpha: 1}, opts || {});
  const ctx = cv.getContext("2d");
  let W = 0, H = 0, P = [], col = [220, 190, 130], raf = 0, last = 0, run = false;
  const size = () => { const r = cv.getBoundingClientRect(), dpr = Math.min(2, devicePixelRatio || 1); W = r.width; H = r.height; cv.width = W * dpr; cv.height = H * dpr; ctx.setTransform(dpr, 0, 0, dpr, 0, 0); };
  const spawn = (p, init) => Object.assign(p, {x: Math.random() * W, y: init ? Math.random() * H : H + 8, r: 0.6 + Math.random() * 2.1,
    vy: -(12 + Math.random() * 30), vx: (Math.random() - 0.5) * 12, life: 0, max: 3.5 + Math.random() * 6, tw: Math.random() * 6.28});
  const frame = t => {
    raf = requestAnimationFrame(frame);
    if (t - last < 33) return;
    const dt = Math.min(0.1, (t - last) / 1000); last = t;
    if (!W) size();
    ctx.clearRect(0, 0, W, H);
    ctx.globalCompositeOperation = "lighter";
    for (const p of P) {
      p.life += dt; p.y += p.vy * dt; p.x += p.vx * dt + Math.sin(p.tw + p.life * 1.7) * 0.35;
      if (p.life > p.max || p.y < -12) spawn(p, false);
      const k = Math.sin(Math.PI * Math.min(1, p.life / p.max)) * o.alpha, R = p.r * 4;
      const g = ctx.createRadialGradient(p.x, p.y, 0, p.x, p.y, R);
      g.addColorStop(0, `rgba(${col[0]},${col[1]},${col[2]},${(0.95 * k).toFixed(3)})`);
      g.addColorStop(0.35, `rgba(${col[0]},${col[1]},${col[2]},${(0.35 * k).toFixed(3)})`);
      g.addColorStop(1, `rgba(${col[0]},${col[1]},${col[2]},0)`);
      ctx.fillStyle = g; ctx.beginPath(); ctx.arc(p.x, p.y, R, 0, 6.2832); ctx.fill();
    }
  };
  addEventListener("resize", () => { if (run) size(); });
  return {
    color(c){ if (c) col = c.map(v => Math.round(Math.min(255, v * 1.08 + 25))); },
    start(){ if (run || REDUCED) return; run = true; size(); if (!P.length) for (let i = 0; i < o.count; i++) P.push(spawn({}, true)); last = performance.now(); raf = requestAnimationFrame(frame); },
    stop(){ run = false; cancelAnimationFrame(raf); if (W) ctx.clearRect(0, 0, W, H); },
  };
}
// Diepte: muispositie als --mx/--my (-1..1) voor parallax en een lichte kanteling.
function tiltBind(el){
  el.addEventListener("mousemove", ev => {
    const r = el.getBoundingClientRect();
    el.style.setProperty("--mx", ((ev.clientX - r.left) / r.width * 2 - 1).toFixed(3));
    el.style.setProperty("--my", ((ev.clientY - r.top) / r.height * 2 - 1).toFixed(3));
  });
  el.addEventListener("mouseleave", () => { el.style.setProperty("--mx", 0); el.style.setProperty("--my", 0); });
}

// ---- banner op Statistieken ----
let stg = null, stgFront = 0, heroArt = [], heroArtIdx = 0, heroFx = null, heroNameFor = null, heroSeen = {};
function stgInit(){
  if (stg && stg[0].el.isConnected) return;
  const box = $("sh-media");
  stg = [0, 1].map(() => {
    const el = document.createElement("div"), bg = new Image(), img = new Image(), vid = document.createElement("video");
    el.className = "stg"; bg.className = "stg-bg"; bg.alt = ""; img.alt = ""; vid.muted = true; vid.loop = true; vid.playsInline = true; vid.preload = "auto";
    vid.addEventListener("playing", () => vid.classList.add("on"));
    el.append(bg, img, vid); box.appendChild(el);
    return {el, bg, img, vid, e: null};
  });
  heroFx = fxAttach($("sh-fx"), {count: 70});
  tiltBind($("st-hero"));
  heroPlay();
}
// De banner is heel breed en laag. Over de volle breedte zou maar ~35% van de hoogte zichtbaar zijn, dus een
// gezicht dat net iets hoger of lager zit valt eruit. Daarom staat de art als paneel aan de rechterkant (in
// het Arabisch links), zo groot dat 60% van de hoogte in beeld is, met een wazige kopie als achtergrond.
const HERO_VIS = 0.6;
function heroFit(l){
  if (!l || !l.e) return;
  const rtl = document.documentElement.dir === "rtl", box = $("sh-media");
  const x = freeX(box, [document.querySelector(".sh-kpis"), document.querySelector(".sh-eyebrow"), document.querySelector(".sh-right"), document.querySelector(".sh-streak")], rtl ? 0.3 : 0.7);
  fitFace(box, [l.img, l.vid], l.e, {x, y: 0.42}, 1.6, HERO_VIS, l.el);
}
addEventListener("resize", () => { if (stg) stg.forEach(heroFit); });
async function heroMedia(cid, nextSkin){
  if (cid === heroMediaFor && !nextSkin) return;
  heroMediaFor = cid;
  stgInit();
  if (!cid) return;
  const art = await champArt(cid);
  if (heroMediaFor !== cid) return;
  const own = art.list.filter(x => x.own);
  heroArt = art.list.length ? art.list : art.base ? [art.base] : [{id: "s" + cid, still: `/splash/${cid}?v=${AV}`, video: ""}];
  // afwisselend: eigen bestanden eerst, daarna een willekeurige skin die je hier nog niet zag
  const seen = heroSeen[cid] = heroSeen[cid] || [];
  let pool = (!seen.length && own.length) ? own : heroArt.filter(x => !seen.includes(x.id));
  if (!pool.length) { seen.length = 0; pool = heroArt.filter(x => x.id !== (stg[stgFront].e || {}).id); }
  if (!pool.length) pool = heroArt;
  const pickE = pool[Math.floor(Math.random() * pool.length)];
  seen.push(pickE.id);
  heroArtIdx = heroArt.indexOf(pickE);
  await stgShow(heroArt[heroArtIdx]);
}
async function stgShow(e){
  const nl = stg[1 - stgFront], old = stg[stgFront];
  nl.e = e; nl.vid.classList.remove("on");
  nl.vid.onloadedmetadata = () => { if (nl.vid.videoWidth) { e.var = nl.vid.videoWidth / nl.vid.videoHeight; if (!e.ar) e.ar = e.var; heroFit(nl); } };
  if (e.still) { nl.img.src = e.still; nl.bg.src = e.still; } else { nl.img.removeAttribute("src"); nl.bg.removeAttribute("src"); }
  if (e.video && !REDUCED) { nl.vid.src = e.video; nl.vid.load(); } else { nl.vid.removeAttribute("src"); nl.vid.load(); }
  const focusDone = ensureFocusAll(e);
  await Promise.race([focusDone, sleep(2500)]);                       // waar zit het gezicht?
  focusDone.then(() => { if (nl.e === e) { nl.el.classList.add("refit"); heroFit(nl); setTimeout(() => nl.el.classList.remove("refit"), 1300); } });
  await Promise.race([new Promise(r => {
    if (e.video && !REDUCED) nl.vid.addEventListener("canplay", r, {once: true});
    else if (nl.img.complete && nl.img.naturalWidth) r(); else nl.img.addEventListener("load", r, {once: true});
  }), sleep(4500)]);
  if (nl.e !== e) return;
  if (!e.ar && nl.img.naturalWidth) e.ar = nl.img.naturalWidth / nl.img.naturalHeight;
  heroFit(nl);
  let col = nl.img.naturalWidth ? dominantColor(nl.img) : null;
  if (!col && nl.vid.readyState >= 2) col = dominantColor(nl.vid);            // eigen video zonder plaatje
  if (col) { $("st-hero").style.setProperty("--hc", col.join(",")); heroFx.color(col); }
  stgFront = 1 - stgFront;
  nl.el.classList.remove("in"); void nl.el.offsetWidth;
  nl.el.classList.add("in", "front"); old.el.classList.remove("front");
  bump($("sh-cut"), "go");
  if (tab === "stats" && !document.hidden && e.video) nl.vid.play().catch(() => {});
  setTimeout(() => {
    if (old.el.classList.contains("front")) return;
    old.vid.pause(); old.vid.classList.remove("on"); old.vid.removeAttribute("src"); old.vid.load();
  }, 1500);
}
function heroNextSkin(){ if (heroChamp && heroArt.length > 1) { heroAt = Date.now(); heroMedia(heroChamp, true); } }
function heroPlay(){
  const vis = tab === "stats" && !document.hidden;
  if (stg) stg.forEach(l => { if (!l.vid.getAttribute("src")) return; vis && l.el.classList.contains("front") ? l.vid.play().catch(() => {}) : l.vid.pause(); });
  if (heroFx) vis ? heroFx.start() : heroFx.stop();
  if (ovFx) (tab === "overview" && !document.hidden) ? ovFx.start() : ovFx.stop();
}
document.addEventListener("visibilitychange", heroPlay);
const HERO_ROTATE_MS = 30000;         // elke 30 s andere artwork: om en om een andere skin en een andere champion
setInterval(() => {
  if (tab !== "stats" || document.hidden || Date.now() - heroAt < HERO_ROTATE_MS) return;
  heroFlip = !heroFlip;
  if (heroList.length > 1 && (heroFlip || heroArt.length < 2)) heroStep(1); else heroNextSkin();
}, 4000);
let heroFlip = false;
function heroName(name){
  const el = $("sh-cn");
  if (heroNameFor === name) return;
  heroNameFor = name;
  el.innerHTML = [...name].map((ch, i) => `<span style="--i:${i}">${ch === " " ? "&nbsp;" : esc(ch)}</span>`).join("");
  const wm = $("sh-wm");
  wm.textContent = name;
  bump(wm, "in");
}

// ---- kaarten en rijen: gezicht in beeld, video bij aanwijzen ----
function artFits(root){
  root.querySelectorAll("[data-art]").forEach(async box => {
    const cid = +box.dataset.art, img = box.querySelector("img.fit");
    if (!img || box._done) return;
    box._done = true;
    const a = await champArt(cid);
    const e = a.base;
    if (!e) return;
    const at = box.dataset.at ? JSON.parse(box.dataset.at) : {x: 0.5, y: 0.4};
    img.onload = async () => {
      if (!e.ar) e.ar = img.naturalWidth / img.naturalHeight;
      await ensureFocus(e);
      fitFace(box, [img], e, at, +box.dataset.zoom || 1.8, +box.dataset.vis || 0);
      img.classList.add("ok");
    };
    img.src = e.still;
  });
}
async function cardHover(card, on){
  const cid = +card.dataset.art;
  let v = card.querySelector("video.sc-v");
  if (!on) {
    if (v) { v.classList.remove("on"); setTimeout(() => { if (!card.matches(":hover") && v.isConnected) { v.pause(); v.removeAttribute("src"); v.load(); v.remove(); } }, 450); }
    return;
  }
  if (REDUCED) return;
  const a = await champArt(cid);
  const e = a.list.find(x => x.video);
  if (!e || !card.matches(":hover")) return;
  if (!v) {
    v = document.createElement("video");
    v.className = "sc-v"; v.muted = true; v.loop = true; v.playsInline = true;
    v.addEventListener("playing", () => v.classList.add("on"));
    v.onloadedmetadata = () => { if (v.videoWidth) { e.var = v.videoWidth / v.videoHeight; if (!e.ar) e.ar = e.var; fitFace(card, [v], e, {x: 0.5, y: 0.36}, 1.8); } };
    card.insertBefore(v, card.querySelector(".sc-body"));
  }
  await ensureFocusAll(e);
  fitFace(card, [v], e, {x: 0.5, y: 0.36}, 1.8);
  if (!card.matches(":hover")) return;
  v.src = e.video; v.play().catch(() => {});
}

// ---- Overzicht-banner: ook vonken in de kleur van de artwork ----
let ovFx = null;
(function(){
  const art = $("art");
  if (!art) return;
  const cv = document.createElement("canvas");
  cv.className = "ov-fx"; art.appendChild(cv);
  ovFx = fxAttach(cv, {count: 34, alpha: 0.7});
  setTimeout(heroPlay, 500);
})();
async function ovColor(e){
  if (!ovFx || !e || !e.still) return;
  try { ovFx.color(dominantColor(await loadImg(e.still))); } catch (err) {}
}

// ======== Rune page-editor ========
const assetUrl = p => p ? `/asset?p=${encodeURIComponent(p)}` : "";
const clonePage = pg => JSON.parse(JSON.stringify(pg));
function styleOf(id){ return (RUNES.styles || []).find(st => st.id === id); }
function perkMeta(id){ return (RUNES.perks || {})[id] || (RUNES.perks || {})[String(id)] || {name: String(id), icon: "", desc: ""}; }
function rpSets(){
  // ingebouwde sets + door jou gemaakte sets
  const sets = RUNES.sets.map(x => Object.assign({}, x));
  for (const key of Object.keys(CFG.pages || {})) {
    if (sets.some(x => x.key === key)) continue;
    const [cid, role, variant] = key.split("|");
    sets.push({key, champ: +cid, name: nameOf(+cid), role, variant, variant_label: "", builtin: false,
               types: RUNES.own_types, defaults: {}});
  }
  return sets.sort((a, b) => a.name.localeCompare(b.name) || ROLES_ORDER.indexOf(a.role) - ROLES_ORDER.indexOf(b.role) || a.variant.localeCompare(b.variant));
}
const ROLES_ORDER = ["TOP", "JUNGLE", "MIDDLE", "BOTTOM", "UTILITY"];
function rpPage(set, type){
  const own = (CFG.pages || {})[set.key] || {};
  if (own[type]) return own[type];
  if (own.default) return own.default;          // eigen Standaard geldt ook voor types zonder eigen variant
  if (set.builtin) return set.defaults[type] || set.defaults.default;
  return own.default;
}
function rpDiffers(set, type){
  if (type === "default") return !!((CFG.pages || {})[set.key] || {}).default && set.builtin;
  return JSON.stringify(rpPage(set, type)) !== JSON.stringify(rpPage(set, "default"));
}
function rpStore(set, page){
  CFG.pages = CFG.pages || {};
  CFG.pages[set.key] = CFG.pages[set.key] || {};
  CFG.pages[set.key][rpType] = page;
  saveSettings(); renderRunes();
}
function rpEdit(fn){
  const set = rpSets().find(x => x.key === rpKey); if (!set) return;
  const page = clonePage(rpPage(set, rpType)); fn(page); rpStore(set, page);
}
function rpPrimary(sid){
  rpEdit(pg => {
    if (sid === pg.primary) return;
    const st = styleOf(sid); if (!st) return;
    if (sid === pg.secondary) { pg.secondary = pg.primary; const ss = styleOf(pg.secondary); pg.sub = [ss.rows[1][0], ss.rows[2][0]]; }
    pg.primary = sid; pg.perks = st.rows.slice(0, 4).map(r => r[0]);
  });
}
function rpSecondary(sid){
  rpEdit(pg => {
    if (sid === pg.primary || sid === pg.secondary) return;
    const st = styleOf(sid); if (!st) return;
    pg.secondary = sid; pg.sub = [st.rows[1][0], st.rows[2][0]];
  });
}
function rpPerk(row, id){ rpEdit(pg => { pg.perks[row] = id; }); }
function rpSub(id){
  rpEdit(pg => {
    const st = styleOf(pg.secondary); if (!st) return;
    const rowOf = x => st.rows.findIndex(r => r.includes(x));
    const r = rowOf(id);
    if (pg.sub.includes(id)) return;
    if (rowOf(pg.sub[0]) === r) pg.sub[0] = id;
    else if (rowOf(pg.sub[1]) === r) pg.sub[1] = id;
    else pg.sub = [pg.sub[1], id];                 // net als de client: de oudste keuze valt af
  });
}
function rpShard(row, id){ rpEdit(pg => { pg.shard_ids[row] = id; }); }
function rpCopyAll(){
  const set = rpSets().find(x => x.key === rpKey); if (!set) return;
  const page = rpPage(set, rpType);
  CFG.pages = CFG.pages || {}; CFG.pages[set.key] = CFG.pages[set.key] || {};
  for (const t of set.types) CFG.pages[set.key][t] = clonePage(page);
  saveSettings(); renderRunes();
}
function rpResetType(){
  const own = (CFG.pages || {})[rpKey]; if (!own) return;
  delete own[rpType];
  if (!Object.keys(own).length) delete CFG.pages[rpKey];
  saveSettings(); renderRunes();
}
let rpArmed = null;
function rpResetSet(btn){
  if (!rpArmed) { btn.classList.add("armed"); btn.textContent = "Zeker weten?"; rpArmed = setTimeout(() => { rpArmed = null; renderRunes(); }, 3000); return; }
  clearTimeout(rpArmed); rpArmed = null;
  const set = rpSets().find(x => x.key === rpKey);
  delete CFG.pages[rpKey];
  if (set && !set.builtin) rpKey = null;
  saveSettings(); renderRunes();
}
function rpNewSet(){
  const inp = $("rp-new"), id = lookupChamp(inp.value), role = $("rp-new-role").value;
  if (!id) { inp.classList.add("bad"); setTimeout(() => inp.classList.remove("bad"), 900); return; }
  const key = `${id}|${role}|`;
  if (!rpSets().some(x => x.key === key)) {
    const st = RUNES.styles[0], st2 = RUNES.styles[1];
    if (!st || !st2) return;
    CFG.pages = CFG.pages || {};
    CFG.pages[key] = {default: {primary: st.id, perks: st.rows.slice(0, 4).map(r => r[0]), secondary: st2.id,
                                sub: [st2.rows[1][0], st2.rows[2][0]], shard_ids: (st.shards.length === 3 ? st.shards : [[5008], [5008], [5001]]).map(r => r[0])}};
    saveSettings();
  }
  rpKey = key; rpType = "default"; renderRunes();
}
function runeBtn(id, cls, on, onclick){
  const m = perkMeta(id);
  const tip = esc(m.name + (m.desc ? "\n" + m.desc : ""));
  // afkorting alleen tonen als er geen icoon is of het icoon niet laadt
  const abbr = esc(m.name.replace(/[^A-Za-z ]/g, "").split(" ").map(w => w[0] || "").join("").slice(0, 3));
  return `<button class="rn ${cls}${on ? " on" : ""}" title="${tip}" onclick="${onclick}"><span${m.icon ? ' class="fb"' : ""}>${abbr}</span>${m.icon ? `<img src="${assetUrl(m.icon)}" onerror="this.previousElementSibling.classList.remove('fb'); this.remove()">` : ""}</button>`;
}
function treeBtn(st, on, onclick){
  return `<button class="rp-tree${on ? " on" : ""}" title="${esc(st.name || st.id)}" onclick="${onclick}">${st.icon ? `<img src="${assetUrl(st.icon)}" onerror="this.replaceWith(document.createTextNode('${esc((st.name || String(st.id)).slice(0, 3))}'))">` : esc((st.name || String(st.id)).slice(0, 3))}</button>`;
}

// ======== Instellingen > Champions: playstyles en rune pages per champion + rol ========
let chSel = null, chEdit = null, chAddOpen = false;
const KIND_LBL = () => Object.fromEntries((RUNES && RUNES.kinds) || []);
const KIND_WHEN = {
  tank: "je team weinig frontline heeft, of je lane-tegenstander een assassin is",
  bruiser: "de tegenstanders veel frontline hebben",
  ad: "je team al veel AP heeft, of de tegenstanders veel squishy champions hebben",
  ap: "je team al veel AD heeft, of de tegenstanders veel tanks hebben",
  utility: "nooit vanzelf (alleen als standaard of vast)",
};
async function openChamps(){
  setPage = "champs";
  if (!RUNES) {
    $("settings-body").innerHTML = `${settingsTop()}<div class="st-empty">Runes laden...</div>`;
    try { RUNES = await (await fetch("/api/runes", {cache: "no-store"})).json(); } catch (e) {}
  }
  renderSettings();
}
function renderRunes(){ renderSettings(); }            // de rune-editor tekent via de Champions-pagina
const chKey = (c, r) => `${c}|${r}`;
function stylesFor(cid, role){
  const key = chKey(cid, role), lbl = KIND_LBL(), kinds = Object.keys(lbl);
  const builtin = {};
  if (!(CFG.ch_removed || []).includes(cid))
    ((RUNES.style_builtin || {})[key] || []).forEach(m => { builtin[m.id] = Object.assign({}, m); });
  const ownIds = Object.keys(CFG.pages || {}).filter(k => k.startsWith(key + "|")).map(k => k.split("|")[2]);
  const out = [], seen = new Set();
  for (const m of (CFG.styles || {})[key] || []) {
    if (seen.has(m.id) || (!(m.id in builtin) && !ownIds.includes(m.id))) continue;
    seen.add(m.id);
    const e = Object.assign({}, builtin[m.id] || {id: m.id, builtin: false, kind: "tank", name: ""});
    e.name = m.name || e.name || lbl[m.kind] || "";
    if (kinds.includes(m.kind)) e.kind = m.kind;
    e.hidden = !!m.hidden;
    out.push(e);
  }
  for (const id in builtin) if (!seen.has(id)) { seen.add(id); out.push(builtin[id]); }
  for (const id of ownIds) if (!seen.has(id)) { seen.add(id); out.push({id, name: lbl[id] || (id ? id[0].toUpperCase() + id.slice(1) : "Eigen"), kind: kinds.includes(id) ? id : "tank", builtin: false}); }
  return out;
}
function saveStyles(cid, role, list){
  CFG.styles = CFG.styles || {};
  CFG.styles[chKey(cid, role)] = list.map(e => ({id: e.id, name: e.name, kind: e.kind, hidden: !!e.hidden}));
  saveSettings();
}
function profGet(cid, role){
  return CFG.profiles.find(p => p.champ === cid && p.role === role)
    || CFG.profiles.find(p => p.champ === cid && p.role === "ALL")
    || {champ: cid, role: "ALL", runes: "auto", fixed: "", keystone: 0, style: "auto", spell: 0, spell_d: 0, items: true, _new: true};
}
// ---- Summoner spells per champion + rol (D en F). Jungle: Smite altijd op D of F (standaard F). ----
const SMITE = 11;
function roleSpells(role){
  return [(CFG.spells_d || {})[role] || 4, (CFG.spells || {})[role] || (role === "JUNGLE" ? SMITE : 12)];
}
function effSpells(p, role){           // zelfde regels als in Fritz zelf (spells_for)
  const [rd, rf] = roleSpells(role);
  let d = p.spell_d || rd, f = p.spell || rf;
  if (role === "JUNGLE" && d !== SMITE && f !== SMITE) f = SMITE;
  if (d === f) f = role === "JUNGLE" && d === SMITE ? 4 : [rf, 12, 4, 14].find(x => x !== d);
  return [d, f];
}
function chSpell(cid, role, key, v){
  const p = profGet(cid, role), [d0, f0] = effSpells(p, role);
  let d = key === "d" ? v : d0, f = key === "f" ? v : f0;
  if (d === f) { if (key === "d") f = d0; else d = f0; }          // zelfde spell gekozen: omwisselen
  if (role === "JUNGLE" && d !== SMITE && f !== SMITE) {           // Smite moet blijven: op de andere toets
    if (key === "d") f = SMITE; else d = SMITE;
  }
  const [rd, rf] = roleSpells(role);
  profSet(cid, role, {spell_d: d === rd ? 0 : d, spell: f === rf ? 0 : f});
}
function spellPickHtml(champ, role, p){
  const [d, f] = effSpells(p, role), names = META.spells || {};
  const sel = (key, cur) => `<span class="key">${key.toUpperCase()}</span><select class="inp" style="width:auto" onchange="chSpell(${champ}, '${role}', '${key}', +this.value)">${
    opt(spellOpts().filter(([k]) => +k !== SMITE || role === "JUNGLE" || role === "ALL" || +k === cur), String(cur))}</select>`;
  const custom = p.spell_d || p.spell;
  return `<span class="ch-spells">${sel("d", d)}${sel("f", f)}</span>
    <span class="st-sub">${esc(role === "JUNGLE" ? T("In de jungle staat Smite altijd op D of F.") : custom ? T("eigen keuze voor deze champion") : T("standaard van de rol"))}</span>
    ${custom ? `<button class="btn sm" onclick="profSet(${champ}, '${role}', {spell_d: 0, spell: 0})">${esc(T("Standaard"))}</button>` : ""}`;
}
function profSet(cid, role, patch){
  let p = CFG.profiles.find(q => q.champ === cid && q.role === role);
  if (!p) { p = Object.assign({}, profGet(cid, role), {role}); delete p._new; CFG.profiles.push(p); }
  Object.assign(p, patch);
  saveSettings(); renderSettings();
}
const hasOwnPages = (cid, role) => Object.keys(CFG.pages || {}).some(k => k.startsWith(chKey(cid, role) + "|"));
function modeOf(p, cid, role, styles){
  let m = p.runes === "fritz" ? "smart" : p.runes;
  if (m === "auto") m = styles.length && ((RUNES.online_exclude || []).includes(cid) || hasOwnPages(cid, role)) ? "smart" : "online";
  if ((m === "smart" || m === "fixed") && !styles.length) m = "online";
  return m;
}
// Champions in je picklijst (Algemeen) staan hier vanzelf bovenaan, in rol- en pickvolgorde.
function chPickRoles(cid){ return ROLES_ORDER.filter(r => ((CFG.pick || {})[r] || []).some(c => c.id === cid)); }
// De champions-lijst is precies je picklijst (alle rollen): toevoegen of verwijderen werkt aan beide kanten.
function chGroups(){
  const picks = [];
  ROLES_ORDER.forEach(r => ((CFG.pick || {})[r] || []).forEach(c => { if (c.id && !picks.includes(c.id)) picks.push(c.id); }));
  return {picks, others: []};
}
function chChamps(){ const g = chGroups(); return g.picks.concat(g.others); }
// Heeft deze champion iets van jou (of ingebouwde playstyles)? Dan valt er iets te wissen.
function chHasOwn(cid){
  const pre = cid + "|";
  return CFG.profiles.some(p => p.champ === cid) || Object.keys(CFG.pages || {}).concat(Object.keys(CFG.styles || {})).some(k => k.startsWith(pre))
    || (!(CFG.ch_removed || []).includes(cid) && Object.keys(RUNES.style_builtin || {}).some(k => k.startsWith(pre)));
}
// Korte status voor de lijst: wat doet Fritz nu met de runes van deze champion (in zijn eerste rol)?
function chStatus(cid, role){
  const styles = stylesFor(cid, role).filter(s => !s.hidden), m = modeOf(profGet(cid, role), cid, role, styles);
  if (m === "smart") return styles.length > 1 ? TF("Slim · {p0} playstyles", styles.length) : T("Eigen runes");
  if (m === "fixed") return T("Vaste pagina");
  if (m === "off") return T("Runes niet aanpassen");
  return T("OP.GG-runes");
}
// Champion verwijderen: al jouw instellingen ervoor weg (alle rollen). Ingebouwde champions (Sion, Udyr)
// worden onthouden als 'verwijderd', zodat Fritz ze daarna als gewone champion behandelt.
let chRemoveArmed = null, chRemoveTimer = null;
function chRemoveChamp(cid){
  if (chRemoveArmed !== cid) {
    chRemoveArmed = cid; clearTimeout(chRemoveTimer);
    chRemoveTimer = setTimeout(() => { chRemoveArmed = null; renderSettings(); }, 3000);
    renderSettings(); return;
  }
  clearTimeout(chRemoveTimer); chRemoveArmed = null;
  const pre = cid + "|";
  ROLES_ORDER.forEach(r => { if (CFG.pick && CFG.pick[r]) CFG.pick[r] = CFG.pick[r].filter(c => c.id !== cid); });
  CFG.profiles = CFG.profiles.filter(p => p.champ !== cid);
  for (const k of Object.keys(CFG.pages || {})) if (k.startsWith(pre)) delete CFG.pages[k];
  for (const k of Object.keys(CFG.styles || {})) if (k.startsWith(pre)) delete CFG.styles[k];
  const builtin = Object.keys(RUNES.style_builtin || {}).some(k => k.startsWith(pre)) || (RUNES.online_exclude || []).includes(cid);
  CFG.ch_removed = (CFG.ch_removed || []).filter(x => x !== cid);
  if (builtin) CFG.ch_removed.push(cid);
  if (chSel && chSel.champ === cid) { chSel = null; chEdit = null; }
  saveSettings(); renderSettings();
}
function chRoles(cid){
  return ROLES_ORDER.filter(r => stylesFor(cid, r).some(s => !s.hidden) || CFG.profiles.some(p => p.champ === cid && p.role === r) || chPickRoles(cid).includes(r));
}
function chPick(cid, role){
  if (!role) { const pr = chPickRoles(cid); if (pr.length) role = pr.includes(setRole) ? setRole : pr[0]; }
  const roles = chRoles(cid);
  chSel = {champ: cid, role: role || (roles.includes("MIDDLE") ? "MIDDLE" : roles[0] || "MIDDLE")};
  chEdit = null; chAddOpen = false;
  renderSettings();
}
function chAddChamp(){
  const inp = $("ch-new-champ"), id = lookupChamp(inp.value);
  if (!id) { inp.classList.add("bad"); setTimeout(() => inp.classList.remove("bad"), 900); return; }
  const role = (chSel && chSel.role) || setRole;
  if (!chPickAdd(id, role)) { inp.classList.add("bad"); setTimeout(() => inp.classList.remove("bad"), 900); return; }
  if ((CFG.ch_removed || []).includes(id)) CFG.ch_removed = CFG.ch_removed.filter(x => x !== id);   // weer terug, met de ingebouwde playstyles
  saveSettings();
  chPick(id, role);
}
// Champion in de picklijst van een rol zetten (max. 12). Geeft false als de lijst vol is.
function chPickAdd(cid, role){
  CFG.pick = CFG.pick || {}; CFG.pick[role] = CFG.pick[role] || [];
  const lst = CFG.pick[role];
  if (lst.some(c => c.id === cid)) return true;
  if (lst.length >= 12) return false;
  lst.push({id: cid, name: nameOf(cid)});
  return true;
}
function chPickAddRole(cid, role){ if (chPickAdd(cid, role)) { saveSettings(); renderSettings(); } }
function slugify(t){ return String(t).normalize("NFD").replace(/[̀-ͯ]/g, "").toLowerCase().replace(/[^a-z0-9]+/g, "_").replace(/^_|_$/g, "").slice(0, 20); }
function blankPage(){
  const st = RUNES.styles[0], st2 = RUNES.styles[1];
  return {primary: st.id, perks: st.rows.slice(0, 4).map(r => r[0]), secondary: st2.id, sub: [st2.rows[1][0], st2.rows[2][0]],
          shard_ids: (st.shards.length === 3 ? st.shards : [[5008], [5008], [5001]]).map(r => r[0])};
}
function stylePage(cid, role, sid){
  const set = rpSets().find(x => x.key === `${cid}|${role}|${sid}`);
  return set ? rpPage(set, "default") : null;
}
function chAddStyle(){
  const {champ, role} = chSel, kind = $("ch-new-kind").value;
  const name = ($("ch-new-name").value.trim() || KIND_LBL()[kind] || "Playstyle").slice(0, 30);
  const list = stylesFor(champ, role);
  const base = slugify(name) || kind;
  let id = base, n = 2;
  while (list.some(s => s.id === id) || id === "") id = `${base}${n++}`.slice(0, 24);
  const first = list.find(s => !s.hidden);
  const page = (first && stylePage(champ, role, first.id)) || blankPage();
  CFG.pages = CFG.pages || {};
  CFG.pages[`${champ}|${role}|${id}`] = {default: clonePage(page)};
  list.push({id, name, kind, builtin: false});
  saveStyles(champ, role, list);
  chAddOpen = false; chEdit = id; rpKey = `${champ}|${role}|${id}`; rpType = "default";
  renderSettings();
}
function chStyleSet(sid, patch){
  const {champ, role} = chSel, list = stylesFor(champ, role), e = list.find(s => s.id === sid);
  if (!e) return;
  Object.assign(e, patch);
  saveStyles(champ, role, list); renderSettings();
}
function chStyleFirst(sid){
  const {champ, role} = chSel, list = stylesFor(champ, role), i = list.findIndex(s => s.id === sid);
  if (i <= 0) return;
  list.unshift(list.splice(i, 1)[0]);
  saveStyles(champ, role, list); renderSettings();
}
function chStyleCopy(sid){
  const {champ, role} = chSel, src = stylesFor(champ, role).find(s => s.id === sid);
  if (!src) return;
  const set = rpSets().find(x => x.key === `${champ}|${role}|${sid}`);
  $("ch-new-name") && ($("ch-new-name").value = "");
  const list = stylesFor(champ, role), base = slugify(src.name + " 2") || "kopie";
  let id = base, n = 2;
  while (list.some(s => s.id === id)) id = `${base}${n++}`.slice(0, 24);
  CFG.pages = CFG.pages || {};
  const pages = {};
  for (const t of (set ? set.types : ["default"])) { const pg = set && rpPage(set, t); if (pg) pages[t] = clonePage(pg); }
  CFG.pages[`${champ}|${role}|${id}`] = Object.keys(pages).length ? pages : {default: blankPage()};
  list.push({id, name: `${src.name} 2`.slice(0, 30), kind: src.kind, builtin: false});
  saveStyles(champ, role, list);
  chEdit = id; rpKey = `${champ}|${role}|${id}`; rpType = "default"; renderSettings();
}
let chDelArmed = null;
function chStyleDel(sid, btn){
  if (chDelArmed !== sid) { chDelArmed = sid; btn.classList.add("armed"); btn.textContent = T("Zeker weten?"); setTimeout(() => { if (chDelArmed === sid) { chDelArmed = null; renderSettings(); } }, 3000); return; }
  chDelArmed = null;
  const {champ, role} = chSel, list = stylesFor(champ, role), e = list.find(s => s.id === sid);
  if (!e) return;
  if (e.builtin) e.hidden = true;
  else { list.splice(list.indexOf(e), 1); delete (CFG.pages || {})[`${champ}|${role}|${sid}`]; }
  const p = CFG.profiles.find(q => q.champ === champ && q.role === role);
  if (p && p.fixed === sid) p.fixed = "";
  if (chEdit === sid) chEdit = null;
  saveStyles(champ, role, list); renderSettings();
}
function chEditToggle(sid){
  chEdit = chEdit === sid ? null : sid;
  if (chEdit) { rpKey = `${chSel.champ}|${chSel.role}|${sid}`; rpType = "default"; }
  renderSettings();
  if (chEdit) setTimeout(() => { const el = $("ch-editor"); if (el) el.scrollIntoView({block: "nearest", behavior: "smooth"}); }, 60);
}
function runePreview(pg){
  if (!pg) return "";
  const icon = id => { const m = perkMeta(id); return m.icon ? `<img src="${assetUrl(m.icon)}" title="${esc(m.name)}" alt="">` : `<i title="${esc(m.name)}">${esc(m.name.slice(0, 2))}</i>`; };
  const tree = id => { const st = styleOf(id); return st && st.icon ? `<img class="tr" src="${assetUrl(st.icon)}" title="${esc(st.name)}" alt="">` : ""; };
  return `<div class="ps-runes"><span class="ps-key">${icon(pg.perks[0])}</span>
    <span class="ps-small">${pg.perks.slice(1).map(icon).join("")}<b></b>${tree(pg.secondary)}${pg.sub.map(icon).join("")}</span></div>
    <div class="ps-names">${esc(perkMeta(pg.perks[0]).name)} · ${esc((styleOf(pg.secondary) || {}).name || "")}</div>`;
}
function rpEditorHtml(set){
  const pg = rpPage(set, rpType), prim = styleOf(pg.primary), sec = styleOf(pg.secondary);
  const typeLbl = Object.fromEntries(RUNES.types);
  const types = set.types.map(t => `<button class="${t === rpType ? "on" : ""}${rpDiffers(set, t) ? " diff" : ""}" onclick="rpType='${t}'; renderSettings()">${esc(T(typeLbl[t] || t))}</button>`).join("");
  const shardRows = (prim && prim.shards.length === 3) ? prim.shards : [];
  const own = ((CFG.pages || {})[set.key] || {})[rpType];
  return `<div class="rp-types-h"><span class="st-sub">${esc(T("Variant per type lane-tegenstander (optioneel). Een stipje = wijkt af van Standaard."))}</span></div>
    <div class="rp-types">${types}</div>
    <div class="rp-ed">
      <div><div class="rp-lbl">Primair</div>
        <div class="rp-trees">${RUNES.styles.map(st => treeBtn(st, st.id === pg.primary, `rpPrimary(${st.id})`)).join("")}</div>
        <div class="rp-tname">${esc(prim ? prim.name : "")}</div>
        ${prim ? prim.rows.slice(0, 4).map((row, i) => `<div class="rp-row">${row.map(id => runeBtn(id, i === 0 ? "key" : "", pg.perks[i] === id, `rpPerk(${i}, ${id})`)).join("")}</div>`).join("") : ""}
      </div>
      <div><div class="rp-lbl">Secundair</div>
        <div class="rp-trees">${RUNES.styles.filter(st => st.id !== pg.primary).map(st => treeBtn(st, st.id === pg.secondary, `rpSecondary(${st.id})`)).join("")}</div>
        <div class="rp-tname">${esc(sec ? sec.name : "")}</div>
        ${sec ? sec.rows.slice(1, 4).map(row => `<div class="rp-row">${row.map(id => runeBtn(id, "", pg.sub.includes(id), `rpSub(${id})`)).join("")}</div>`).join("") : ""}
        <div class="rp-lbl" style="margin-top:14px">Shards</div>
        ${shardRows.map((row, i) => `<div class="rp-row">${row.map(id => runeBtn(id, "shard", pg.shard_ids[i] === id, `rpShard(${i}, ${id})`)).join("")}</div>`).join("")}
      </div>
    </div>
    <div class="rp-acts"><button class="btn sm" onclick="rpCopyAll()">Deze pagina voor alle types gebruiken</button>
      ${own && (set.builtin || rpType !== "default") ? `<button class="btn sm" onclick="rpResetType()">${set.builtin ? "Deze variant terug naar standaard" : "Variant gelijk aan Standaard maken"}</button>` : ""}
      ${set.builtin && (CFG.pages || {})[set.key] ? `<button class="btn sm" onclick="rpResetSet(this)">Hele set terug naar standaard</button>` : ""}</div>`;
}
function renderChamps(){
  if (!RUNES || !RUNES.styles || !RUNES.styles.length) {
    $("settings-body").innerHTML = `${settingsTop()}<div class="st-empty">De runebomen zijn nog niet beschikbaar. Start League (of zorg voor internet) en open dit tabblad opnieuw.</div>`;
    RUNES = null; return;
  }
  const champs = chChamps();
  if (!chSel || !champs.includes(chSel.champ)) {
    const c = champs[0];                              // bovenaan staat je eerste pick
    if (c) { const pr = chPickRoles(c), roles = chRoles(c);
      chSel = {champ: c, role: pr.length ? (pr.includes(setRole) ? setRole : pr[0]) : roles.includes("MIDDLE") ? "MIDDLE" : roles[0] || "MIDDLE"}; }
    else chSel = null;
  }
  const item = c => {
    const roles = chPickRoles(c), main = roles[0] || "MIDDLE", st = chStatus(c, main);
    const on = chSel && chSel.champ === c;
    const xTitle = chRemoveArmed === c ? "Klik nog eens om te verwijderen" : "Verwijderen (ook uit je picklijst)";
    return `<div class="ch-item${on ? " on" : ""}" onclick="chPick(${c})">${chImg(c)}<div class="ch-it"><b class="notr">${esc(String(nameOf(c)))}</b>
        <small>${esc(roles.map(r => ROLE_LBL[r]).join(" · "))}</small><span class="ch-st${st === T("OP.GG-runes") ? "" : " own"}">${esc(st)}</span></div>
      <button class="ch-x${chRemoveArmed === c ? " armed" : ""}" title="${esc(T(xTitle))}" onclick="event.stopPropagation(); chRemoveChamp(${c})">${chRemoveArmed === c ? "?" : "×"}</button></div>`;
  };
  const list = (champs.length ? `<div class="ch-grp">${esc(T("Je picklijst"))}<span>${champs.length}</span></div>` + champs.map(item).join("")
      : `<div class="st-sub ch-none">${esc(T("Nog geen champions. Voeg er hieronder een toe: hij komt dan ook in je picklijst."))}</div>`)
    + `<div class="st-add"><input class="inp" id="ch-new-champ" list="champ-names" placeholder="Champion..." style="flex:1"
      onkeydown="if(event.key==='Enter') chAddChamp()"><button class="btn sm" onclick="chAddChamp()">Toevoegen</button></div>`;
  let detail = `<div class="st-empty">Kies links een champion of voeg er een toe.</div>`;
  if (chSel) {
    const {champ, role} = chSel;
    const all = stylesFor(champ, role), styles = all.filter(s => !s.hidden), hidden = all.filter(s => s.hidden);
    const p = profGet(champ, role), mode = modeOf(p, champ, role, styles);
    const inherited = !CFG.profiles.some(q => q.champ === champ && q.role === role) && CFG.profiles.some(q => q.champ === champ && q.role === "ALL");
    const fixedId = styles.some(s => s.id === p.fixed) ? p.fixed : (styles[0] || {}).id;
    const pickR = chPickRoles(champ);
    const roleTabs = ROLES_ORDER.map(r => `<button class="${r === role ? "on" : ""}${stylesFor(champ, r).some(s => !s.hidden) ? " has" : ""}${pickR.includes(r) ? " pk" : ""}" onclick="chPick(${champ}, '${r}')"${pickR.includes(r) ? ` title="${esc(T("In je picklijst voor deze rol"))}"` : ""}>${ROLE_LBL[r]}</button>`).join("");
    const pickPos = pickR.includes(role) ? CFG.pick[role].findIndex(c => c.id === champ) + 1 : 0;
    const pickInfo = pickPos ? `<div class="ch-pickinfo"><span class="ch-pk">★</span>${esc(TF("Pick #{p0} in je picklijst voor {p1}", pickPos, ROLE_LBL[role]))}${modeOf(p, champ, role, styles) === "online" ? ` · <span class="dim">${esc(T("Fritz gebruikt nu de OP.GG-runes. Maak hieronder een playstyle of kies 'Slim per game' voor je eigen runes."))}</span>` : ""}</div>`
      : `<div class="ch-pickinfo dim">${pickR.length ? esc(TF("In je picklijst voor {p0}", pickR.map(r => ROLE_LBL[r]).join(" · "))) + " · " : ""}<a class="ch-pkadd" onclick="chPickAddRole(${champ}, '${role}')">${esc(TF("+ ook in je picklijst voor {p0}", ROLE_LBL[role]))}</a></div>`;
    const modeCard = (m, icon, title, desc, extra) => `<button class="md-card${mode === m ? " on" : ""}${(m === "smart" || m === "fixed") && !styles.length ? " off" : ""}"
        onclick="${(m === "smart" || m === "fixed") && !styles.length ? "" : `profSet(${champ}, '${role}', {runes: '${m}'${m === "fixed" ? `, fixed: '${fixedId}'` : ""}})`}">
        <span class="md-ico">${icon}</span><b>${esc(T(title))}</b><small>${esc(T(desc))}</small>${extra || ""}</button>`;
    const fixedSel = styles.length ? `<select class="inp md-sel" onclick="event.stopPropagation()" onchange="profSet(${champ}, '${role}', {runes: 'fixed', fixed: this.value})">${styles.map(s => `<option value="${s.id}"${s.id === fixedId ? " selected" : ""}>${esc(s.name)}</option>`).join("")}</select>` : "";
    const cards = styles.map((s, i) => {
      const pg = stylePage(champ, role, s.id);
      const badge = i === 0 ? `<span class="ps-badge">${esc(T("Standaard"))}</span>` : "";
      const fixedBadge = mode === "fixed" && s.id === fixedId ? `<span class="ps-badge fix">${esc(T("Altijd"))}</span>` : "";
      const when = mode === "smart" && styles.length > 1 ? `<div class="ps-when"><b>${esc(T("Fritz kiest dit als"))}</b> ${esc(T(KIND_WHEN[s.kind] || ""))}${i === 0 ? ` · ${esc(T("en als niets anders past"))}` : ""}</div>` : "";
      return `<div class="ps-card${chEdit === s.id ? " edit" : ""}${mode === "fixed" && s.id !== fixedId ? " dim" : ""}" style="--d:${i * 60}ms">
        <div class="ps-top"><input class="inp ps-name" value="${esc(s.name)}" onchange="chStyleSet('${s.id}', {name: this.value.trim().slice(0, 30) || '${esc(s.name)}'})">
          <select class="inp ps-kind" onchange="chStyleSet('${s.id}', {kind: this.value})">${opt(RUNES.kinds.map(([k, l]) => [k, T(l)]), s.kind)}</select></div>
        <div class="ps-badges">${badge}${fixedBadge}${s.builtin ? `<span class="ps-badge dim">${esc(T("van Fritz"))}</span>` : ""}</div>
        ${runePreview(pg)}${when}
        <div class="ps-acts"><button class="btn sm${chEdit === s.id ? " on" : ""}" onclick="chEditToggle('${s.id}')">${esc(T(chEdit === s.id ? "Klaar" : "Runes bewerken"))}</button>
          ${i > 0 ? `<button class="btn sm" onclick="chStyleFirst('${s.id}')">${esc(T("Als standaard"))}</button>` : ""}
          <button class="btn sm" onclick="chStyleCopy('${s.id}')" title="${esc(T("Kopie maken"))}">⧉</button>
          <button class="btn sm" onclick="chStyleDel('${s.id}', this)" title="${esc(T(s.builtin ? "Verbergen" : "Verwijderen"))}">✕</button></div>
      </div>`;
    }).join("");
    const addCard = chAddOpen
      ? `<div class="ps-card ps-new"><div class="card-t">${esc(T("Nieuwe playstyle"))}</div>
          <input class="inp" id="ch-new-name" placeholder="${esc(T("Naam, bijv. AP of Tank"))}" maxlength="30" onkeydown="if(event.key==='Enter') chAddStyle()">
          <select class="inp" id="ch-new-kind">${opt(RUNES.kinds.map(([k, l]) => [k, T(l)]), "tank")}</select>
          <div class="st-sub">${esc(T("Fritz begint met een kopie van je standaard-pagina; die pas je daarna aan."))}</div>
          <div class="ps-acts"><button class="btn sm" onclick="chAddStyle()">${esc(T("Toevoegen"))}</button><button class="btn sm" onclick="chAddOpen=false; renderSettings()">${esc(T("Annuleren"))}</button></div></div>`
      : `<button class="ps-card ps-plus" onclick="chAddOpen=true; renderSettings(); setTimeout(() => $('ch-new-name').focus(), 30)"><span>+</span>${esc(T("Playstyle toevoegen"))}</button>`;
    const editSet = chEdit && rpSets().find(x => x.key === `${champ}|${role}|${chEdit}`);
    if (editSet && !editSet.types.includes(rpType)) rpType = "default";
    const editStyle = styles.find(s => s.id === chEdit);
    const ksList = META.keystones || [];
    const ksOpts = [[0, T("Geen voorkeur")]].concat(ksList.map(k => [k.id, `${k.name}${k.style_name ? " · " + k.style_name : ""}`]));
    detail = `<div class="ch-head">${chImg(champ)}<div><div class="ch-name notr">${esc(String(nameOf(champ)))}</div>
        <div class="st-seg ch-roles">${roleTabs}</div>${pickInfo}</div>
        <button class="btn sm ch-del${chRemoveArmed === champ ? " armed" : ""}" onclick="chRemoveChamp(${champ})" title="${esc(T("Deze champion uit je picklijst (alle rollen) en al zijn instellingen verwijderen."))}">${esc(T(chRemoveArmed === champ ? "Zeker weten?" : "Champion verwijderen"))}</button></div>
      ${inherited ? `<div class="st-sub ch-note">${esc(T("Deze rol gebruikt nu de instellingen voor 'alle rollen'. Pas je hier iets aan, dan geldt dat alleen voor deze rol."))}</div>` : ""}
      <div class="ch-step"><span class="ch-num">1</span><div class="st-t">${esc(T("Hoe kiest Fritz je runes?"))}</div></div>
      <div class="md-grid">
        ${modeCard("smart", "✦", "Slim per game", "Fritz kiest per game de playstyle die het best past bij je matchup en beide teams.")}
        ${modeCard("fixed", "⚑", "Altijd dezelfde", "Altijd dezelfde playstyle, bijvoorbeeld als je altijd tank wilt spelen.", mode === "fixed" ? fixedSel : "")}
        ${modeCard("online", "◎", "OP.GG", "De runes die nu het best scoren voor deze matchup (internet nodig).")}
        ${modeCard("off", "✋", "Niet aanpassen", "Fritz laat je runes met rust.")}
      </div>
      ${mode === "online" ? `<div class="ch-extra"><span>${esc(T("Vaste keystone"))}</span><select class="inp" style="width:auto" onchange="profSet(${champ}, '${role}', {keystone: +this.value || 0})">${opt(ksOpts, p.keystone || 0)}</select>
        <span>${esc(T("Voorkeur"))}</span><select class="inp" style="width:auto" onchange="profSet(${champ}, '${role}', {style: this.value})">${opt([["auto", T("Geen voorkeur")], ["tank", T("Alleen tank")], ["damage", T("Alleen damage")]], p.style)}</select></div>` : ""}
      <div class="ch-step"><span class="ch-num">2</span><div class="st-t">${esc(T("Playstyles"))}</div>
        <div class="st-sub">${esc(T(styles.length > 1 ? "Elke playstyle heeft een eigen rune page. Die met het label Standaard gebruikt Fritz als niets anders past." : styles.length ? "Voeg een tweede playstyle toe (bijv. AP of Tank) om Fritz per game te laten kiezen." : "Nog geen eigen playstyles: Fritz gebruikt OP.GG. Voeg er een toe om je eigen rune page te gebruiken."))}</div></div>
      <div class="ps-grid">${cards}${addCard}</div>
      ${hidden.length ? `<div class="st-sub ch-hidden">${esc(T("Verborgen"))}: ${hidden.map(s => `<a onclick="chStyleSet('${s.id}', {hidden: false})">${esc(s.name)} ↺</a>`).join(" ")}</div>` : ""}
      ${editSet ? `<div class="st-panel ch-editor" id="ch-editor"><div class="ch-ed-h">${esc(T("Runes van"))} <b>${esc(editStyle ? editStyle.name : "")}</b></div>${rpEditorHtml(editSet)}</div>` : ""}
      <div class="ch-step"><span class="ch-num">3</span><div class="st-t">${esc(T("Spells en build"))}</div></div>
      <div class="ch-extra">
        ${spellPickHtml(champ, role, p)}
        <label class="st-chk"><input type="checkbox"${p.items !== false ? " checked" : ""} onchange="profSet(${champ}, '${role}', {items: this.checked})">${esc(T("Build van OP.GG als item set"))}</label>
      </div>`;
  }
  const scroll = $("settings-body").scrollTop;
  $("settings-body").innerHTML = `${settingsTop()}
    <div class="ch-wrap"><div class="st-panel ch-list">${list}</div><div class="st-panel ch-detail">${detail}</div></div>
    <datalist id="champ-names">${Object.keys(NAMES).sort().map(n => `<option value="${esc(n)}">`).join("")}</datalist>`;
  $("settings-body").scrollTop = scroll;
}

// ======== Instellingen ========
let CFG = null, META = null, NAMES = {}, setRole = "MIDDLE", saveTimer = null, dragInfo = null;
let setPage = "general", RUNES = null, rpKey = null, rpType = "default";
async function loadSettings(force){
  if (CFG && !force) return renderSettings();
  try {
    const [d, c] = await Promise.all([fetch("/api/config", {cache: "no-store"}).then(r => r.json()),
                                      fetch("/api/champions", {cache: "no-store"}).then(r => r.json())]);
    CFG = d.config; META = d; NAMES = c.names || {};
    renderSettings();
  } catch (e) { $("settings-body").innerHTML = `<div class="st-empty">Instellingen laden lukte niet.</div>`; }
}
const nameOf = id => (Object.entries(NAMES).find(([, v]) => v === id) || [])[0] ||
  ((CFG && [].concat(...Object.values(CFG.pick), ...Object.values(CFG.ban)).find(c => c.id === id)) || {}).name || `#${id}`;
function lookupChamp(v){
  v = String(v || "").trim().toLowerCase();
  if (!v) return null;
  const norm = x => x.toLowerCase().replace(/[^a-z0-9]/g, "");
  const all = Object.entries(NAMES);
  const hit = all.find(([n]) => n.toLowerCase() === v) || all.find(([n]) => norm(n) === norm(v));
  if (hit) return hit[1];
  const pre = all.filter(([n]) => norm(n).startsWith(norm(v)));
  return pre.length === 1 ? pre[0][1] : null;
}
function artSourceChanged(){
  // na het opslaan de artwork opnieuw ophalen met de nieuwe keuze
  setTimeout(() => {
    ART_CACHE.clear();
    showMode = false; clearTimeout(showTimer);
    loadShowcase();
    if (tab === "stats") { statsAt = 0; loadStats(); }
  }, 700);
}
function saveSettings(){
  clearTimeout(saveTimer);
  saveTimer = setTimeout(async () => {
    try {
      const r = await fetch("/api/config", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"},
                                           body: JSON.stringify({config: CFG})});
      if (r.ok) { CFG = (await r.json()).config; const el = $("st-saved"); if (el) { el.classList.add("on"); setTimeout(() => el.classList.remove("on"), 1500); } }
    } catch (e) {}
  }, 350);
}
// persoonlijke bans: champions waartegen jij het vaakst verliest (uit je eigen games, per rol)
function personalBansHtml(){
  const lst = ((META && META.personal_bans) || {})[setRole] || [];
  if (!lst.length) return `<div class="pb-box"><div class="st-sub">${esc(T("Nog geen duidelijke lastige tegenstanders voor deze rol. Fritz heeft minstens 10 geanalyseerde games nodig en 3 games tegen dezelfde champion; tot die tijd gebruikt hij je banlijst hieronder."))}</div></div>`;
  return `<div class="pb-box"><div class="st-sub">${esc(T("Fritz bant de eerste die beschikbaar is · uit je eigen games, wordt vanzelf bijgewerkt"))}</div>
    <div class="pb-list">${lst.map((c, i) => `<span class="pb-chip"><span class="nr">${i + 1}</span>${chImg(c.id)}<span class="notr">${esc(c.name)}</span>
      <small class="st-l">${pct(c.wins, c.games)}%</small><small>${c.games} ${esc(T("games"))}</small></span>`).join("")}</div></div>`;
}
function chipList(kind){
  const lst = CFG[kind][setRole] || [];
  return `<div class="clist" data-kind="${kind}">` + (lst.map((c, i) =>
    `<span class="cchip" draggable="true" data-i="${i}"><span class="nr">${i + 1}</span>${chImg(c.id)}${esc(c.name)}${kind === "pick" ? chipRunes(c.id) : ""}<span class="x" title="Verwijderen" onclick="rmChamp('${kind}', ${i})">×</span></span>`).join("")
    || `<span class="st-sub">${kind === "pick" ? "Leeg: Fritz pickt in deze rol niets." : "Leeg: Fritz bant in deze rol niets."}</span>`) + `</div>`;
}
// Knopje op een pick: rechtstreeks naar Instellingen > Champions voor deze champion en rol.
function chipRunes(cid){
  const own = RUNES && RUNES.styles ? stylesFor(cid, setRole).some(s => !s.hidden) || CFG.profiles.some(p => p.champ === cid && (p.role === setRole || p.role === "ALL"))
    : CFG.profiles.some(p => p.champ === cid) || Object.keys(CFG.pages || {}).some(k => k.startsWith(cid + "|" + setRole + "|"));
  return `<span class="cc-rn${own ? " own" : ""}" title="${esc(T(own ? "Runes en playstyles aanpassen (eigen instellingen)" : "Runes en playstyles instellen (nu OP.GG)"))}" onclick="event.stopPropagation(); chOpen(${cid}, '${setRole}')">✦</span>`;
}
async function chOpen(cid, role){
  await openChamps();
  if (!RUNES || !RUNES.styles) return;
  chPick(cid, role);
  const d = $("settings-body"); if (d) d.scrollTop = 0;
}
function addBox(kind){
  return `<div class="st-add"><input class="inp" id="add-${kind}" list="champ-names" placeholder="Champion toevoegen..." style="flex:1"
    onkeydown="if(event.key==='Enter') addChamp('${kind}')"><button class="btn sm" onclick="addChamp('${kind}')">Toevoegen</button></div>`;
}
function addChamp(kind){
  const inp = $("add-" + kind), id = lookupChamp(inp.value);
  if (!id) { inp.classList.add("bad"); setTimeout(() => inp.classList.remove("bad"), 900); return; }
  const lst = CFG[kind][setRole];
  if (!lst.some(c => c.id === id) && lst.length < 12) lst.push({id, name: nameOf(id)});
  saveSettings(); renderSettings();
  setTimeout(() => { const i = $("add-" + kind); if (i) i.focus(); }, 0);
}
function rmChamp(kind, i){ CFG[kind][setRole].splice(i, 1); saveSettings(); renderSettings(); }
function moveChamp(kind, from, to){
  const lst = CFG[kind][setRole];
  if (from === to || from < 0 || to < 0 || from >= lst.length || to >= lst.length) return;
  lst.splice(to, 0, lst.splice(from, 1)[0]);
  saveSettings(); renderSettings();
}
function opt(list, cur){ return list.map(([v, l]) => `<option value="${v}"${String(cur) === String(v) ? " selected" : ""}>${esc(l)}</option>`).join(""); }
function spellOpts(){ return Object.entries(META.spells).map(([k, v]) => [k, v]); }
function profRow(p, i){
  const ks = META.keystones.length ? META.keystones : [];
  const ksOpts = [[0, "Geen voorkeur"]].concat(ks.map(k => [k.id, `${k.name}${k.style_name ? " · " + k.style_name : ""}`]));
  if (p.keystone && !ks.some(k => k.id === p.keystone)) ksOpts.push([p.keystone, `Rune ${p.keystone}`]);
  const sel = (field, list) => `<select class="inp" onchange="setProf(${i}, '${field}', this.value)">${opt(list, p[field])}</select>`;
  return `<div class="st-prof"><div class="who">${chImg(p.champ)}<span>${esc(nameOf(p.champ))}</span></div>
    ${sel("role", [["ALL", "Alle rollen"], ["TOP", "Top"], ["JUNGLE", "Jungle"], ["MIDDLE", "Mid"], ["BOTTOM", "Bot"], ["UTILITY", "Support"]])}
    ${sel("runes", [["auto", "Automatisch"], ["online", "OP.GG"], ["fritz", "Fritz-pagina's"], ["off", "Niet aanpassen"]])}
    ${sel("keystone", ksOpts)}
    ${sel("style", [["auto", "Automatisch"], ["tank", "Alleen tank"], ["damage", "Alleen damage"]])}
    ${sel("spell", [[0, "Standaard"]].concat(spellOpts()))}
    <label class="st-chk"><input type="checkbox"${p.items ? " checked" : ""} onchange="setProf(${i}, 'items', this.checked)">Items</label>
    <span class="x" title="Profiel verwijderen" onclick="rmProf(${i})">×</span></div>`;
}
function setProf(i, field, v){
  const p = CFG.profiles[i];
  if (field === "role" && CFG.profiles.some((q, j) => j !== i && q.champ === p.champ && q.role === v)) { renderSettings(); return; }
  p[field] = ["keystone", "spell"].includes(field) ? (+v || 0) : v;
  saveSettings(); renderSettings();
}
function rmProf(i){ CFG.profiles.splice(i, 1); saveSettings(); renderSettings(); }
function addProf(){
  const inp = $("add-prof"), id = lookupChamp(inp.value);
  if (!id) { inp.classList.add("bad"); setTimeout(() => inp.classList.remove("bad"), 900); return; }
  const used = CFG.profiles.filter(p => p.champ === id).map(p => p.role);
  const role = ["ALL", "TOP", "JUNGLE", "MIDDLE", "BOTTOM", "UTILITY"].find(r => !used.includes(r));
  if (!role) return;
  CFG.profiles.push({champ: id, role, runes: "auto", keystone: 0, style: "auto", spell: 0, items: true});
  saveSettings(); renderSettings();
}
let resetArmed = null;
async function resetCfg(btn){
  if (!resetArmed) { btn.classList.add("armed"); btn.textContent = "Zeker weten?"; resetArmed = setTimeout(() => { resetArmed = null; renderSettings(); }, 3000); return; }
  clearTimeout(resetArmed); resetArmed = null;
  const r = await fetch("/api/config-reset", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"}, body: "{}"});
  if (r.ok) { CFG = (await r.json()).config; renderSettings(); }
}
// ---- Picken: slim of vaste volgorde (per rol) ----
function pickMode(role){ return ((CFG.pick_mode || {})[role]) || "smart"; }
function setPickMode(m){ CFG.pick_mode = CFG.pick_mode || {}; CFG.pick_mode[setRole] = m; saveSettings(); renderSettings(); }
// ---- Wissels in champ select: pick-order en rol-wissels ----
const SW_ROLES = ["TOP", "JUNGLE", "MIDDLE", "BOTTOM", "UTILITY"];
function swCfg(){
  CFG.swaps = CFG.swaps || {};
  const w = CFG.swaps;
  w.po = w.po || {}; w.role = w.role || {};
  SW_ROLES.forEach(r => { if (!Array.isArray(w.po[r])) w.po[r] = [1, 2, 3, 4, 5]; if (!Array.isArray(w.role[r])) w.role[r] = r === "MIDDLE" ? [] : ["MIDDLE"]; });
  w.po_else = w.po_else || "ignore"; w.role_else = w.role_else || "decline";
  return w;
}
function swPo(role, n){
  const w = swCfg(), l = w.po[role];
  w.po[role] = l.includes(n) ? l.filter(x => x !== n) : [...l, n].sort();
  saveSettings(); renderSettings();
}
function swPoRow(role, all){ const w = swCfg(); w.po[role] = all ? [1, 2, 3, 4, 5] : []; saveSettings(); renderSettings(); }
function swRole(from, to){
  const w = swCfg(), l = w.role[from];
  w.role[from] = l.includes(to) ? l.filter(x => x !== to) : SW_ROLES.filter(x => x === to || l.includes(x));
  saveSettings(); renderSettings();
}
function swElse(k, v){ swCfg()[k] = v; saveSettings(); renderSettings(); }
function swapSection(){
  const w = swCfg();
  const head = (cols) => `<div class="sw-h"></div>${cols.map(c => `<div class="sw-h">${c}</div>`).join("")}`;
  const po = SW_ROLES.map(r => `<div class="sw-r" onclick="swPoRow('${r}', ${w.po[r].length < 5})" title="${esc(T("Klik: alles aan of uit"))}">${ROLE_LBL[r]}</div>` +
      [1, 2, 3, 4, 5].map(n => `<button class="sw-c${w.po[r].includes(n) ? " on" : ""}" onclick="swPo('${r}', ${n})">${w.po[r].includes(n) ? "✓" : ""}</button>`).join("")).join("");
  const ro = SW_ROLES.map(r => `<div class="sw-r">${ROLE_LBL[r]}</div>` +
      SW_ROLES.map(t => t === r ? `<div class="sw-c self">·</div>`
        : `<button class="sw-c${w.role[r].includes(t) ? " on" : ""}" onclick="swRole('${r}', '${t}')" title="${esc(TF("Van {p0} naar {p1}", ROLE_LBL[r], ROLE_LBL[t]))}">${w.role[r].includes(t) ? "✓" : ""}</button>`).join("")).join("");
  const sel = (k, opts) => `<select class="inp" style="width:auto" onchange="swElse('${k}', this.value)">${opt(opts, w[k])}</select>`;
  return `<div class="st-sec"><div class="st-h"><div class="st-t">Wissels in champ select</div>
      <div class="st-sub">${esc(T("Wat Fritz meteen accepteert als een teamgenoot wil ruilen"))}</div></div>
    <div class="st-grid st-grid2">
      <div class="st-panel"><div class="card-t">Pick-order</div>
        <div class="st-sub">${esc(T("Rij: de rol die je hebt · kolom: de pick-plek die je dan krijgt"))}</div>
        <div class="sw-grid">${head(["#1", "#2", "#3", "#4", "#5"])}${po}</div>
        <div class="sw-else"><span>${esc(T("Andere verzoeken:"))}</span>${sel("po_else", [["ignore", T("aan mij laten")], ["decline", T("na 6 s afwijzen")]])}</div></div>
      <div class="st-panel"><div class="card-t">Rol-wissels</div>
        <div class="st-sub">${esc(T("Rij: de rol die je hebt · kolom: de rol die je dan krijgt"))}</div>
        <div class="sw-grid">${head(SW_ROLES.map(r => ROLE_LBL[r]))}${ro}</div>
        <div class="sw-else"><span>${esc(T("Andere verzoeken:"))}</span>${sel("role_else", [["decline", T("na 6 s afwijzen")], ["ignore", T("aan mij laten")]])}</div></div>
    </div></div>`;
}
function settingsTop(){
  return `<div class="st-top"><div class="st-seg">
    <button class="${setPage === "general" ? "on" : ""}" onclick="setPage='general'; renderSettings()">Algemeen</button>
    <button class="${setPage === "champs" ? "on" : ""}" onclick="openChamps()">Champions</button></div>
    <span class="st-saved" id="st-saved">Opgeslagen ✔</span></div>`;
}
function renderSettings(){
  if (!CFG || !META) return;
  if (setPage === "champs") return renderChamps();
  const r = setRole;
  const segs = ["TOP", "JUNGLE", "MIDDLE", "BOTTOM", "UTILITY"].map(x =>
    `<button class="${x === r ? "on" : ""}" onclick="setRole='${x}'; renderSettings()">${ROLE_LBL[x]}</button>`).join("");
  const scroll = $("settings-body").scrollTop;
  $("settings-body").innerHTML = `
    ${settingsTop()}
    <div class="st-sec"><div class="st-h"><div class="st-t">Per rol</div><div class="st-seg">${segs}</div></div>
      <div class="st-grid st-grid2">
        <div class="st-panel"><div class="pb-head"><div class="card-t">Pick-volgorde</div>
            <div class="st-seg pb-seg">${[["smart", T("Slim")], ["order", T("Vaste volgorde")]].map(([k, l]) => `<button class="${pickMode(r) === k ? "on" : ""}" onclick="setPickMode('${k}')">${esc(l)}</button>`).join("")}</div></div>
          <div class="st-sub">${esc(T(pickMode(r) === "smart"
            ? "Fritz kiest uit deze lijst wie het best past bij je team en de tegenstanders die al bekend zijn. Weet hij nog te weinig (bijvoorbeeld bij first pick), dan pakt hij je #1."
            : "Fritz pakt altijd de eerste die beschikbaar is, wat de rest ook kiest."))}</div>
          <div class="st-sub">${esc(T("Sleep om te ordenen · ✦ voor runes en playstyles"))}</div>${chipList("pick")}${addBox("pick")}</div>
        <div class="st-panel"><div class="pb-head"><div class="card-t">Bans</div>
            <div class="st-seg pb-seg">${[["list", T("Banlijst")], ["personal", T("Persoonlijk")]].map(([k, l]) => `<button class="${(CFG.ban_source || "list") === k ? "on" : ""}" onclick="CFG.ban_source = '${k}'; saveSettings(); renderSettings()">${esc(l)}</button>`).join("")}</div></div>
          ${CFG.ban_source === "personal" ? personalBansHtml() : ""}
          <div class="st-sub">${esc(T(CFG.ban_source === "personal" ? "Aanvulling als er te weinig persoonlijke bans zijn · sleep om te ordenen" : "De eerste beschikbare wordt gebanned · sleep om te ordenen"))}</div>${chipList("ban")}${addBox("ban")}</div>
      </div></div>
    ${swapSection()}
    <div class="st-sec"><div class="st-h"><div class="st-t">Champions</div>
        <div class="st-sub">${esc(T("Runes, playstyles, spells en build per champion en rol"))}</div></div>
      <button class="st-panel ch-promo" onclick="openChamps()"><span class="ch-promo-ico">✦</span>
        <span><b>Per champion instellen</b><small>Bijvoorbeeld: Sion mid met een Tank- en een AP-pagina, en Fritz laten kiezen welke past bij de matchup. Of altijd tank.</small></span>
        <span class="ch-promo-go">›</span></button></div>
    ${notifySection()}
    <div class="st-sec"><div class="st-h"><div class="st-t">Overig</div></div>
      <div class="st-panel st-opts">
        <label class="st-chk"><input type="checkbox"${CFG.items ? " checked" : ""} onchange="CFG.items = this.checked; saveSettings()">
          Build van OP.GG als item set in de winkel zetten <span class="st-sub">(per champion uit te zetten)</span></label>
        <label class="st-chk"><input type="checkbox"${CFG.accent !== false ? " checked" : ""} onchange="CFG.accent = this.checked; saveSettings()">
          Dashboard laten meekleuren met de splash art van je gekozen champion</label>
        <div class="row"><span>Artwork:</span>
          <select class="inp" style="width:auto" onchange="CFG.art = this.value; saveSettings(); artSourceChanged()">${opt([["all", "Officiële video's + mijn eigen artwork"], ["own", "Alleen mijn eigen artwork (map eigen_art)"]], CFG.art || "all")}</select>
          <span class="st-sub">${META && META.own_count ? (META.own_count === 1 ? T("1 eigen bestand") : TF("{p0} eigen bestanden", META.own_count)) : T("nog geen eigen bestanden: dan blijven de officiële video's te zien")}</span></div>
        <div class="row"><span>Leren van mijn eigen games:</span>
          <select class="inp" style="width:auto" onchange="CFG.learn = this.value; saveSettings()">${opt([["off", "Uit"], ["suggest", "Alleen tips in het logboek"], ["auto", "Automatisch de beste pagina gebruiken"]], CFG.learn)}</select>
          <span class="st-sub">pas na minstens 4 games met een pagina</span></div>
        <div class="row"><button class="btn sm" onclick="resetCfg(this)">Standaard herstellen</button>
          <span class="st-sub">zet pick/ban-lijsten, spells en profielen terug naar de standaard van het script</span></div>
      </div></div>
    <datalist id="champ-names">${Object.keys(NAMES).sort().map(n => `<option value="${esc(n)}">`).join("")}</datalist>`;
  $("settings-body").scrollTop = scroll;
  document.querySelectorAll("#settings-body .clist").forEach(box => {
    const kind = box.dataset.kind;
    box.querySelectorAll(".cchip").forEach(ch => {
      ch.addEventListener("dragstart", e => { dragInfo = {kind, i: +ch.dataset.i}; ch.classList.add("drag"); e.dataTransfer.effectAllowed = "move"; e.dataTransfer.setData("text/plain", ch.dataset.i); });
      ch.addEventListener("dragend", () => { ch.classList.remove("drag"); dragInfo = null; });
      ch.addEventListener("dragover", e => { if (dragInfo && dragInfo.kind === kind) { e.preventDefault(); ch.classList.add("over"); } });
      ch.addEventListener("dragleave", () => ch.classList.remove("over"));
      ch.addEventListener("drop", e => { e.preventDefault(); ch.classList.remove("over"); if (dragInfo && dragInfo.kind === kind) moveChamp(kind, dragInfo.i, +ch.dataset.i); });
    });
  });
}

document.addEventListener("DOMContentLoaded", () => {});
async function poll(){
  try {
    const r = await fetch("/api/state?since=" + since, {cache: "no-store"});
    const s = await r.json();
    fails = 0; if (!quitting) $("offline").style.display = "none";
    if (!built) { build(s); showArt(0); }
    update(s);
    autoTab(s);
    renderLive(s);
    if (tab === "stats" && Date.now() - statsAt > 15000) loadStats();
  } catch (e) {
    if (++fails >= 3 && !quitting) $("offline").style.display = "flex";
  }
  setTimeout(poll, 700);
}

async function toggle(k){
  if (IS_OBS) return;
  const el = $("tg-" + k), on = !el.classList.contains("on");
  el.classList.toggle("on", on); $("card-" + k).classList.toggle("off", !on);
  try { await fetch("/api/toggle", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"}, body: JSON.stringify({feature: k, on})}); } catch (e) {}
}

async function stopApp(){
  const b = $("stop");
  if (!stopArmed) {
    stopArmed = true; b.classList.add("armed"); b.textContent = "Zeker? Klik nog eens";
    setTimeout(() => { stopArmed = false; b.classList.remove("armed"); b.textContent = "Stop app"; }, 3000);
    return;
  }
  quitting = true;
  $("offline-title").textContent = "App wordt afgesloten...";
  $("offline-sub").textContent = "Alles wordt gestopt, dit venster sluit vanzelf.";
  $("offline").style.display = "flex";
  try { await fetch("/api/quit", {method: "POST", headers: {"X-Token": TOKEN}}); } catch (e) {}
  setTimeout(() => { try { window.close(); } catch (e) {} }, 1200);
}
let quitting = false;
// Alleen het app-venster sluit de app af; een OBS-bron of extra tabblad niet.
// ---- venstergrootte onthouden: Fritz opent de volgende keer precies zo ----
function winInfo(){
  const maxed = outerWidth >= screen.availWidth - 4 && outerHeight >= screen.availHeight - 4;
  return {w: outerWidth, h: outerHeight, x: screenX, y: screenY, max: maxed,
          ew: Math.max(0, outerWidth - innerWidth), eh: Math.max(0, outerHeight - innerHeight)};
}
let winLast = "", winSeen = "";
function winWatch(){
  const i = winInfo(), k = JSON.stringify(i);
  if (k === winSeen && k !== winLast && i.w > 200 && !document.hidden) {     // pas opslaan als het even stilstaat
    winLast = k;
    fetch("/api/window", {method: "POST", headers: {"X-Token": TOKEN, "Content-Type": "application/json"}, body: k}).catch(() => {});
  }
  winSeen = k;
}
if (IS_APP) { setInterval(winWatch, 1500); setTimeout(() => { winSeen = winLast = JSON.stringify(winInfo()); }, 2500); }
if (IS_APP) window.addEventListener("pagehide", () => {
  try {
    const i = winInfo();
    navigator.sendBeacon(`/api/closed?t=${TOKEN}&w=${i.w}&h=${i.h}&x=${i.x}&y=${i.y}&m=${i.max ? 1 : 0}&ew=${i.ew}&eh=${i.eh}`);
  } catch (e) {}
});
poll();
</script>
</body>
</html>
'''


# ---- Dashboard-instellingen (bijv. hoogte van de art) ---------------------

# ---- Veilig opslaan ---------------------------------------------------------------
# Eerst naar een tijdelijk bestand, dan in één keer vervangen: zo raakt een bestand nooit half geschreven
# (bijvoorbeeld als Fritz precies tijdens het opslaan wordt afgesloten). Lukt opslaan niet, dan onthoudt
# Fritz dat en laat hij bovenin het dashboard zien wat er mis is, in plaats van het stil te negeren.
_SAVE_LOCK = threading.Lock()
STORE_PROBLEM = {"msg": "", "path": ""}


def write_safely(path, text, backup=False):
    """Schrijft text naar path. Geeft True als het gelukt is."""
    tmp = path.with_name(path.name + ".tmp")
    try:
        with _SAVE_LOCK:
            path.parent.mkdir(parents=True, exist_ok=True)
            tmp.write_text(text, encoding="utf-8")
            if backup and path.exists():
                try:
                    shutil.copyfile(path, path.with_name(path.stem + ".reserve.json"))
                except OSError:
                    pass
            os.replace(tmp, path)
        if STORE_PROBLEM["msg"] == "save":
            STORE_PROBLEM.update(msg="", path="")
        return True
    except OSError:
        if STORE_PROBLEM["msg"] != "temp":
            STORE_PROBLEM.update(msg="save", path=str(path.parent))
        return False


def read_json_safely(path, kind):
    """Leest een JSON-bestand; is het kapot, dan de reservekopie. Het kapotte bestand wordt bewaard."""
    for f in (path, path.with_name(path.stem + ".reserve.json")):
        try:
            data = json.loads(f.read_text(encoding="utf-8"))
            if isinstance(data, kind):
                return data
        except FileNotFoundError:
            continue
        except (OSError, ValueError):
            try:
                shutil.copyfile(f, f.with_name(f.stem + f".kapot-{int(time.time())}.json"))
            except OSError:
                pass
    return kind()


def _running_from_temp():
    """Draait Fritz direct uit een zip of een tijdelijke map? Dan gaan wijzigingen verloren."""
    p = str(APP_DIR).lower().replace("/", "\\")
    tmp = os.environ.get("TEMP", "") or os.environ.get("TMP", "")
    return ".zip\\" in p + "\\" or bool(tmp and p.startswith(tmp.lower().replace("/", "\\")))


def _check_storage():
    """Bij het starten: kan Fritz in de map gegevens schrijven?"""
    if os.name == "nt" and _running_from_temp():
        STORE_PROBLEM.update(msg="temp", path=str(APP_DIR))
        return
    probe = DATA_DIR / ".schrijftest"
    try:
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        probe.write_text("ok", encoding="utf-8")
        probe.unlink()
    except OSError:
        STORE_PROBLEM.update(msg="save", path=str(DATA_DIR))


_check_storage()


def load_settings():
    return read_json_safely(SETTINGS_FILE, dict)


SETTINGS = load_settings()
LANG = SETTINGS.get("lang") if SETTINGS.get("lang") in dict(LANGUAGES) else "nl"


def save_settings():
    try:
        text = json.dumps(SETTINGS, indent=2)
    except (TypeError, ValueError, RuntimeError):
        return False
    return write_safely(SETTINGS_FILE, text, backup=True)


def art_y(cid, default):
    return default          # zelf bijstellen kan niet meer: altijd de vaste hoogte


APP_ICON_PNG = base64.b64decode("""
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
CdDjQAEUMwClwqzJFR+pBTiQ/psGSn8eSv/H3gTJ5/llkRLf0VXeHwX8GidF+TxI97mYXFOGe79/CRJRHZ4nim72kUrJSETjGcv7
wPP86xoajk7cf8wIoN8PaKCe51+XyTpvx2IGVyVMQSkVLNvD979eh3mzJiCbLqEEhiIBawRnB0rMAwkMwFwFYFDoNJQByJRChhq4
rmdbIP2ZFm7zlYibOu56cvMg6V9Y7lsk94/RNt9cqm8o8KtiG30cD2UJA//v2xehPGHCsr1Sdf5KY4woqbKO411x7pqfdTc2Hp24
/5gSQOAHbCXnrvlZtyv8NULITk2jpJgpSCmB50skojru/cGlmDdrPGzLHRYJEAKsOnMMLlxcAc9TpS7bEdtT3m8AiiENQAqFLONY
YHfgK6ntwSpvFUj/8riB5k37se4P22FENYjchJ+SgB+V/oNTfWsuqEZVcnjgF0KiLGbgnh9cijNmjUc6W/y7GlYFCl1nJGN7N55z
1b0bj2bcf0wJoN8POJ8vv+Let9O2u9rQNcookarEQFHL9pGMGfjpdy/GmPIobLt4KiVPAjv6sO7FdqRtgQtOL8fKJZVwfTVCyobJ
EasB8gZgZXRIAzDotSbQpMQtXZugSQkJEs5ToOhI2bjtlxv7pX/e6JOjq7xL+bEEsC2JhTMTuGx5FUyN4NmN3Xh2Y2nwkzBt6zk+
/vl/XYTFc2vQ02uXBL9S8CrKozydcdeec+U9v9i48ava0Yz7jzkBBH7Aer+5uYGfu/qeF/oy9tfiMZOTIqvGc+nBrOWiqiKKO753
MZIxA47jF5VWORLYujuDx1ra0BkWC115/lgYnML11LH3BUhpiAUtwD6mTziyAUiVQpbq+IfUe1hkdyDNwk4/pRAxOP7l0Y3Ys7cb
usYgRalyXzW61COXr5cKrqdw0eKKfJHPb1/twotvdUPjpOiRBLG9gmN5+P6NK3De4lPQ2WOVdPylVH5FWUTr6sk8dPaVdzc2Nzfw
xYsf8I6Z2jmWh75ixVpfqXq2fPU996f6rPsryiIcqrgpyBhFJuti4ezxuPcHlyIR1eG6JUhAApEIxf4OB4+tb8P+TgcLpsdxxXlj
UZngxz5DoI7gCeYNQBokiQcZgFSpAdL/2lD687z01/HUhg/w/IZdMGJaQcGP6jf9UJDzx8k92ZdSwPMVOCW4ZFkl6haUw3Il/mtD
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
""")


# ---- Dashboard-server --------------------------------------------------------

ICON_CACHE = LRU(400, 8 * 1024 * 1024)
SPLASH_CACHE = LRU(40, 40 * 1024 * 1024)
ASSET_CACHE = LRU(300, 20 * 1024 * 1024)
CDRAGON = "https://raw.communitydragon.org/latest/plugins/rcp-be-lol-game-data/global/default/"
LCU_ASSETS = "/lol-game-data/assets/"


ASSET_DIR = SYS_DIR / "cache"
_asset_version = None
_asset_lock = threading.Lock()
CHAMP_DATA_CACHE = LRU(50)
_cdragon_down_until = 0.0
_asset_retry = 0.0
_prune_last = 0.0
VIDEO_MAX_BYTES = 80 * 1024 * 1024        # grotere bestanden weigeren we (beschermt schijf en geheugen)


def cdragon_get(path, timeout=6):
    """Haalt iets op bij CommunityDragon. Na een netwerkfout 5 minuten overslaan (niet steeds wachten)."""
    global _cdragon_down_until
    if time.time() < _cdragon_down_until:
        return None
    try:
        with urllib.request.urlopen(CDRAGON + path, timeout=timeout) as r:
            return r.read()
    except urllib.error.HTTPError:
        return None                               # bestaat niet: geen netwerkprobleem
    except Exception:
        _cdragon_down_until = time.time() + 300
        return None


def asset_version():
    """Patch van CommunityDragon (bijv. 16.23). Nieuwe patch = nieuwe cachemap = nieuwste art."""
    global _asset_version, _asset_retry
    with _asset_lock:
        if _asset_version is None or (_asset_version == "" and time.time() > _asset_retry):
            try:
                with urllib.request.urlopen(CDRAGON.split("/plugins/")[0] + "/content-metadata.json",
                                            timeout=5) as r:
                    full = json.loads(r.read()).get("version") or ""
                _asset_version = ".".join(full.split(".")[:2]) or "onbekend"
            except Exception:
                _asset_version = ""           # offline: tijdelijk de map 'offline', over 5 min opnieuw
                _asset_retry = time.time() + 300
            if _asset_version:
                try:                          # oude patches opruimen (alleen onze eigen cachemap)
                    for d in ASSET_DIR.glob("*"):
                        if d.is_dir() and d.name != _asset_version:
                            shutil.rmtree(d, ignore_errors=True)
                except OSError:
                    pass
        return _asset_version


def _disk_path(key, ext):
    ver = asset_version() or "offline"
    return ASSET_DIR / ver / (hashlib.sha1(key.encode()).hexdigest()[:24] + ext)


def _touch(path):
    """Markeert een cachebestand als 'net gebruikt' (zodat het niet als eerste wordt opgeruimd)."""
    try:
        if time.time() - path.stat().st_mtime > 3600:
            os.utime(path, None)
    except OSError:
        pass


def prune_cache(force=False):
    """Houdt fritz_cache onder CACHE_MAX_MB: de langst niet gebruikte bestanden gaan eruit."""
    global _prune_last
    if not force and time.time() - _prune_last < 30:
        return
    _prune_last = time.time()
    try:
        files, now = [], time.time()
        for f in ASSET_DIR.rglob("*"):
            if not f.is_file():
                continue
            st = f.stat()
            if f.suffix == ".part" and now - st.st_mtime > 3600:   # afgebroken download
                try:
                    f.unlink()
                except OSError:
                    pass
                continue
            files.append((st.st_mtime, st.st_size, f))
        total, limit = sum(x[1] for x in files), CACHE_MAX_MB * 1024 * 1024
        if total <= limit:
            return
        for _, size, f in sorted(files, key=lambda x: x[0]):
            if total <= limit * 0.85:
                break
            if f.name.startswith("showcase"):
                continue
            try:
                f.unlink()
                total -= size
            except OSError:
                pass                            # in gebruik: volgende keer
    except OSError:
        pass


def prune_cache_soon():
    if time.time() - _prune_last >= 30:
        threading.Thread(target=prune_cache, daemon=True).start()


def cdragon_download(path, dest, timeout=60, max_bytes=VIDEO_MAX_BYTES):
    """Downloadt rechtstreeks naar een bestand (niet eerst alles in het geheugen)."""
    global _cdragon_down_until
    if time.time() < _cdragon_down_until:
        return False
    tmp = dest.with_name(dest.name + ".part")
    try:
        dest.parent.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(CDRAGON + path, timeout=timeout) as r, open(tmp, "wb") as f:
            total = 0
            while True:
                chunk = r.read(256 * 1024)
                if not chunk:
                    break
                total += len(chunk)
                if total > max_bytes:
                    raise ValueError("bestand te groot")
                f.write(chunk)
        os.replace(tmp, dest)
        return True
    except (urllib.error.HTTPError, ValueError, OSError):
        return False
    except Exception:
        _cdragon_down_until = time.time() + 300
        return False
    finally:
        try:
            if tmp.exists():
                tmp.unlink()
        except OSError:
            pass


def fetch_asset(lcu_path):
    """Haalt een plaatje op: eerst de nieuwste versie van CommunityDragon, anders uit je client."""
    ext = os.path.splitext(lcu_path)[1].lower() or ".bin"
    disk = _disk_path(lcu_path, ext)
    if disk is not None and disk.exists():
        try:
            data = disk.read_bytes()
            _touch(disk)
            return data
        except OSError:
            pass
    data = None
    if lcu_path.startswith(LCU_ASSETS):
        data = cdragon_get(lcu_path[len(LCU_ASSETS):].lower())
    if not data and UI.creds:
        st, raw = lcu_raw(UI.creds, lcu_path)
        if st == 200 and raw:
            data = raw
    if data and disk is not None:
        try:
            disk.parent.mkdir(parents=True, exist_ok=True)
            disk.write_bytes(data)
            prune_cache_soon()
        except OSError:
            pass
    return data


def champion_data(cid):
    """Championgegevens (skins, splash-paden): eerst de nieuwste van CommunityDragon."""
    cached = CHAMP_DATA_CACHE.get(cid)
    if cached is not None:
        return cached
    data = {}
    raw = cdragon_get(f"v1/champions/{cid}.json")
    if raw:
        try:
            data = json.loads(raw)
        except ValueError:
            data = {}
    if not data and UI.creds:
        data = champ_info(UI.creds, cid)
    if data:
        CHAMP_DATA_CACHE[cid] = data
    return data


def splash_bytes(cid, skin_id=None, centered=False):
    """Splash-art van een champion; met skin_id die van de gekozen skin (chroma -> hoofdskin)."""
    skins = [sk for sk in champion_data(cid).get("skins") or [] if isinstance(sk, dict)]
    base = skins[0] if skins else {}
    if skin_id:
        for sk in skins:
            if sk.get("id") == skin_id or any(isinstance(c, dict) and c.get("id") == skin_id
                                               for c in sk.get("chromas") or []):
                base = sk
                break
    keys = ("splashPath", "uncenteredSplashPath") if centered else ("uncenteredSplashPath", "splashPath")
    for key in keys:
        path = base.get(key)
        if path:
            data = fetch_asset(path)
            if data:
                return data
    return None
# ---- Geanimeerde splash art (bewegende skin-artwork) ------------------------
# Sommige skins hebben een geanimeerde splash. De lijst komt van CommunityDragon
# (nieuwste patch) of anders uit je eigen League-client.
_video_guard = threading.Lock()
_video_locks, _video_fail = {}, {}
WEBM_MAGIC = b"\x1a\x45\xdf\xa3"
_showcase = {"list": None, "tried": 0.0, "wait": 0}


def showcase_list():
    """Alle skins met geanimeerde splash art: [{id, champ, name, video, still}]."""
    sc = _showcase
    if sc["list"] or not VIDEOS_ENABLED or time.time() - sc["tried"] < sc["wait"]:
        return sc["list"] or []
    with _video_guard:
        if sc["list"] or time.time() - sc["tried"] < sc["wait"]:
            return sc["list"] or []
        sc["tried"] = time.time()
        sc["wait"] = 60 if UI.creds else 5      # zonder client nog geen terugval: snel opnieuw proberen
        disk = _disk_path("showcase-v2", ".json")
        if disk is not None and disk.exists():
            try:
                sc["list"] = json.loads(disk.read_text(encoding="utf-8"))
                return sc["list"]
            except (OSError, ValueError):
                pass
        data = None
        raw = cdragon_get("v1/skins.json", timeout=30)
        if raw:
            try:
                data = json.loads(raw)
            except ValueError:
                data = None
        if not data and UI.creds:
            st, data = lcu_request(UI.creds, "GET", "/lol-game-data/assets/v1/skins.json")
            data = data if st == 200 else None
        skins = data.values() if isinstance(data, dict) else (data if isinstance(data, list) else [])
        out = []
        for sk in skins:
            if not isinstance(sk, dict) or not isinstance(sk.get("id"), int):
                continue
            # gecentreerde versie (champion in het midden) met de bijbehorende stilstaande splash
            if sk.get("splashVideoPath") and sk.get("splashPath"):
                video, still = sk["splashVideoPath"], sk["splashPath"]
            else:
                video, still = sk.get("collectionSplashVideoPath"), sk.get("uncenteredSplashPath")
            tile = sk.get("tilePath") or ""
            if video and still and str(video).startswith(LCU_ASSETS) and str(still).startswith(LCU_ASSETS):
                out.append({"id": sk["id"], "champ": sk["id"] // 1000, "name": sk.get("name") or "",
                            "video": "/video?p=" + quote(video), "still": "/asset?p=" + quote(still),
                            "tile": "/asset?p=" + quote(tile) if str(tile).startswith(LCU_ASSETS) else ""})
        if out:
            sc["list"] = out
            if disk is not None:
                try:
                    disk.parent.mkdir(parents=True, exist_ok=True)
                    disk.write_text(json.dumps(out), encoding="utf-8")
                except OSError:
                    pass
        return out


def champion_media(cid):
    """Skins van een champion met geanimeerde splash art (ook chroma-id's -> hoofdskin)."""
    out = {"skins": {}, "known": False}
    data = champion_data(cid) if VIDEOS_ENABLED else {}
    if not data:
        return out
    out["known"] = True
    for sk in data.get("skins") or []:
        if not isinstance(sk, dict):
            continue
        centered = sk.get("splashVideoPath") or sk.get("collectionSplashVideoPath")
        uncentered = sk.get("collectionSplashVideoPath") or sk.get("splashVideoPath")
        if not centered:
            continue
        entry = {"c": "/video?p=" + quote(centered), "u": "/video?p=" + quote(uncentered)}
        for i in [sk.get("id")] + [c.get("id") for c in sk.get("chromas") or [] if isinstance(c, dict)]:
            if i:
                out["skins"][str(i)] = entry
    return out


# ---- Eigen achtergronden: jouw video's/afbeeldingen in de map 'eigen_art' -----------
OWN_MEDIA_DIR = APP_DIR / "eigen_art"
OWN_TYPES = {".webm": "video/webm", ".mp4": "video/mp4", ".jpg": "image/jpeg", ".jpeg": "image/jpeg",
             ".png": "image/png", ".webp": "image/webp", ".gif": "image/gif"}
OWN_VIDEO_MAX = 600 * 1024 * 1024
OWN_IMAGE_MAX = 40 * 1024 * 1024
OWN_README = """Eigen achtergronden voor Fritz Autopilot
=========================================

Zet hier video's (.webm, .mp4) of afbeeldingen (.jpg, .png, .webp, .gif) neer.
Fritz gebruikt ze in de banners (Overzicht en Statistieken).

- Begint de bestandsnaam met een championnaam, dan hoort het bij die champion:
    Sion.mp4, Sion 2.webm, Lee Sin fanart.jpg
  Fritz toont dan de championnaam. Is het officiele splash art, dan herkent Fritz meestal
  ook de skin en toont hij die naam (bijv. "Star Guardian Ahri").
- Of maak een map per champion:  eigen_art\\Ahri\\wat-je-maar-wilt.mp4
- Andere bestanden komen in de algemene wisseling op het Overzicht.

Fritz zet het gezicht zelf zo goed mogelijk in beeld.

Gebruik alleen dingen die je zelf hebt gemaakt of waarvoor de maker toestemming geeft.
"""
_own_cache = {"t": 0.0, "list": []}


def _norm_name(s):
    return re.sub(r"[^a-z]", "", str(s).lower())


def _clean_stem(stem):
    """'jinx 2' / 'Miss_Fortune-3' / 'ahri (1)' -> 'Jinx' / 'Miss Fortune' / 'Ahri' (als de championlijst er nog niet is)."""
    t = re.sub(r"[\s_-]*[\(\[]?\d+[\)\]]?$", "", str(stem)).replace("_", " ").replace("-", " ").strip() or str(stem)
    return " ".join(w[:1].upper() + w[1:] for w in t.split())


def own_media():
    """[{id, champ, name, video, still, own}] uit de map eigen_art (5 s bewaard)."""
    if time.time() - _own_cache["t"] < 5:
        return _own_cache["list"]
    out = []
    try:
        OWN_MEDIA_DIR.mkdir(exist_ok=True)
        readme = OWN_MEDIA_DIR / "LEESMIJ.txt"
        if not readme.exists() or readme.read_text(encoding="utf-8", errors="replace") != OWN_README:
            readme.write_text(OWN_README, encoding="utf-8")
        names = []
        for cid, v in CHAMP_SUMMARY.items():
            for n in {v.get("name"), v.get("alias")}:
                if n and _norm_name(n):
                    names.append((_norm_name(n), cid))
        names.sort(key=lambda x: -len(x[0]))
        for f in sorted(OWN_MEDIA_DIR.rglob("*")):
            ext = f.suffix.lower()
            if ext not in OWN_TYPES or not f.is_file():
                continue
            rel = f.relative_to(OWN_MEDIA_DIR)
            if len(rel.parts) > 2:
                continue
            video = OWN_TYPES[ext].startswith("video")
            if f.stat().st_size > (OWN_VIDEO_MAX if video else OWN_IMAGE_MAX):
                continue
            key = _norm_name(rel.parts[0] if len(rel.parts) == 2 else f.stem)
            champ = next((cid for n, cid in names if key.startswith(n)), None)
            url = "/own?f=" + quote(rel.as_posix())
            # naam: de herkende skin (zie /api/own-name), anders gewoon de championnaam (geen "ahri 2")
            st = f.stat()
            sig = f"{st.st_size}-{int(st.st_mtime)}"
            known = (SETTINGS.get("own_names") or {}).get(rel.as_posix())
            known = known if isinstance(known, dict) and known.get("sig") == sig else None
            name = (known or {}).get("name") or (champ_name(champ) if champ else _clean_stem(rel.parts[0] if len(rel.parts) == 2 else f.stem))
            out.append({"id": "own:" + rel.as_posix(), "champ": champ, "name": name, "own": True, "sig": sig,
                        "need_id": bool(champ) and known is None,
                        "video": url if video else "", "still": "" if video else url, "tile": ""})
            if len(out) >= 300:
                break
    except OSError:
        pass
    # zonder championlijst (net opgestart) nog niet bewaren: dan klopt de koppeling aan champions nog niet
    _own_cache.update(t=time.time() if CHAMP_SUMMARY else 0.0, list=out)
    return out


FOCUS_VERSION = 2       # v1 legde het gezicht te laag (midden van de tegel): die metingen worden opnieuw gedaan
                        # (vroeger met de hand bijgestelde plekken tellen niet meer mee: alles gaat automatisch)


def with_focus(entries):
    focus = SETTINGS.get("focus", {})
    out = []
    for e in entries:
        e = dict(e)
        f = focus.get(str(e["id"]))
        fv = focus.get(f"{e['id']}v")
        if fv and fv.get("v", 1) >= 3:                                      # gezicht in de video zelf (v3.41+)
            e["vfocus"] = {"x": fv["x"], "y": fv["y"]}
        if f and not f.get("manual") and f.get("v", 1) >= FOCUS_VERSION:   # alleen automatische metingen
            e["focus"] = {"x": f["x"], "y": f["y"]}
        out.append(e)
    return out


def champ_art(cid, everything=False):
    """Alle artwork van één champion: eigen bestanden + álle skins (geanimeerd waar dat kan).
    Staat 'alleen eigen artwork' aan en heb je iets van deze champion, dan alleen dat."""
    bad = [x.lower() for x in SHOWCASE_EXCLUDE]
    own = [e for e in own_media() if e["champ"] == cid]
    data = champion_data(cid) or {}
    skins, base = [], None
    for sk in data.get("skins") or []:
        if not isinstance(sk, dict) or any(b in str(sk.get("name") or "").lower() for b in bad):
            continue
        still = sk.get("splashPath") or ""
        if not str(still).startswith(LCU_ASSETS):
            continue
        video = sk.get("splashVideoPath") or ""
        if not video and sk.get("collectionSplashVideoPath") and str(sk.get("uncenteredSplashPath") or "").startswith(LCU_ASSETS):
            video, still = sk["collectionSplashVideoPath"], sk["uncenteredSplashPath"]
        tile = sk.get("tilePath") or ""
        e = {"id": sk.get("id") or cid * 1000, "champ": cid, "name": sk.get("name") or "",
             "chromas": [c.get("id") for c in sk.get("chromas") or [] if isinstance(c, dict) and c.get("id")],
             "video": "/video?p=" + quote(video) if VIDEOS_ENABLED and str(video).startswith(LCU_ASSETS) else "",
             "still": "/asset?p=" + quote(still),
             "tile": "/asset?p=" + quote(tile) if str(tile).startswith(LCU_ASSETS) else ""}
        skins.append(e)
        if sk.get("isBase") or base is None:
            base = dict(e, video="") if sk.get("isBase") or base is None else base
    lst = own if own and ART_SOURCE == "own" and not everything else own + skins
    return {"list": with_focus(lst), "base": with_focus([base])[0] if base else None}



def video_source(ref):
    """Zorgt dat een video in de cache op schijf staat en geeft het pad terug (of None)."""
    disk = _disk_path("video:" + ref, ".webm")
    if disk.exists():
        _touch(disk)
        return disk
    if time.time() < _video_fail.get(ref, 0):
        return None
    with _video_guard:
        lock = _video_locks.setdefault(ref, threading.Lock())
    with lock:                                   # tegelijke verzoeken: maar één keer downloaden
        if disk.exists():
            return disk
        ok = cdragon_download(ref[len(LCU_ASSETS):].lower(), disk)
        if not ok and UI.creds:
            st, raw = lcu_raw(UI.creds, ref)
            if st == 200 and raw and len(raw) <= VIDEO_MAX_BYTES and raw[:4] == WEBM_MAGIC:
                try:
                    disk.parent.mkdir(parents=True, exist_ok=True)
                    disk.write_bytes(raw)
                    ok = True
                except OSError:
                    return raw                    # schijf lukt niet: deze ene keer uit het geheugen
        if ok:
            try:
                with open(disk, "rb") as f:
                    ok = f.read(4) == WEBM_MAGIC   # geen echte webm (bijv. foutpagina)? weg ermee
            except OSError:
                ok = False
            if not ok:
                try:
                    disk.unlink()
                except OSError:
                    pass
        if not ok:
            _video_fail[ref] = time.time() + 600
            return None
        prune_cache_soon()
        return disk


# ---- Queue starten vanaf het overzicht (via dezelfde client-knoppen als in League zelf) ----
QUEUE_ROLES = ("TOP", "JUNGLE", "MIDDLE", "BOTTOM", "UTILITY", "FILL")
QUEUE_NAMES = {420: "Ranked Solo/Duo", 440: "Ranked Flex", 400: "Normal Draft", 430: "Normal Blind", 490: "Quickplay", 450: "ARAM"}


def lobby_view(lob):
    """Wat het overzicht van je lobby moet weten: queue, je rollen, mag jij starten, hoeveel spelers."""
    cfg = lob.get("gameConfig") or {}
    me = lob.get("localMember") or {}
    q = cfg.get("queueId")
    return {"queue": q, "queue_name": QUEUE_NAMES.get(q) or (tr("Queue {p0}", p0=q) if q else ""),
            "pos1": me.get("firstPositionPreference") or "", "pos2": me.get("secondPositionPreference") or "",
            "roles": bool(cfg.get("showPositionSelector")), "leader": bool(me.get("isLeader")),
            "can_start": bool(lob.get("canStartActivity")), "members": len(lob.get("members") or []) or 1}


def queue_roles():
    r = SETTINGS.get("queue_roles") if isinstance(SETTINGS.get("queue_roles"), list) else []
    r = [x for x in r if x in QUEUE_ROLES][:2]
    return r if len(r) == 2 else ["MIDDLE", "TOP"]


def queue_action(action, roles=None):
    """start: (zo nodig) Ranked Solo/Duo-lobby maken, je rollen zetten en zoeken. stop: zoeken stoppen.
    accept/decline: de match-popup. Geeft (gelukt, melding) terug."""
    creds = UI.creds
    if action == "roles" and (not creds or not UI.s.get("connected")):
        if roles and len(roles) == 2 and all(r in QUEUE_ROLES for r in roles):
            SETTINGS["queue_roles"] = list(roles)
            save_settings()
        return True, ""
    if not creds or not UI.s.get("connected"):
        return False, tr("Niet verbonden met League.")
    phase = UI.s.get("phase")
    try:
        if action == "stop":
            st, _ = lcu_request(creds, "DELETE", "/lol-lobby/v2/lobby/matchmaking/search")
            return st in (200, 204), ""
        if action in ("accept", "decline"):
            st, _ = lcu_request(creds, "POST", f"/lol-matchmaking/v1/ready-check/{action}")
            return st in (200, 204), ""
        if action not in ("start", "roles"):
            return False, ""
        if roles and len(roles) == 2 and all(r in QUEUE_ROLES for r in roles):
            if roles[0] == roles[1] and roles[0] != "FILL":
                roles = [roles[0], "FILL"]
            SETTINGS["queue_roles"] = list(roles)
            save_settings()
        r1, r2 = queue_roles()
        if action == "roles":            # alleen je rollen aanpassen (en meteen in je lobby als je daar zit)
            if phase == "Lobby":
                lcu_request(creds, "PUT", "/lol-lobby/v2/lobby/members/localMember/position-preferences",
                            {"firstPreference": r1, "secondPreference": r2})
            return True, ""
        if phase not in ("None", "Lobby", None):
            return False, tr("Dat kan nu niet ({p0}).", p0=phase)
        st, lob = lcu_request(creds, "GET", "/lol-lobby/v2/lobby")
        lob = lob if st == 200 and isinstance(lob, dict) else None
        if not lob or (lob.get("gameConfig") or {}).get("queueId") != 420:
            if lob and len(lob.get("members") or []) > 1:
                return False, tr("Je zit in een lobby met anderen: kies de queue zelf in de client.")
            st, _ = lcu_request(creds, "POST", "/lol-lobby/v2/lobby", {"queueId": 420})
            if st not in (200, 201, 204):
                return False, tr("Lobby maken lukte niet (status {p0}).", p0=st)
            time.sleep(0.6)
        lcu_request(creds, "PUT", "/lol-lobby/v2/lobby/members/localMember/position-preferences",
                    {"firstPreference": r1, "secondPreference": r2})
        time.sleep(0.3)
        st, lob = lcu_request(creds, "GET", "/lol-lobby/v2/lobby")
        if st == 200 and isinstance(lob, dict) and not lob.get("canStartActivity"):
            return False, tr("De client laat je nog niet zoeken (ben jij de leider en heeft iedereen een rol?).")
        st, _ = lcu_request(creds, "POST", "/lol-lobby/v2/lobby/matchmaking/search")
        if st not in (200, 204):
            return False, tr("Zoeken starten lukte niet (status {p0}).", p0=st)
        log(tr("Queue gestart vanuit Fritz: Ranked Solo/Duo als {p0} / {p1}.", p0=ROLE_NL.get(r1, r1), p1=ROLE_NL.get(r2, r2)), cat="accept")
        return True, ""
    except ConnectionError:
        return False, tr("Geen verbinding met de client.")
    except Exception as e:
        return False, tr("Dat lukte niet ({p0}).", p0=type(e).__name__)


FEATURE_FLAGS = {"accept": ("AUTO_ACCEPT_ENABLED", "Auto-accept"),
                 "ban": ("AUTO_BAN_ENABLED", "Auto-ban"),
                 "pick": ("AUTO_PICK_ENABLED", "Auto-pick"),
                 "runes": ("AUTO_RUNES_ENABLED", "Auto-runes")}
UI_TOKEN = secrets.token_hex(16)


# =============================================================================
#  Instellingen, champion-profielen, builds (item sets), sessie en rune-leren
# =============================================================================
ITEM_SETS_ENABLED = True          # build van OP.GG als item set in de winkel
LEARN_MODE = "suggest"            # leren van je eigen games: "off", "suggest" (tips) of "auto" (gebruiken)
ACCENT_ENABLED = True             # dashboard kleurt mee met de splash art van je gekozen champion
ART_SOURCE = "all"                # "all" = officiele splash art + eigen_art, "own" = alleen de map eigen_art
LEARN_MIN_GAMES = 4               # zoveel games met een pagina voordat Fritz er iets over zegt
GAMES_FILE = DATA_DIR / "fritz_games.json"   # jouw games: runes + uitslag (max 1000)
TANK_KEYSTONES = {8437, 8439, 8465}                          # Grasp, Aftershock, Guardian
OPGG_POS = {"TOP": "top", "JUNGLE": "jungle", "MIDDLE": "mid", "BOTTOM": "adc", "UTILITY": "support"}
BUILD_CACHE = LRU(40)
_build_locks = {}
_build_guard = threading.Lock()

# Standaardprofielen = het gedrag van Fritz tot nu toe (Sion en Udyr: eigen pagina's, Sion mid: TP)
DEFAULT_CHAMP_PROFILES = [
    {"champ": 14, "role": "ALL", "runes": "fritz", "keystone": 0, "style": "auto", "spell": 0, "items": True},
    {"champ": 14, "role": "MIDDLE", "runes": "fritz", "keystone": 0, "style": "auto", "spell": 12, "items": True},
    {"champ": 77, "role": "ALL", "runes": "fritz", "keystone": 0, "style": "auto", "spell": 0, "items": True},
]
CHAMP_PROFILES = [dict(p) for p in DEFAULT_CHAMP_PROFILES]
PROFILE_FALLBACK = {"champ": 0, "role": "ALL", "runes": "auto", "keystone": 0, "style": "auto", "spell": 0, "items": True}


def champ_name(cid, fallback=None):
    n = (CHAMP_SUMMARY.get(cid) or {}).get("name")
    if n:
        return n
    for lst in list(PICK_PRIORITY.values()) + list(BAN_PRIORITY.values()):
        for c, name in lst:
            if c == cid:
                return name
    return fallback or f"champion {cid}"


def profile_for(champ, role):
    """Profiel voor champion + rol: exacte rol gaat voor 'alle rollen'."""
    exact = next((p for p in CHAMP_PROFILES if p["champ"] == champ and p["role"] == role), None)
    if exact:
        return exact
    return next((p for p in CHAMP_PROFILES if p["champ"] == champ and p["role"] == "ALL"), PROFILE_FALLBACK)


# ---- Instellingen opslaan / toepassen -------------------------------------------
_DEFAULT_CONFIG = None


def default_config():
    return {"pick": {r: [{"id": c, "name": n} for c, n in PICK_DEFAULTS[r]] for r in ROLES},
            "ban": {r: [{"id": c, "name": n} for c, n in BAN_DEFAULTS[r]] for r in ROLES},
            "spells": dict(SPELL_DEFAULTS), "spells_d": dict(SPELL_D_DEFAULTS),
            "profiles": [dict(p) for p in DEFAULT_CHAMP_PROFILES],
            "items": True, "learn": "suggest", "pages": {}, "styles": {}, "accent": True, "art": "all", "ban_source": "list", "ch_removed": [],
            "pick_mode": {r: "smart" for r in ROLES},
            "swaps": {"po": {r: [1, 2, 3, 4, 5] for r in ROLES}, "po_else": "ignore",
                      "role": {r: ([] if r == "MIDDLE" else ["MIDDLE"]) for r in ROLES}, "role_else": "decline"}}


def _clean_config(raw):
    """Controleert alles wat uit het dashboard komt; onbekende/foute waarden vallen terug op standaard."""
    base = default_config()
    if not isinstance(raw, dict):
        return base

    def champ_list(v):
        out, seen = [], set()
        for c in (v if isinstance(v, list) else [])[:12]:
            try:
                cid = int(c.get("id") if isinstance(c, dict) else c)
            except (TypeError, ValueError):
                continue
            if 0 < cid < 10000 and cid not in seen:
                seen.add(cid)
                name = str(c.get("name") if isinstance(c, dict) else "")[:40] or champ_name(cid)
                out.append({"id": cid, "name": name})
        return out

    for key in ("pick", "ban"):
        if isinstance(raw.get(key), dict):
            for r in ROLES:
                if r in raw[key]:
                    base[key][r] = champ_list(raw[key][r])
    if isinstance(raw.get("spells"), dict):
        for r in ROLES:
            try:
                sp = int(raw["spells"].get(r, base["spells"][r]))
            except (TypeError, ValueError):
                continue
            if sp in SPELL_NAMES:
                base["spells"][r] = sp
    if isinstance(raw.get("spells_d"), dict):
        for r in ROLES:
            try:
                sp = int(raw["spells_d"].get(r, FLASH))
            except (TypeError, ValueError):
                continue
            if sp in SPELL_NAMES:
                base["spells_d"][r] = sp
    if isinstance(raw.get("profiles"), list):
        profs, seen = [], set()
        for p in raw["profiles"][:150]:
            if not isinstance(p, dict):
                continue
            try:
                cid = int(p.get("champ"))
                ks = int(p.get("keystone") or 0)
                sp = int(p.get("spell") or 0)
                spd = int(p.get("spell_d") or 0)
            except (TypeError, ValueError):
                continue
            role = p.get("role") if p.get("role") in ROLES else "ALL"
            if not (0 < cid < 10000) or (cid, role) in seen:
                continue
            seen.add((cid, role))
            profs.append({"champ": cid, "role": role,
                          "runes": p.get("runes") if p.get("runes") in ("auto", "smart", "fixed", "online", "fritz", "off") else "auto",
                          "fixed": str(p.get("fixed") or "")[:24] if re.fullmatch(r"[a-z0-9_]{0,24}", str(p.get("fixed") or "")) else "",
                          "keystone": ks if 8000 <= ks < 10000 else 0,
                          "style": p.get("style") if p.get("style") in ("auto", "tank", "damage") else "auto",
                          "spell": sp if sp in SPELL_NAMES else 0,
                          "spell_d": spd if spd in SPELL_NAMES else 0,
                          "items": bool(p.get("items", True))})
        base["profiles"] = profs
    if isinstance(raw.get("pages"), dict):
        pages = {}
        for key, types in list(raw["pages"].items())[:200]:
            if not re.fullmatch(r"\d{1,4}\|(TOP|JUNGLE|MIDDLE|BOTTOM|UTILITY)\|[a-z0-9_]{0,24}", str(key)) \
                    or not isinstance(types, dict):
                continue
            clean = {t: pg for t, pg in ((t, _clean_page(v)) for t, v in types.items() if t in RUNE_TYPE_KEYS) if pg}
            if clean:
                pages[key] = clean
        base["pages"] = pages
    if isinstance(raw.get("styles"), dict):
        styles = {}
        for key, lst in list(raw["styles"].items())[:200]:
            if not re.fullmatch(r"\d{1,4}\|(TOP|JUNGLE|MIDDLE|BOTTOM|UTILITY)", str(key)) or not isinstance(lst, list):
                continue
            clean, seen = [], set()
            for m in lst[:12]:
                sid = str(m.get("id", "")) if isinstance(m, dict) else ""
                if not isinstance(m, dict) or sid in seen or not re.fullmatch(r"[a-z0-9_]{0,24}", sid):
                    continue
                seen.add(sid)
                clean.append({"id": sid, "name": str(m.get("name") or "")[:30],
                              "kind": m.get("kind") if m.get("kind") in STYLE_KINDS else "tank",
                              "hidden": bool(m.get("hidden"))})
            styles[key] = clean
        base["styles"] = styles
    if "items" in raw:
        base["items"] = bool(raw["items"])
    if raw.get("learn") in ("off", "suggest", "auto"):
        base["learn"] = raw["learn"]
    if "accent" in raw:
        base["accent"] = bool(raw["accent"])
    if raw.get("art") in ("all", "own"):
        base["art"] = raw["art"]
    if raw.get("ban_source") in ("list", "personal"):
        base["ban_source"] = raw["ban_source"]
    if isinstance(raw.get("ch_removed"), list):
        base["ch_removed"] = sorted({int(x) for x in raw["ch_removed"][:200] if isinstance(x, int) and 0 < x < 10000})
    if isinstance(raw.get("pick_mode"), dict):
        for r in ROLES:
            if raw["pick_mode"].get(r) in ("smart", "order"):
                base["pick_mode"][r] = raw["pick_mode"][r]
    sw = raw.get("swaps")
    if isinstance(sw, dict):
        for r in ROLES:
            po = (sw.get("po") or {}).get(r) if isinstance(sw.get("po"), dict) else None
            if isinstance(po, list):
                base["swaps"]["po"][r] = sorted({x for x in po if isinstance(x, int) and 1 <= x <= 5})
            ro = (sw.get("role") or {}).get(r) if isinstance(sw.get("role"), dict) else None
            if isinstance(ro, list):
                base["swaps"]["role"][r] = [x for x in ROLES if x in ro and x != r]
        for k in ("po_else", "role_else"):
            if sw.get(k) in ("ignore", "decline"):
                base["swaps"][k] = sw[k]
    return base


def current_config():
    return _clean_config(SETTINGS.get("config")) if SETTINGS.get("config") else default_config()


def apply_config(cfg):
    """Zet de instellingen in de lijsten die de bot gebruikt (in-place, zodat alles meteen meedoet)."""
    global ITEM_SETS_ENABLED, LEARN_MODE, ACCENT_ENABLED, ART_SOURCE, BAN_SOURCE
    for key, target in (("pick", PICK_PRIORITY), ("ban", BAN_PRIORITY)):
        for r in ROLES:
            target[r] = [(c["id"], c["name"]) for c in cfg[key][r]]
    SECOND_SPELL_BY_ROLE.update(cfg["spells"])
    FIRST_SPELL_BY_ROLE.update(cfg.get("spells_d") or {})
    CHAMP_PROFILES[:] = [dict(p) for p in cfg["profiles"]]
    ITEM_SETS_ENABLED = cfg["items"]
    LEARN_MODE = cfg["learn"]
    ACCENT_ENABLED = cfg.get("accent", True)
    ART_SOURCE = cfg.get("art", "all")
    BAN_SOURCE = cfg.get("ban_source", "list")
    CH_REMOVED.clear()
    CH_REMOVED.update(cfg.get("ch_removed") or [])
    CUSTOM_PAGES.clear()
    CUSTOM_PAGES.update(cfg.get("pages") or {})
    STYLE_META.clear()
    STYLE_META.update(cfg.get("styles") or {})
    PICK_MODE.update(cfg.get("pick_mode") or {})
    sw = cfg.get("swaps") or {}
    SWAP_RULES["po"].update(sw.get("po") or {})
    SWAP_RULES["role"].update(sw.get("role") or {})
    SWAP_RULES["po_else"] = sw.get("po_else", "ignore")
    SWAP_RULES["role_else"] = sw.get("role_else", "decline")


# ---- Rune pages: ingebouwd (script) + jouw aanpassingen (Instellingen > Rune pages) ----
RUNE_TYPES = [("default", "Standaard"), ("poke_mage", "Poke-mage"), ("assassin", "Assassin"),
              ("melee_fighter", "Melee fighter"), ("ranged_ad", "Ranged AD"), ("tank", "Tank"),
              ("artillery", "Artillery-mage")]
RUNE_TYPE_KEYS = {k for k, _ in RUNE_TYPES}
CUSTOM_PAGES = {}       # "champion|ROL|variant" -> {type: pagina}


def _builtin_sets():
    out = {}
    for cid, roles in RUNE_PAGES.items():
        for role, pages in roles.items():
            if not (cid == 77 and role == "JUNGLE"):       # Udyr jungle: drie varianten hieronder
                out[f"{cid}|{role}|"] = pages
    for variant, pages in UDYR_STYLES.items():
        out[f"77|JUNGLE|{variant}"] = pages
    return out


BUILTIN_SETS = _builtin_sets()


# ---- Playstyles: meerdere rune-sets per champion + rol (bijv. Tank / AD / AP) ----
STYLE_KINDS = ("tank", "bruiser", "ad", "ap", "utility")
KIND_NL = {"tank": "Tank", "bruiser": "Bruiser", "ad": "AD damage", "ap": "AP damage", "utility": "Utility"}
_STYLE_LABEL_KIND = {"tank": "tank", "damage (AD)": "ad", "damage": "bruiser", "mage": "ap"}
STYLE_META = {}         # "champion|ROL" -> [{id, name, kind, hidden}] (volgorde = voorkeur, eerste = standaard)


def _builtin_style_meta():
    out = {}
    for key in BUILTIN_SETS:
        cid, role, variant = key.split("|")
        if int(cid) == 77 and role == "JUNGLE":
            name, kind = {"bruiser": ("Bruiser", "bruiser"), "ad": ("AD damage", "ad"), "ap": ("AP", "ap")}[variant]
        else:
            kind = _STYLE_LABEL_KIND.get(RUNE_STYLE.get((int(cid), role), "tank"), "tank")
            name = KIND_NL[kind]
        out.setdefault(f"{cid}|{role}", []).append({"id": variant, "name": name, "kind": kind, "builtin": True})
    return out


BUILTIN_STYLE_META = _builtin_style_meta()


def champ_styles(cid, role):
    """Playstyles voor champion + rol, in jouw volgorde (eerste = standaard). Verborgen stijlen niet."""
    key = f"{cid}|{role}"
    # verwijderd bij Instellingen > Champions: de ingebouwde playstyles tellen niet meer mee (eigen wel)
    builtin = {} if cid in CH_REMOVED else {m["id"]: dict(m) for m in BUILTIN_STYLE_META.get(key, [])}
    own_ids = [k.split("|")[2] for k in CUSTOM_PAGES if k.startswith(key + "|")]
    out, seen = [], set()
    for m in STYLE_META.get(key) or []:
        sid = m.get("id", "")
        if sid in seen or (sid not in builtin and sid not in own_ids):
            continue
        seen.add(sid)
        e = dict(builtin.get(sid) or {"id": sid, "builtin": False, "kind": "tank", "name": ""})
        e["name"] = m.get("name") or e["name"] or KIND_NL.get(m.get("kind"), "")
        e["kind"] = m.get("kind") if m.get("kind") in STYLE_KINDS else e["kind"]
        if not m.get("hidden"):
            out.append(e)
    for sid, e in builtin.items():
        if sid not in seen:
            out.append(e)
            seen.add(sid)
    for sid in own_ids:                                   # oude eigen sets zonder naam
        if sid not in seen:
            seen.add(sid)
            out.append({"id": sid, "name": KIND_NL.get(sid, sid.capitalize() or "Eigen"), "kind": sid if sid in STYLE_KINDS else "tank", "builtin": False})
    return out


def choose_style(creds, s, me, enemy_infos, opp_type, styles):
    """Kiest de playstyle die past bij beide teams en je lane-tegenstander. Geeft (stijl, reden)."""
    kinds = {}
    for st in styles:
        kinds.setdefault(st["kind"], st)
    phys = magic = 0.0
    ally_front = 0
    for p in s.get("myTeam") or []:
        if not isinstance(p, dict) or p.get("cellId") == me:
            continue
        cid = p.get("championId") or p.get("championPickIntent")
        if not cid:
            continue
        info = champ_info(creds, cid)
        dmg = (info.get("tacticalInfo") or {}).get("damageType", "")
        if dmg == "kPhysical":
            phys += 1
        elif dmg == "kMagic":
            magic += 1
        elif dmg == "kMixed":
            phys += 0.5
            magic += 0.5
        ally_front += effective_tag(info) in ("tank", "fighter")
    tags = [effective_tag(i) for i in enemy_infos.values()]
    tanks = tags.count("tank")
    frontline = sum(t in ("tank", "fighter") for t in tags)
    squishy = sum(t in ("mage", "marksman", "assassin") for t in tags)

    def pick(kind, reason):
        return (kinds[kind], reason) if kind in kinds else None

    rules = []
    if phys >= 3 and magic <= 1:
        rules.append(pick("ap", tr('je team heeft al {p0:g} AD-champions', p0=phys)))
    if tanks >= 2 and magic <= 1.5:
        rules.append(pick("ap", tr("de tegenstanders hebben {p0} tanks (AP met Liandry's werkt goed tegen veel HP)", p0=tanks)))
    if magic >= 3:
        if frontline >= 3:
            rules.append(pick("bruiser", tr('je team heeft al {p0:g} AP-champions en de tegenstanders veel frontline', p0=magic)))
        rules.append(pick("ad", tr('je team heeft al {p0:g} AP-champions', p0=magic)))
    if squishy >= 3:
        rules.append(pick("ad", tr('de tegenstanders hebben {p0} squishy champions', p0=squishy)))
    if frontline >= 3:
        rules.append(pick("bruiser", tr('de tegenstanders hebben {p0} frontline-champions', p0=frontline)))
    if "tank" in kinds and len(kinds) > 1:
        damage = next((st for st in styles if st["kind"] != "tank"), None)
        if ally_front <= 1:
            rules.append(pick("tank", tr("je team heeft bijna geen frontline ({p0})", p0=ally_front)))
        elif ally_front >= 3 and damage:
            rules.append((damage, tr("je team heeft al genoeg frontline ({p0})", p0=ally_front)))
        if opp_type == "assassin":
            rules.append(pick("tank", tr("je lane-tegenstander is een assassin: als tank overleef je beter")))
    # wat Fritz heeft bekeken (voor de uitleg in het logboek)
    facts = tr("jouw team: {p0:g} AD, {p1:g} AP, {p2} frontline · tegenstanders: {p3} tank, {p4} squishy, {p5} frontline",
               p0=phys, p1=magic, p2=ally_front, p3=tanks, p4=squishy, p5=frontline)
    if opp_type and opp_type != "default":
        facts += " · " + tr("lane-tegenstander: {p0}", p0=tr(PROFILE_NL.get(opp_type, opp_type)))
    for r in rules:
        if r:
            return r[0], r[1], facts
    return styles[0], tr("geen duidelijke reden in beide teams, dus je standaard-playstyle"), facts


def effective_pages(champ, role, variant=""):
    """Pagina's per type tegenstander: ingebouwd, met jouw aanpassingen eroverheen."""
    if champ == 77 and role == "JUNGLE" and not variant:
        variant = "bruiser"                  # Udyr jungle: bruiser tot Fritz bruiser/AD/AP heeft gekozen
    key = f"{champ}|{role}|{variant}"
    base, own = BUILTIN_SETS.get(key), CUSTOM_PAGES.get(key)
    if not base and not own:
        return None
    out = dict(base or {})
    if own and own.get("default"):
        # Je hebt de Standaard-pagina van deze playstyle zelf aangepast: dan is DIE je pagina, ook tegen
        # elk type tegenstander waarvoor je geen eigen variant hebt gemaakt (de ingebouwde varianten van
        # Fritz horen bij de ingebouwde Standaard, niet bij die van jou)
        for t in list(out):
            out[t] = own["default"]
    out.update(own or {})
    return out


def has_own_pages(champ, role):
    """Heb je voor deze champion + rol zelf pagina's gemaakt of aangepast?"""
    return any(k.startswith(f"{champ}|{role}|") for k in CUSTOM_PAGES)


def _clean_page(p):
    """Controleert een pagina uit het dashboard. Met bekende runebomen ook of alles echt past."""
    if not isinstance(p, dict):
        return None
    try:
        page = rune_page(int(p["primary"]), [int(x) for x in p["perks"]], int(p["secondary"]),
                         [int(x) for x in p["sub"]], ["adaptive", "adaptive", "health_scaling"])
        page["shard_ids"] = [int(x) for x in (p.get("shard_ids") or p.get("shards") or [])]
    except (KeyError, TypeError, ValueError):
        return None
    if len(page["perks"]) != 4 or len(page["sub"]) != 2 or len(page["shard_ids"]) != 3 \
            or page["primary"] == page["secondary"]:
        return None
    styles = (globals().get("_RUNE_META") or {}).get("styles")     # bij het opstarten nog niet geladen
    if styles and build_perk_ids(page, styles)[1]:
        return None
    return page


PICK_DEFAULTS = {r: list(pick_list(r)) for r in ROLES}
BAN_DEFAULTS = {r: list(ban_list(r)) for r in ROLES}
SPELL_DEFAULTS = dict(SECOND_SPELL_BY_ROLE)
SPELL_D_DEFAULTS = dict(FIRST_SPELL_BY_ROLE)
apply_config(current_config())


# ---- Runebomen en namen (client, anders CommunityDragon) ------------------------
_RUNE_META = {"styles": None, "names": {}, "perks": {}}


def _keep_perk_meta(perks):
    for p in perks or []:
        if isinstance(p, dict) and p.get("id"):
            desc = re.sub(r"<[^>]+>", "", str(p.get("shortDesc") or p.get("tooltip") or ""))
            _RUNE_META["perks"][p["id"]] = {"name": p.get("name") or str(p["id"]), "icon": p.get("iconPath") or "",
                                             "desc": re.sub(r"\s+", " ", desc).strip()[:220]}


def rune_styles(creds=None):
    """Runebomen als lijst [{id, name, slots:[{type, perks:[id]}]}] + namen van alle runes."""
    meta = _RUNE_META
    creds = creds or UI.creds
    if meta["styles"] is None and creds:
        try:
            st, styles = lcu_request(creds, "GET", "/lol-perks/v1/styles")
            st2, perks = lcu_request(creds, "GET", "/lol-perks/v1/perks")
            if st == 200 and isinstance(styles, list) and styles:
                meta["styles"] = styles
                if st2 == 200 and isinstance(perks, list):
                    meta["names"].update({p.get("id"): p.get("name") for p in perks if isinstance(p, dict)})
                    _keep_perk_meta(perks)
                meta["names"].update({s.get("id"): s.get("name") for s in styles if isinstance(s, dict)})
        except ConnectionError:
            pass
    if meta["styles"] is None:
        try:
            raw = cdragon_get("v1/perkstyles.json", timeout=10)
            data = json.loads(raw) if raw else None
            styles = data.get("styles") if isinstance(data, dict) else None
            if styles:
                meta["styles"] = styles
                meta["names"].update({s.get("id"): s.get("name") for s in styles if isinstance(s, dict)})
                raw = cdragon_get("v1/perks.json", timeout=10)
                perks = json.loads(raw) if raw else []
                meta["names"].update({p.get("id"): p.get("name") for p in perks if isinstance(p, dict)})
                _keep_perk_meta(perks)
        except ValueError:
            pass
    return meta["styles"] or []


def _slot_perks(slot):
    return [x if isinstance(x, int) else (x or {}).get("id") for x in (slot or {}).get("perks") or []]


def keystone_list(creds=None):
    out = []
    for st in rune_styles(creds):
        if not isinstance(st, dict):
            continue
        slots = [sl for sl in st.get("slots") or [] if "statmod" not in str(sl.get("type", "")).lower()]
        for k in _slot_perks(slots[0]) if slots else []:
            out.append({"id": k, "name": _RUNE_META["names"].get(k) or str(k),
                        "style": st.get("id"), "style_name": st.get("name") or ""})
    return out


STYLE_NAMES = {8000: "Precision", 8100: "Domination", 8200: "Sorcery", 8300: "Inspiration", 8400: "Resolve"}


def perk_name(pid):
    return _RUNE_META["names"].get(pid) or STYLE_NAMES.get(pid) or str(pid)


# ---- Zelf een pagina samenstellen rond een keystone ----------------------------
TANK_PREF = [8446, 8444, 8473, 8429, 8451, 8242, 8453, 8401, 8463, 8304, 8345, 8347, 8313, 8210, 8275,
             9111, 9105, 8299]
DAMAGE_PREF = [9111, 9104, 8014, 8299, 8017, 8009, 8143, 8139, 8135, 8105, 8106, 8126, 8226, 8210, 8233,
               8237, 8236, 8304, 8345, 8347, 8444, 8473, 8451]
SECONDARY_FOR = {"tank": {8400: 8300, 8000: 8400, 8100: 8400, 8200: 8400, 8300: 8400},
                 "damage": {8000: 8400, 8100: 8000, 8200: 8300, 8300: 8200, 8400: 8000}}


def damage_keystone(tags):
    tags = [str(t).lower() for t in tags or [] if str(t).lower() != "tank"]   # tank als damage: kijk naar het 2e type
    first = tags[0] if tags else "fighter"
    return {"marksman": 8005, "mage": 8229, "assassin": 8112, "support": 8214}.get(first, 8010)


def template_page(keystone, style, styles, tags=None):
    """Een redelijke pagina rond een keystone, opgebouwd uit de runebomen van de client."""
    by_style = {}
    for st in styles or []:
        if isinstance(st, dict):
            rows = [_slot_perks(sl) for sl in st.get("slots") or [] if "statmod" not in str(sl.get("type", "")).lower()]
            by_style[st.get("id")] = rows
    prim = next((sid for sid, rows in by_style.items() if rows and keystone in rows[0]), None)
    if prim is None:
        return None
    style = style if style in ("tank", "damage") else ("tank" if keystone in TANK_KEYSTONES else "damage")
    pref = TANK_PREF if style == "tank" else DAMAGE_PREF

    def best(row):
        return next((p for p in pref if p in row), row[0] if row else None)

    rows = by_style[prim]
    perks = [keystone] + [best(rows[i]) for i in (1, 2, 3) if i < len(rows)]
    sec = SECONDARY_FOR[style].get(prim)
    if sec not in by_style or sec == prim:
        sec = next((sid for sid in by_style if sid != prim), None)
    srows = by_style.get(sec) or []
    ranked = sorted(((pref.index(p) if p in pref else 99, i, p) for i in (1, 2, 3) if i < len(srows)
                     for p in srows[i]))
    sub, used_rows = [], set()
    for _, i, p in ranked:
        if i not in used_rows:
            sub.append(p)
            used_rows.add(i)
        if len(sub) == 2:
            break
    if len(perks) != 4 or None in perks or len(sub) != 2:
        return None
    marksman = (str((tags or [""])[0]).lower() == "marksman")
    shards = (["ability_haste", "health_scaling", "health"] if style == "tank" else
              ["attack_speed", "adaptive", "health_scaling"] if marksman else ["adaptive", "adaptive", "health_scaling"])
    return rune_page(prim, perks, sec, sub, shards)


def page_matches(page, prof):
    if not page or not page.get("perks"):
        return False
    ks = prof.get("keystone") or 0
    if ks and page["perks"][0] != ks:
        return False
    tank = page["perks"][0] in TANK_KEYSTONES
    if prof.get("style") == "tank" and not tank:
        return False
    if prof.get("style") == "damage" and tank:
        return False
    return True


def enforce_profile(page, prof, role_pages, opp_type, styles, tags):
    """Zorgt dat de pagina past bij je voorkeur (keystone / tank / damage). Geeft (pagina, uitleg)."""
    if page_matches(page, prof):
        return page, None
    for key in [opp_type, "default"] + list(role_pages or {}):
        alt = (role_pages or {}).get(key)
        if alt and page_matches(alt, prof):
            return alt, "ingebouwde pagina die bij je voorkeur past"
    ks = prof.get("keystone") or (8437 if prof.get("style") == "tank" else damage_keystone(tags))
    alt = template_page(ks, prof.get("style"), styles, tags)
    if alt and page_matches(alt, prof):
        return alt, tr("zelf samengesteld rond {p0}", p0=perk_name(ks))
    return page, "je voorkeur kon niet worden toegepast"


# ---- OP.GG: complete build (runes, items, skills) ------------------------------

def parse_opgg(body):
    """Leest een OP.GG-antwoord: JSON, of hun compacte notatie
        class Runes: id,primary_page_id,...   +   Runes(1,8400,...)"""
    text = body or ""
    dec = json.JSONDecoder()
    for m in re.finditer(r"\{", text):
        try:
            obj, _ = dec.raw_decode(text, m.start())
        except ValueError:
            continue
        if isinstance(obj, dict) and isinstance(obj.get("data"), (dict, list)):
            return obj
    classes = {cm.group(1): [f.strip() for f in cm.group(2).split(",") if f.strip()]
               for cm in re.finditer(r"^class (\w+):\s*(.*?)\s*$", text, re.M)}
    start = next((m.start() for m in re.finditer(r"^(\w+)\(", text, re.M) if m.group(1) in classes), None)
    if start is None:
        return None
    tok_re = re.compile(r'\s*(?:"((?:[^"\\]|\\.)*)"|(-?\d+(?:\.\d+)?(?:[eE][-+]?\d+)?)(?![\w])|([A-Za-z_]\w*)|(\S))', re.S)
    toks, pos = [], start
    while pos < len(text):
        m = tok_re.match(text, pos)
        if not m or m.end() == pos:
            break
        pos = m.end()
        if m.group(1) is not None:
            try:
                toks.append(("s", json.loads('"' + m.group(1) + '"')))
            except ValueError:
                toks.append(("s", m.group(1)))
        elif m.group(2) is not None:
            n = m.group(2)
            toks.append(("n", float(n) if any(c in n for c in ".eE") else int(n)))
        elif m.group(3) is not None:
            toks.append(("w", m.group(3)))
        else:
            toks.append(("p", m.group(4)))
    i = 0

    def value(depth=0):
        nonlocal i
        if i >= len(toks) or depth > 60:
            return None
        kind, v = toks[i]
        i += 1
        if kind in ("s", "n"):
            return v
        if kind == "w":
            if i < len(toks) and toks[i] == ("p", "("):
                i += 1
                args = seq(")", depth)
                return dict(zip(classes[v], args)) if v in classes else args
            return {"True": True, "true": True, "False": False, "false": False,
                    "None": None, "null": None}.get(v, v)
        if v == "[":
            return seq("]", depth)
        if v == "(":
            return seq(")", depth)
        return None

    def seq(close, depth):
        nonlocal i
        out = []
        while i < len(toks):
            if toks[i] == ("p", close):
                i += 1
                break
            if toks[i] == ("p", ","):
                i += 1
                continue
            out.append(value(depth + 1))
        return out

    try:
        return value()
    except (IndexError, RecursionError):
        return None


def _ids(v):
    out = []
    for x in v if isinstance(v, list) else []:
        try:
            out.append(int(x))
        except (TypeError, ValueError):
            pass
    return out


def _first(v):
    if isinstance(v, list):
        v = next((x for x in v if isinstance(x, dict)), None)
    return v if isinstance(v, dict) else {}


def build_from_opgg(data):
    """Haalt runes, items en skill-volgorde uit het 'data'-deel van OP.GG."""
    r = _first(data.get("runes"))
    page = None
    perks, sub, shards = _ids(r.get("primary_rune_ids"))[:4], _ids(r.get("secondary_rune_ids"))[:2], _ids(r.get("stat_mod_ids"))[:3]
    try:
        prim, sec = int(r.get("primary_page_id")), int(r.get("secondary_page_id"))
    except (TypeError, ValueError):
        prim = sec = None
    if prim and sec and len(perks) == 4 and len(sub) == 2:
        page = rune_page(prim, perks, sec, sub, ["adaptive", "adaptive", "health_scaling"])
        if len(shards) == 3:
            page["shard_ids"] = shards
    situational = []
    for key in ("fourth_items", "fifth_items", "sixth_items", "last_items"):
        for entry in (data.get(key) if isinstance(data.get(key), list) else [_first(data.get(key))])[:3]:
            for it in _ids((entry or {}).get("ids")):
                if it not in situational:
                    situational.append(it)

    def letters(v):
        out = []
        for x in v if isinstance(v, list) else []:
            s = str(x).strip().upper()
            s = {"1": "Q", "2": "W", "3": "E", "4": "R"}.get(s, s)
            if s in ("Q", "W", "E", "R"):
                out.append(s)
        return out

    return {"page": page,
            "starter": _ids(_first(data.get("starter_items")).get("ids")),
            "core": _ids(_first(data.get("core_items")).get("ids")),
            "boots": _ids(_first(data.get("boots")).get("ids"))[:1],
            "situational": situational[:8],
            "skills": letters(_first(data.get("skills")).get("order")),
            "max": letters(_first(data.get("skill_masteries")).get("ids")),
            "spells": _ids(_first(data.get("summoner_spells")).get("ids"))}


BUILD_FILE = SYS_DIR / "cache" / "builds.json"


def save_build_cache():
    try:
        with BUILD_CACHE.lock:
            items = list(BUILD_CACHE.d.items())
        data = {f"{c}|{r}": b for (c, r), b in items if isinstance(b, dict) and time.time() - b.get("t", 0) < 6 * 3600}
        write_safely(BUILD_FILE, json.dumps(data))
    except Exception:
        pass


def load_build_cache():
    data = read_json_safely(BUILD_FILE, dict)
    for k, b in data.items():
        try:
            c, r = k.split("|")
            if isinstance(b, dict) and time.time() - b.get("t", 0) < 6 * 3600:
                BUILD_CACHE[(int(c), r)] = b
        except ValueError:
            continue


def champion_build(info, cid, role):
    """Complete build van OP.GG voor champion + rol (6 uur bewaard). None als het niet lukt."""
    key = (cid, role)
    hit = BUILD_CACHE.get(key)
    if hit and time.time() - hit["t"] < 6 * 3600:
        return hit
    with _build_guard:
        lock = _build_locks.setdefault(key, threading.Lock())
    with lock:                                    # runes en item set vragen tegelijk: één verzoek
        hit = BUILD_CACHE.get(key)
        if hit and time.time() - hit["t"] < 6 * 3600:
            return hit
        return _fetch_build(info, cid, role, key)


def _fetch_build(info, cid, role, key):
    OPGG.ensure()
    tool = "lol_get_champion_analysis"
    if OPGG.tools is not None and tool not in OPGG.tools:
        return None
    fields = ["data.runes.{id,pick_rate,play,primary_page_id,primary_rune_ids[],secondary_page_id,"
              "secondary_rune_ids[],stat_mod_ids[],win}",
              "data.starter_items.{ids[],pick_rate,play,win}", "data.core_items.{ids[],pick_rate,play,win}",
              "data.boots.{ids[],pick_rate,play,win}", "data.fourth_items[].{ids[],pick_rate,play,win}",
              "data.fifth_items[].{ids[],pick_rate,play,win}", "data.sixth_items[].{ids[],pick_rate,play,win}",
              "data.skills.{order[],pick_rate,play,win}", "data.skill_masteries.{ids[],pick_rate,play,win}",
              "data.summoner_spells.{ids[],pick_rate,play,win}"]
    for name in champion_variants(info, cid)[:3]:
        ok, body = OPGG.call(tool, {"game_mode": "ranked", "champion": name, "position": OPGG_POS[role],
                                    "lang": "en_US", "desired_output_fields": fields,
                                    "client_app": f"FritzAutopilot/{APP_VERSION}"})
        obj = parse_opgg(body)
        data = obj.get("data") if isinstance(obj, dict) else None
        if isinstance(data, dict) and data:
            build = build_from_opgg(data)
            if build["page"] or build["core"]:
                build["t"] = time.time()
                BUILD_CACHE[key] = build
                save_build_cache()
                return build
        if not ok:
            break
    return None


# ---- Item set in de winkel -------------------------------------------------------

def push_item_set(creds, cid, role, build):
    """Zet de build als item set 'Fritz · <champion> <rol>' in de client. Geeft (ok, uitleg)."""
    st, me = lcu_request(creds, "GET", "/lol-summoner/v1/current-summoner")
    if st != 200 or not isinstance(me, dict) or not me.get("summonerId"):
        return False, "summoner onbekend"
    sid = me["summonerId"]
    st, sets = lcu_request(creds, "GET", f"/lol-item-sets/v1/item-sets/{sid}/sets")
    if st != 200 or not isinstance(sets, dict):
        sets = {"accountId": me.get("accountId"), "itemSets": [], "timestamp": 0}
    uid = f"fritz-{cid}-{role.lower()}"
    item_sets = [x for x in sets.get("itemSets") or [] if isinstance(x, dict) and x.get("uid") != uid]
    fritz = [x for x in item_sets if str(x.get("uid", "")).startswith("fritz-")]
    for old in fritz[24:]:                                   # nooit meer dan 25 Fritz-sets
        item_sets.remove(old)

    blocks = []

    def block(title, ids):
        counts = {}
        for i in ids:
            counts[i] = counts.get(i, 0) + 1
        if counts:
            blocks.append({"type": title, "hideIfSummonerSpell": "", "showIfSummonerSpell": "",
                           "items": [{"id": str(i), "count": n} for i, n in counts.items()]})

    order = " > ".join(build.get("max") or [])
    block("Start" + (f"  ·  skills max {order}" if order else ""), build.get("starter") or [])
    block("Kern-items", build.get("core") or [])
    block("Laarzen", build.get("boots") or [])
    block("Situationeel", build.get("situational") or [])
    if not blocks:
        return False, "geen items in het OP.GG-antwoord"
    title = f"Fritz · {champ_name(cid)} {ROLE_NL[role]}"
    item_sets.insert(0, {"uid": uid, "title": title, "type": "custom", "map": "any", "mode": "any",
                         "sortrank": 0, "startedFrom": "blank", "associatedChampions": [cid],
                         "associatedMaps": [11], "preferredItemSlots": [], "blocks": blocks})
    body = {"accountId": sets.get("accountId") or me.get("accountId"), "itemSets": item_sets,
            "timestamp": int(time.time() * 1000)}
    st, _ = lcu_request(creds, "PUT", f"/lol-item-sets/v1/item-sets/{sid}/sets", body)
    return (st in OK), (title if st in OK else f"status {st}")


# ---- Sessie en eigen games (voor het rune-leren) --------------------------------
TIERS = ["IRON", "BRONZE", "SILVER", "GOLD", "PLATINUM", "EMERALD", "DIAMOND", "MASTER", "GRANDMASTER", "CHALLENGER"]
DIVISIONS = {"IV": 0, "III": 1, "II": 2, "I": 3}
SR_QUEUES = {400: "Normal", 420: "Ranked Solo/Duo", 430: "Normal", 440: "Ranked Flex", 480: "Swiftplay", 490: "Quickplay"}
TIER_NL = {"IRON": "Iron", "BRONZE": "Bronze", "SILVER": "Silver", "GOLD": "Gold", "PLATINUM": "Platinum",
           "EMERALD": "Emerald", "DIAMOND": "Diamond", "MASTER": "Master", "GRANDMASTER": "Grandmaster",
           "CHALLENGER": "Challenger"}


def parse_solo(data):
    """Solo/Duo-rang uit /lol-ranked/v1/current-ranked-stats. Placements / tijdelijke stand -> 'provisional'."""
    if not isinstance(data, dict):
        return None
    q = (data.get("queueMap") or {}).get("RANKED_SOLO_5x5")
    if not q:
        q = next((x for x in data.get("queues") or []
                  if isinstance(x, dict) and x.get("queueType") == "RANKED_SOLO_5x5"), None)
    if not isinstance(q, dict) or q.get("tier") not in TIERS:
        return None
    lp = q.get("leaguePoints") or 0
    prov = bool(q.get("isProvisional")) or (q.get("provisionalGamesRemaining") or 0) > 0 or lp < 0
    return {"tier": q["tier"], "division": q.get("division") or "", "lp": lp,
            "wins": q.get("wins") or 0, "losses": q.get("losses") or 0, "provisional": prov,
            "left": q.get("provisionalGamesRemaining") or 0}


def valid_rank(r):
    """Echte stand (geen placements/tijdelijke waarde)?"""
    return bool(r) and r.get("tier") in TIERS and not r.get("provisional") and (r.get("lp") or 0) >= 0


def lp_abs(tier, division, lp):
    if tier not in TIERS:
        return None
    t = TIERS.index(tier)
    return 7 * 400 + (lp or 0) if t >= 7 else t * 400 + DIVISIONS.get(division, 0) * 100 + (lp or 0)


def rank_text(r):
    if not r or r.get("tier") not in TIERS:
        return "Unranked"
    if r.get("provisional"):
        return tr("Placements ({p0} games te gaan)", p0=r["left"]) if r.get("left") else tr("Placements")
    div = "" if TIERS.index(r["tier"]) >= 7 else f" {r.get('division', '')}"
    return f"{TIER_NL[r['tier']]}{div} · {r.get('lp', 0)} LP"


def day_start():
    """Een speeldag loopt van 06:00 tot 06:00 (een late avondsessie telt bij die avond)."""
    now = datetime.now()
    d = now.date() if now.hour >= 6 else date.fromordinal(now.date().toordinal() - 1)
    return d, datetime(d.year, d.month, d.day, 6).timestamp()


def role_from_timeline(p):
    tl = p.get("timeline") or {}
    lane, role = str(tl.get("lane") or "").upper(), str(tl.get("role") or "").upper()
    if lane == "TOP":
        return "TOP"
    if lane == "JUNGLE":
        return "JUNGLE"
    if lane in ("MIDDLE", "MID"):
        return "MIDDLE"
    if lane in ("BOTTOM", "BOT"):
        return "UTILITY" if "SUPPORT" in role else "BOTTOM"
    return None


class GameBook:
    """Houdt je games bij (uit de match history van de client) + wat Fritz in champ select koos."""

    def __init__(self):
        self.lock = threading.Lock()
        self.busy = False
        self.pending = []                 # champ selects die nog geen gespeelde game zijn
        self.last_refresh = 0.0
        self.refresh_at = []              # geplande extra verversingen (na een game)
        self.rank = None
        self.games = read_json_safely(GAMES_FILE, list)

    def save(self):
        write_safely(GAMES_FILE, json.dumps(self.games[-1000:]), backup=True)

    def note_champ_select(self, champ, role, opp, page_sig):
        with self.lock:
            self.pending = [p for p in self.pending if time.time() - p["t"] < 3 * 3600][-5:]
            self.pending.append({"t": time.time(), "champ": champ, "role": role, "opp": opp, "sig": page_sig})

    def game_ended(self):
        now = time.time()
        self.refresh_at = [now + 8, now + 45, now + 120, now + 300, now + 600]   # match history loopt wat achter

    def maybe_refresh(self, creds):
        now = time.time()
        due = [t for t in self.refresh_at if t <= now]
        if not due and now - self.last_refresh < 300:
            return
        self.refresh_at = [t for t in self.refresh_at if t > now]
        if self.busy:
            return
        self.busy = True
        self.last_refresh = now
        threading.Thread(target=self._refresh, args=(creds,), daemon=True).start()

    def _refresh(self, creds):
        try:
            self.refresh(creds)
        except Exception:
            pass
        finally:
            self.busy = False

    def refresh(self, creds):
        # 1. rang (Solo/Duo) + beginstand van vandaag
        st, data = lcu_request(creds, "GET", "/lol-ranked/v1/current-ranked-stats")
        rank = parse_solo(data) if st == 200 else None
        self.rank = rank
        record_lp(rank)
        day, start_ts = day_start()
        ses = SETTINGS.get("session") if isinstance(SETTINGS.get("session"), dict) else {}
        if ses.get("day") != day.isoformat():
            ses = {"day": day.isoformat(), "start": rank}
            SETTINGS["session"] = ses
            save_settings()
        elif valid_rank(rank) and not valid_rank(ses.get("start")):
            ses["start"] = rank                      # beginstand was leeg of een tijdelijke stand (placements)
            save_settings()

        # 2. laatste 20 games
        st, mh = lcu_request(creds, "GET",
                             "/lol-match-history/v1/products/lol/current-summoner/matches?begIndex=0&endIndex=19")
        new = 0
        if st == 200 and isinstance(mh, dict):
            gl = (mh.get("games") or {}).get("games") if isinstance(mh.get("games"), dict) else mh.get("games")
            st2, me = lcu_request(creds, "GET", "/lol-summoner/v1/current-summoner")
            puuid = me.get("puuid") if st2 == 200 and isinstance(me, dict) else None
            with self.lock:
                known = {g.get("id") for g in self.games}
                by_id = {g.get("id"): g for g in self.games}
                for g in gl if isinstance(gl, list) else []:
                    rec = self._parse_game(g, puuid)
                    old = by_id.get(rec["id"]) if rec else None
                    if old is not None and old.get("cs") is None and rec.get("cs") is not None:
                        for k in ("cs", "vision", "dmg", "dur", "multi"):      # oudere games: stats aanvullen
                            old[k] = rec[k]
                        new += 1
                    if rec and rec["id"] not in known:
                        self.games.append(rec)
                        known.add(rec["id"])
                        new += 1
                self.games.sort(key=lambda g: g.get("t") or 0)
                if new:
                    self.save()
            # eenmaal per dag: oudere games ophalen (als de client ze geeft), dan heeft je profiel meer om van te leren
            if SETTINGS.get("hist_backfill") != day.isoformat():
                SETTINGS["hist_backfill"] = day.isoformat()
                save_settings()
                st3, mh2 = lcu_request(creds, "GET",
                                       "/lol-match-history/v1/products/lol/current-summoner/matches?begIndex=20&endIndex=99")
                gl2 = ((mh2.get("games") or {}).get("games") if isinstance(mh2.get("games"), dict) else mh2.get("games")) \
                    if st3 == 200 and isinstance(mh2, dict) else None
                if isinstance(gl2, list):
                    with self.lock:
                        known = {g.get("id") for g in self.games}
                        for g in gl2:
                            rec = self._parse_game(g, puuid)
                            if rec and rec["id"] not in known:
                                self.games.append(rec)
                                known.add(rec["id"])
                        self.games.sort(key=lambda g: g.get("t") or 0)
                    self.save()
            if puuid:
                self.enrich(creds, puuid)
        UI.set(session=self.summary(rank, ses, start_ts))

    def enrich(self, creds, puuid):
        """Per game de hele wedstrijd erbij halen (alle spelers, objectives, goudverloop) voor je profiel.
        Een paar per keer, nieuwste eerst; wat al binnen is wordt niet opnieuw gevraagd."""
        now = time.time()
        todo = [g for g in reversed(self.games) if not isinstance(g.get("x"), dict) and g.get("id")
                and now - (g.get("t") or 0) < 400 * 86400][:ENRICH_BATCH]
        done = 0
        for g in todo:
            # een net gespeelde game staat vaak nog niet (helemaal) klaar bij Riot: die vaker en langer proberen
            recent = now - (g.get("t") or 0) - (g.get("dur") or 1800) < 6 * 3600
            tries = ENRICH_TRIES_RECENT if recent else 3
            try:
                x = enrich_game(creds, g["id"], puuid, g.get("role"), wait=recent and (g.get("xa") or 0) < tries - 1)
            except ConnectionError:
                break
            except Exception:
                x = None
            if x is None:
                g["xa"] = (g.get("xa") or 0) + 1
                if g["xa"] < tries:
                    continue
                x = {"v": ENRICH_VERSION, "none": True}          # na genoeg pogingen opgeven
            g["x"] = x
            g.pop("xa", None)
            done += 1
            time.sleep(0.25)
        if done:
            with self.lock:
                self.save()
            if len(todo) >= ENRICH_BATCH:           # nog meer te doen: over een halve minuut verder
                self.refresh_at.append(time.time() + 30)

    def _parse_game(self, g, puuid):
        if not isinstance(g, dict) or g.get("queueId") not in SR_QUEUES:
            return None
        if (g.get("gameDuration") or 0) < 300:
            return None                                       # remake
        parts = [p for p in g.get("participants") or [] if isinstance(p, dict)]
        if len(parts) > 1 and puuid:
            ids = {i.get("participantId"): (i.get("player") or {}).get("puuid")
                   for i in g.get("participantIdentities") or [] if isinstance(i, dict)}
            parts = [p for p in parts if ids.get(p.get("participantId")) == puuid]
        if not parts:
            return None
        p, stt = parts[0], parts[0].get("stats") or {}
        t = (g.get("gameCreation") or 0) / 1000
        champ = p.get("championId")
        role = role_from_timeline(p)
        opp, sig = None, None
        with_pending = next((x for x in self.pending if x["champ"] == champ and abs(x["t"] - t) < 900), None)
        if with_pending:
            role, opp, sig = with_pending["role"], with_pending["opp"], with_pending["sig"]
            self.pending.remove(with_pending)
        perks = [stt.get(f"perk{i}") for i in range(6)]
        shards = [stt.get(f"statPerk{i}") for i in range(3)]
        return {"id": g.get("gameId"), "t": t, "queue": g.get("queueId"), "champ": champ, "role": role,
                "opp": opp, "fritz_sig": sig, "win": bool(stt.get("win")),
                "k": stt.get("kills") or 0, "d": stt.get("deaths") or 0, "a": stt.get("assists") or 0,
                "primary": stt.get("perkPrimaryStyle"), "secondary": stt.get("perkSubStyle"),
                "perks": perks if all(isinstance(x, int) and x for x in perks) else None,
                "shards": shards if all(isinstance(x, int) and x for x in shards) else None,
                "cs": (stt.get("totalMinionsKilled") or 0) + (stt.get("neutralMinionsKilled") or 0)
                if "totalMinionsKilled" in stt else None,
                "vision": stt.get("visionScore"), "dmg": stt.get("totalDamageDealtToChampions"),
                "multi": stt.get("largestMultiKill"), "dur": int(g.get("gameDuration") or 0)}

    def summary(self, rank, ses, start_ts):
        today = [g for g in self.games if (g.get("t") or 0) >= start_ts]
        per = {}
        for g in today:
            c = per.setdefault(g["champ"], {"champ": g["champ"], "name": champ_name(g["champ"]),
                                            "games": 0, "wins": 0, "k": 0, "d": 0, "a": 0})
            c["games"] += 1
            c["wins"] += 1 if g["win"] else 0
            for x in "kda":
                c[x] += g.get(x) or 0
        start = ses.get("start") if isinstance(ses, dict) else None
        delta = None
        ranked_today = [g for g in today if g.get("queue") == 420]
        if valid_rank(rank) and valid_rank(start):
            a, b = lp_abs(rank["tier"], rank["division"], rank["lp"]), lp_abs(start["tier"], start["division"], start["lp"])
            delta = a - b if a is not None and b is not None else None
            # onmogelijk grote sprong (rank-reset, nieuwe split): vanaf nu opnieuw tellen
            if delta is not None and abs(delta) > 45 * max(1, len(ranked_today)) + 60:
                ses["start"] = rank
                save_settings()
                delta = 0
        # voor het overzicht: uitslagen van vandaag, speeltijd, je reeks en het LP-verloop van vandaag
        streak = 0
        for g in reversed([g for g in self.games if g.get("queue") in SR_QUEUES]):
            if streak == 0:
                streak = 1 if g.get("win") else -1
            elif (streak > 0) == bool(g.get("win")):
                streak += 1 if streak > 0 else -1
            else:
                break
        pts = []
        try:
            with _lp_lock:
                before = [p for p in LP_HIST if p["t"] < start_ts]
                pts = ([before[-1]["abs"]] if before else []) + [p["abs"] for p in LP_HIST if p["t"] >= start_ts]
        except Exception:
            pts = []
        extra = {"results": [{"win": bool(g["win"]), "champ": g["champ"], "t": g.get("t")} for g in today][-14:],
                 "time": sum(g.get("dur") or 0 for g in today), "streak": streak, "lp_pts": pts[-40:]}
        return {**extra, "wins": sum(1 for g in today if g["win"]), "losses": sum(1 for g in today if not g["win"]),
                "ranked_wins": sum(1 for g in ranked_today if g["win"]),
                "ranked_losses": sum(1 for g in ranked_today if not g["win"]),
                "lp_delta": delta, "rank": rank_text(rank) if rank else None,
                "season": f"{rank['wins']}W {rank['losses']}L" if rank else None,
                "champions": sorted(per.values(), key=lambda c: -c["games"]),
                "updated": time.time()}


GAMEBOOK = GameBook()


def page_sig(page):
    perks = list(page["perks"]) + list(page["sub"])
    return f"{page['primary']}/{page['secondary']}/" + ",".join(str(p) for p in perks)


def game_page(g):
    perks = g.get("perks")
    if not perks or not g.get("primary") or not g.get("secondary"):
        return None
    page = rune_page(g["primary"], perks[:4], g["secondary"], perks[4:6], ["adaptive", "adaptive", "health_scaling"])
    if g.get("shards"):
        page["shard_ids"] = g["shards"]
    return page


def learned_pages(champ, role):
    """Jouw pagina's voor champion + rol met resultaat, beste eerst."""
    groups = {}
    for g in GAMEBOOK.games:
        if g.get("champ") != champ or g.get("role") != role:
            continue
        page = game_page(g)
        if not page:
            continue
        sig = page_sig(page)
        grp = groups.setdefault(sig, {"sig": sig, "page": page, "games": 0, "wins": 0, "opps": {}})
        grp["games"] += 1
        grp["wins"] += 1 if g["win"] else 0
    for grp in groups.values():
        grp["score"] = (grp["wins"] + 1) / (grp["games"] + 2)   # voorzichtig: weinig games -> richting 50%
    return sorted(groups.values(), key=lambda x: (-x["score"], -x["games"]))


def learned_advice(champ, role, prof, chosen):
    """Is er een eigen pagina die duidelijk beter werkt dan wat Fritz nu kiest? -> (groep, huidige groep)"""
    pages = learned_pages(champ, role)
    if not pages:
        return None, None
    cur = next((p for p in pages if chosen and p["sig"] == page_sig(chosen)), None)
    best = next((p for p in pages if p["games"] >= LEARN_MIN_GAMES and page_matches(p["page"], prof)), None)
    if not best or (cur and best["sig"] == cur["sig"]):
        return None, cur
    base = cur["score"] if cur else 0.5
    if best["score"] >= base + 0.08 and best["wins"] * 2 >= best["games"]:
        return best, cur
    return None, cur


def page_label(page):
    return f"{perk_name(page['perks'][0])} + {perk_name(page['secondary'])}"


def runes_payload():
    styles = rune_styles()
    out_styles = []
    for st in styles:
        if not isinstance(st, dict):
            continue
        slots = st.get("slots") or []
        rows = [_slot_perks(sl) for sl in slots if "statmod" not in str(sl.get("type", "")).lower()]
        shards = [_slot_perks(sl) for sl in slots if "statmod" in str(sl.get("type", "")).lower()]
        out_styles.append({"id": st.get("id"), "name": st.get("name") or STYLE_NAMES.get(st.get("id"), ""),
                           "icon": st.get("iconPath") or "", "rows": rows, "shards": shards})

    def norm(page):
        ids, err = build_perk_ids(page, styles)
        if err or not ids:
            shards = page.get("shard_ids") or [SHARD_IDS.get(x, 5008) for x in page.get("shards") or []]
            return {"primary": page["primary"], "perks": page["perks"], "secondary": page["secondary"],
                    "sub": page["sub"], "shard_ids": shards}
        return {"primary": page["primary"], "perks": ids[:4], "secondary": page["secondary"],
                "sub": ids[4:6], "shard_ids": ids[6:9]}

    sets = []
    for key, base in BUILTIN_SETS.items():
        cid, role, variant = key.split("|")
        sets.append({"key": key, "champ": int(cid), "name": champ_name(int(cid)), "role": role, "variant": variant,
                     "variant_label": UDYR_STYLE_NL.get(variant, ""), "builtin": True,
                     "types": [k for k, _ in RUNE_TYPES if k in base],
                     "defaults": {t: norm(pg) for t, pg in base.items() if t in RUNE_TYPE_KEYS}})
    meta = {pid: m for pid, m in _RUNE_META["perks"].items()}
    for pid, name in _RUNE_META["names"].items():
        meta.setdefault(pid, {"name": name, "icon": "", "desc": ""})
    return {"styles": out_styles, "perks": meta, "sets": sets, "types": RUNE_TYPES,
            "own_types": [k for k, _ in RUNE_TYPES if k != "artillery"],
            "style_builtin": BUILTIN_STYLE_META, "kinds": [[k, KIND_NL[k]] for k in STYLE_KINDS],
            "online_exclude": sorted(ONLINE_RUNES_EXCLUDE)}


def stats_payload(scope="all"):
    rune_styles()
    by = {}
    for g in GAMEBOOK.games:
        if g.get("role") and game_page(g):
            by.setdefault((g["champ"], g["role"]), 0)
            by[(g["champ"], g["role"])] += 1
    learn = []
    for (champ, role), n in sorted(by.items(), key=lambda x: -x[1])[:12]:
        pages = learned_pages(champ, role)[:4]
        learn.append({"champ": champ, "name": champ_name(champ), "role": role, "games": n,
                      "pages": [{"label": page_label(p["page"]), "games": p["games"], "wins": p["wins"],
                                 "ready": p["games"] >= LEARN_MIN_GAMES} for p in pages]})
    recent = []
    for g in reversed(GAMEBOOK.games[-12:]):
        page = game_page(g)
        recent.append({"champ": g["champ"], "name": champ_name(g["champ"]), "role": g.get("role"),
                       "opp": g.get("opp"), "opp_name": champ_name(g["opp"]) if g.get("opp") else None,
                       "win": g["win"], "kda": f"{g.get('k', 0)}/{g.get('d', 0)}/{g.get('a', 0)}",
                       "runes": page_label(page) if page else None, "t": g.get("t"),
                       "queue": SR_QUEUES.get(g.get("queue"), ""), "id": g.get("id"),
                       "rates": {k: round(v, 2) for k, v in (game_rates(g) or {}).items()} or None,
                       "dur": g.get("dur"), "cmp": compare_stats(g["champ"], g.get("role"), g.get("id"))
                       if game_rates(g) else None})
    with _lp_lock:
        lp = list(LP_HIST)
    return {"session": UI.s.get("session"), "learn": learn, "recent": recent,
            "learn_mode": LEARN_MODE, "min_games": LEARN_MIN_GAMES,
            "lp": lp, "tiers": [TIER_NL[t] for t in TIERS], "last_report": SETTINGS.get("last_report"),
            "tier_ids": TIERS, "profile": profile_payload(scope)}


# ---- Profiel: wat Fritz uit al je games haalt (Statistieken) ----------------------
ENRICH_VERSION = 1
ENRICH_BATCH = 30
ENRICH_TRIES_RECENT = 10     # net gespeelde game: zo vaak opnieuw proberen (ongeveer een half uur lang)


def _pname(pl):
    if not isinstance(pl, dict):
        return ""
    if pl.get("gameName"):
        return f"{pl['gameName']}#{pl.get('tagLine') or ''}".rstrip("#")
    return str(pl.get("summonerName") or "")


def enrich_game(creds, gid, puuid, my_role=None, wait=False):
    """Compacte samenvatting van één hele game: jouw plek in de lobby, aandelen in je team,
    objectives, teamgenoten/tegenstanders en (als het lukt) het goudverschil per minuut.
    wait=True: net gespeelde game; ontbreekt er nog iets, dan None (= later opnieuw proberen)."""
    st, gm = lcu_request(creds, "GET", f"/lol-match-history/v1/games/{gid}")
    if st == 404:
        return None if wait else {"v": ENRICH_VERSION, "none": True}
    if st != 200 or not isinstance(gm, dict):
        return None
    parts = [p for p in gm.get("participants") or [] if isinstance(p, dict)]
    ident = {i.get("participantId"): (i.get("player") or {}) for i in gm.get("participantIdentities") or [] if isinstance(i, dict)}
    me = next((p for p in parts if (ident.get(p.get("participantId")) or {}).get("puuid") == puuid), None)
    if me is None or len(parts) != 10 or not any((p.get("stats") or {}) for p in parts):
        return None if wait else {"v": ENRICH_VERSION, "none": True}
    side = me.get("teamId")
    mine = [p for p in parts if p.get("teamId") == side]
    foes = [p for p in parts if p.get("teamId") != side]

    def S(p, k):
        v = (p.get("stats") or {}).get(k)
        return v if isinstance(v, (int, float)) else 0

    cs = lambda p: S(p, "totalMinionsKilled") + S(p, "neutralMinionsKilled")
    tk = sum(S(p, "kills") for p in mine)
    ek = sum(S(p, "kills") for p in foes)
    team_kills = {side: tk, None: ek}

    def kp(p):
        t = tk if p.get("teamId") == side else ek
        return (S(p, "kills") + S(p, "assists")) / t if t else 0
    vals = {"dmg": lambda p: S(p, "totalDamageDealtToChampions"), "gold": lambda p: S(p, "goldEarned"),
            "kills": lambda p: S(p, "kills"), "deaths": lambda p: -S(p, "deaths"), "vis": lambda p: S(p, "visionScore"),
            "cs": cs, "taken": lambda p: S(p, "totalDamageTaken") + S(p, "damageSelfMitigated"),
            "cc": lambda p: S(p, "timeCCingOthers"), "obj": lambda p: S(p, "damageDealtToObjectives"), "kp": kp}
    place = {}
    for k, f in vals.items():
        mv = f(me)
        place[k] = 1 + sum(1 for p in parts if f(p) > mv)

    def share(k, f=None):
        f = f or (lambda p: S(p, k))
        t = sum(f(p) for p in mine)
        return round(f(me) / t, 3) if t else None
    teams = {t.get("teamId"): t for t in gm.get("teams") or [] if isinstance(t, dict)}

    def tinfo(t):
        t = t or {}
        return {"drag": t.get("dragonKills") or 0, "baron": t.get("baronKills") or 0, "herald": t.get("riftHeraldKills") or 0,
                "tower": t.get("towerKills") or 0, "grubs": t.get("hordeKills") or 0,
                "fd": bool(t.get("firstDargon", t.get("firstDragon"))), "ft": bool(t.get("firstTower")),
                "fb": bool(t.get("firstBlood")), "fbar": bool(t.get("firstBaron"))}
    enemy_side = next((p.get("teamId") for p in foes), None)
    who = lambda p: [(ident.get(p.get("participantId")) or {}).get("puuid") or "", _pname(ident.get(p.get("participantId"))),
                     p.get("championId")]
    x = {"v": ENRICH_VERSION, "side": side, "tk": tk, "ek": ek, "place": place,
         "dmg_sh": share("totalDamageDealtToChampions"), "gold_sh": share("goldEarned"),
         "taken_sh": share("", vals["taken"]), "kp": round(kp(me), 3),
         "fb": 1 if S(me, "firstBloodKill") else 2 if S(me, "firstBloodAssist") else 0,
         "ff": 2 if S(me, "gameEndedInEarlySurrender") else 1 if S(me, "gameEndedInSurrender") else 0,
         "multi": [S(me, "doubleKills"), S(me, "tripleKills"), S(me, "quadraKills"), S(me, "pentaKills")],
         "spree": S(me, "largestKillingSpree"), "wards": S(me, "wardsPlaced"), "wk": S(me, "wardsKilled"),
         "pink": S(me, "visionWardsBoughtInGame"), "turret": S(me, "damageDealtToTurrets"), "lvl": S(me, "champLevel"),
         "my": tinfo(teams.get(side)), "en": tinfo(teams.get(enemy_side)),
         "mates": [who(p) for p in mine if p is not me], "foes": [who(p) for p in foes]}
    # lane-tegenstander: de tegenstander met dezelfde rol
    role = my_role or role_from_timeline(me)
    same = [p for p in foes if role and role_from_timeline(p) == role]
    opp = same[0] if len(same) == 1 else None
    if opp is not None:
        x["opp"] = opp.get("championId")
    # goudverloop (team en lane) uit de timeline
    try:
        st2, tl = lcu_request(creds, "GET", f"/lol-match-history/v1/game-timelines/{gid}")
    except ConnectionError:
        raise
    except Exception:
        st2, tl = 0, None
    if st2 == 200 and isinstance(tl, dict):
        team = {p.get("participantId"): p.get("teamId") for p in parts}
        diff, lane = [], []
        for fr in tl.get("frames") or []:
            pf = (fr or {}).get("participantFrames") if isinstance(fr, dict) else None
            if not isinstance(pf, dict):
                continue
            tot, by = 0, {}
            for v in pf.values():
                if isinstance(v, dict):
                    g = v.get("totalGold") or 0
                    by[v.get("participantId")] = (g, (v.get("minionsKilled") or 0) + (v.get("jungleMinionsKilled") or 0))
                    tot += g if team.get(v.get("participantId")) == side else -g
            diff.append(int(tot))
            if opp is not None and me.get("participantId") in by and opp.get("participantId") in by:
                a, b = by[me.get("participantId")], by[opp.get("participantId")]
                lane.append((a[0] - b[0], a[1] - b[1]))
        if len(diff) > 5:
            at = lambda m: diff[m] if len(diff) > m else None
            x.update(g10=at(10), g15=at(15), g20=at(20), gmax=max(diff), gmin=min(diff))
        if len(lane) > 15:
            x.update(lg10=lane[10][0], lc10=lane[10][1], lg15=lane[15][0])
    if wait and "g15" not in x and (gm.get("gameDuration") or 0) >= 16 * 60:
        return None                       # goudverloop nog niet beschikbaar: straks nog eens
    return x


def _wr(lst):
    return round(100 * sum(1 for g in lst if g.get("win")) / len(lst)) if lst else None


def _smooth(w, n):
    return (w + 2.5) / (n + 5)          # winrate met wat voorzichtigheid bij weinig games


def _sessions(games):
    """Games per 'sessie' (meer dan 90 minuten pauze = nieuwe sessie): (game, nummer in de sessie)."""
    out, prev_end, n = [], None, 0
    for g in games:
        t = g.get("t") or 0
        n = n + 1 if prev_end is not None and t - prev_end < 90 * 60 else 1
        out.append((g, n))
        prev_end = t + (g.get("dur") or 1800)
    return out


ARCHETYPES = [   # sleutel, dimensies die tellen, naam, omschrijving
    ("carry", ("dmg", "kills", "gold"), "De Carry", "De schade en de kills komen bij jou vandaan. Jouw team speelt om jou heen."),
    ("fighter", ("kp", "kills", "dmg"), "De Teamfighter", "Waar gevochten wordt, ben jij erbij. Bijna elke kill van je team heeft jouw naam erop."),
    ("wall", ("taken", "cc", "kp"), "Het Bolwerk", "Jij vangt de klappen op en zet de tegenstanders vast. Zonder jou valt je team om."),
    ("brain", ("vis", "kp", "cc"), "De Strateeg", "Jij ziet de map: vision, roams en het juiste gevecht op het juiste moment."),
    ("survivor", ("deaths", "gold", "cs"), "De Overlever", "Je gaat zelden dood en bouwt rustig een voorsprong op. Geduld is jouw wapen."),
    ("objective", ("obj", "gold", "cs"), "De Objective-jager", "Torens, draken en barons: jij speelt om de map, niet om kills."),
]
DIMS = [("dmg", "Schade"), ("kills", "Kills"), ("deaths", "Overleven"), ("kp", "Kill participation"), ("gold", "Goud"),
        ("vis", "Vision"), ("cc", "Crowd control"), ("taken", "Frontline"), ("obj", "Objectives")]


def profile_payload(scope="all"):
    now = time.time()
    games = [g for g in GAMEBOOK.games if g.get("queue") in SR_QUEUES]
    if scope == "ranked":
        games = [g for g in games if g.get("queue") == 420]
    elif scope == "30d":
        games = [g for g in games if now - (g.get("t") or 0) < 30 * 86400]
    games.sort(key=lambda g: g.get("t") or 0)
    rich = [g for g in games if isinstance(g.get("x"), dict) and not g["x"].get("none")]
    pending = sum(1 for g in games if not isinstance(g.get("x"), dict))
    n = len(games)
    out = {"scope": scope, "n": n, "rich": len(rich), "pending": pending}
    if not n:
        return out
    wins = sum(1 for g in games if g.get("win"))
    K, D, A = (sum(g.get(k) or 0 for g in games) for k in "kda")
    out["overview"] = {"games": n, "wins": wins, "wr": round(100 * wins / n), "kda": round((K + A) / max(1, D), 2),
                       "k": round(K / n, 1), "d": round(D / n, 1), "a": round(A / n, 1),
                       "hours": round(sum(g.get("dur") or 0 for g in games) / 3600),
                       "kp": round(100 * sum(g["x"]["kp"] for g in rich) / len(rich)) if rich else None}
    # ---- speelstijl: jouw gemiddelde plek in de lobby (1 = beste van de 10) ----
    if len(rich) >= 3:
        dims = []
        for k, lbl in DIMS:
            vals = [g["x"]["place"][k] for g in rich if k in (g["x"].get("place") or {})]
            if not vals:
                continue
            avg = sum(vals) / len(vals)
            dims.append({"key": k, "label": tr(lbl), "place": round(avg, 1), "pct": round(100 * (10 - avg) / 9),
                         "top": round(100 * sum(1 for v in vals if v <= 2) / len(vals))})
        by = {d["key"]: d["pct"] for d in dims}
        best = max(ARCHETYPES, key=lambda a: sum(by.get(k, 50) for k in a[1]) / len(a[1]))
        second = max((a for a in ARCHETYPES if a is not best), key=lambda a: sum(by.get(k, 50) for k in a[1]) / len(a[1]))
        out["style"] = {"key": best[0], "title": tr(best[2]), "desc": tr(best[3]), "also": tr(second[2]), "dims": dims}
    out["cards"] = profile_cards(games, rich)
    out["when"] = profile_when(games)
    out["people"] = profile_people(rich)
    out["records"] = profile_records(games)
    return out


def profile_cards(games, rich):
    """'Wist je dat?': de opvallendste dingen uit je games, het sterkste verschil eerst."""
    cards, n_all, wr_all = [], len(games), _wr(games)

    def add(key, score, big, title, sub, tone="", bars=None, icon="✦"):
        cards.append({"key": key, "score": score, "big": big, "title": title, "sub": sub, "tone": tone, "bars": bars or [], "icon": icon})

    def compare(key, a, b, la, lb, title_good, title_bad, icon, min_n=4, min_diff=12):
        if len(a) < min_n or len(b) < min_n:
            return
        wa, wb = _wr(a), _wr(b)
        if abs(wa - wb) < min_diff:
            return
        good = wa > wb
        add(key, abs(wa - wb) / 100 * min(len(a), len(b)) ** 0.5, f"{wa}%", title_good if good else title_bad,
            tr("tegen {p0}% {p1} · {p2} games", p0=wb, p1=lb, p2=len(a) + len(b)), "good" if good else "bad",
            [{"l": la, "v": wa}, {"l": lb, "v": wb}], icon)
    # doodgaan
    compare("deaths", [g for g in games if (g.get("d") or 0) <= 3], [g for g in games if (g.get("d") or 0) >= 6],
            tr("≤3 deaths"), tr("6+ deaths"), tr("winrate als je 3 keer of minder doodgaat"), tr("winrate als je 3 keer of minder doodgaat"), "☠")
    # vermoeidheid / tilt
    ses = _sessions(games)
    early, late = [g for g, i in ses if i <= 2], [g for g, i in ses if i >= 4]
    if len(early) >= 6 and len(late) >= 6 and abs(_wr(early) - _wr(late)) >= 12:
        good = _wr(late) > _wr(early)
        add("fatigue", abs(_wr(late) - _wr(early)) / 100 * min(len(early), len(late)) ** 0.5 * 1.15, f"{_wr(late)}%",
            tr("winrate vanaf je 4e game op rij"),
            tr("tegen {p0}% in je eerste twee games · {p1} sessies", p0=_wr(early), p1=sum(1 for _, i in ses if i == 1)),
            "good" if good else "bad", [{"l": tr("game 1-2"), "v": _wr(early)}, {"l": tr("game 4+"), "v": _wr(late)}], "◷")
    after2 = []
    for i in range(2, len(ses)):
        (g0, i0), (g1, i1), (g2, i2) = ses[i - 2], ses[i - 1], ses[i]
        if i2 >= 3 and not g0.get("win") and not g1.get("win"):
            after2.append(g2)
    if len(after2) >= 4 and wr_all - _wr(after2) >= 10:
        add("tilt", (wr_all - _wr(after2)) / 100 * len(after2) ** 0.5 * 1.2, f"{_wr(after2)}%",
            tr("winrate direct na twee verliespartijen op rij"), tr("tegen {p0}% normaal · tijd voor een pauze?", p0=wr_all), "bad",
            [{"l": tr("na 2 verlies"), "v": _wr(after2)}, {"l": tr("normaal"), "v": wr_all}], "⚡")
    # tijd van de dag
    parts = {}
    for g in games:
        h = time.localtime(g.get("t") or 0).tm_hour
        parts.setdefault(0 if h < 6 else 1 if h < 12 else 2 if h < 18 else 3, []).append(g)
    names = [tr("'s nachts"), tr("'s ochtends"), tr("'s middags"), tr("'s avonds")]
    ok = [(k, v) for k, v in parts.items() if len(v) >= 4]
    if len(ok) >= 2:
        hi, lo = max(ok, key=lambda kv: _wr(kv[1])), min(ok, key=lambda kv: _wr(kv[1]))
        d = _wr(hi[1]) - _wr(lo[1])
        if d >= 15:
            add("daypart", d / 100 * min(len(hi[1]), len(lo[1])) ** 0.5, f"{_wr(hi[1])}%",
                tr("winrate {p0}", p0=names[hi[0]]), tr("maar {p0}% {p1} · {p2} games", p0=_wr(lo[1]), p1=names[lo[0]], p2=len(hi[1]) + len(lo[1])),
                "good", [{"l": names[hi[0]], "v": _wr(hi[1])}, {"l": names[lo[0]], "v": _wr(lo[1])}], "☾")
    # lengte van de game
    with_dur = [g for g in games if g.get("dur")]
    compare("length", [g for g in with_dur if g["dur"] >= 32 * 60], [g for g in with_dur if g["dur"] < 25 * 60],
            tr("32+ min"), tr("< 25 min"), tr("winrate in lange games (32+ minuten)"), tr("winrate in lange games (32+ minuten)"), "⌛")
    # kant van de map
    compare("side", [g for g in rich if g["x"].get("side") == 100], [g for g in rich if g["x"].get("side") == 200],
            tr("blauw"), tr("rood"), tr("winrate aan de blauwe kant"), tr("winrate aan de blauwe kant"), "◐", min_n=6, min_diff=12)
    if rich:
        # schade-aandeel en kill participation
        dsh = [g["x"]["dmg_sh"] for g in rich if g["x"].get("dmg_sh") is not None]
        if len(dsh) >= 5:
            v = round(100 * sum(dsh) / len(dsh))
            add("dmgshare", 0.35 + max(0, v - 22) / 30, f"{v}%", tr("van de schade van je team komt van jou"),
                tr("gemiddeld over {p0} games · een gelijk deel is 20%", p0=len(dsh)), "good" if v >= 24 else "", icon="✸")
        kps = [g["x"]["kp"] for g in rich if g["x"].get("kp") is not None]
        if len(kps) >= 5:
            v = round(100 * sum(kps) / len(kps))
            add("kp", 0.3 + max(0, v - 55) / 30, f"{v}%", tr("kill participation"),
                tr("jij doet mee aan {p0} van de 10 kills van je team", p0=round(v / 10)), "good" if v >= 60 else "", icon="⚔")
        # #1 in de lobby
        top = [g for g in rich if (g["x"].get("place") or {}).get("dmg") == 1]
        if len(top) >= 3:
            add("mvp", 0.4 + len(top) / len(rich), f"{len(top)}×", tr("de meeste schade van de hele lobby"),
                tr("van de {p0} games · daarvan won je er {p1}", p0=len(rich), p1=sum(1 for g in top if g.get("win"))), "good", icon="♛")
        # first blood
        fb = [g for g in rich if g["x"].get("fb")]
        if len(fb) >= 4:
            add("fb", 0.2 + max(0, _wr(fb) - wr_all) / 100 * len(fb) ** 0.5, f"{_wr(fb)}%", tr("winrate als jij bij first blood betrokken bent"),
                tr("{p0} keer · normaal {p1}%", p0=len(fb), p1=wr_all), "good" if _wr(fb) > wr_all else "bad", icon="✚")
        # first tower
        ft = [g for g in rich if (g["x"].get("my") or {}).get("ft")]
        nft = [g for g in rich if (g["x"].get("en") or {}).get("ft")]
        if len(ft) >= 4 and len(nft) >= 4 and _wr(ft) - _wr(nft) >= 20:
            add("tower", (_wr(ft) - _wr(nft)) / 100 * min(len(ft), len(nft)) ** 0.5 * 0.8, f"{_wr(ft)}%",
                tr("winrate als jouw team de eerste toren pakt"), tr("en {p0}% als de tegenstander hem pakt", p0=_wr(nft)), "good",
                [{"l": tr("wij eerst"), "v": _wr(ft)}, {"l": tr("zij eerst"), "v": _wr(nft)}], "♜")
        # comebacks en throws (goudverschil op 15 minuten)
        behind = [g for g in rich if (g["x"].get("g15") or 0) <= -2000]
        ahead = [g for g in rich if (g["x"].get("g15") or 0) >= 2000]
        cb = sum(1 for g in behind if g.get("win"))
        if len(behind) >= 3 and cb:
            add("comeback", 0.3 + cb / len(behind) * 1.4, f"{cb}/{len(behind)}", tr("comebacks"),
                tr("games gewonnen waarin je team op 15 min 2k+ goud achter stond"), "good" if cb / len(behind) >= 0.25 else "", icon="↺")
        th = sum(1 for g in ahead if not g.get("win"))
        if len(ahead) >= 3 and th:
            add("throw", 0.3 + th / len(ahead) * 1.6, f"{th}/{len(ahead)}", tr("voorsprongen weggegeven"),
                tr("games verloren terwijl je team op 15 min 2k+ goud voor stond"), "bad" if th / len(ahead) >= 0.25 else "", icon="↯")
        # lane
        lane = [g for g in rich if g["x"].get("lg15") is not None]
        if len(lane) >= 5:
            won = [g for g in lane if g["x"]["lg15"] > 300]
            lost = [g for g in lane if g["x"]["lg15"] < -300]
            v = round(100 * len(won) / len(lane))
            sub = tr("en dan win je {p0}% van je games", p0=_wr(won)) if len(won) >= 3 else tr("goud tegen je lane-tegenstander op 15 min")
            add("lane", 0.35 + abs(v - 50) / 60, f"{v}%", tr("van je lanes gewonnen (goud op 15 min)"), sub, "good" if v >= 50 else "bad",
                [{"l": tr("lane gewonnen"), "v": _wr(won)}, {"l": tr("lane verloren"), "v": _wr(lost)}] if len(won) >= 3 and len(lost) >= 3 else None, "⇆")
            cs10 = [g["x"]["lc10"] for g in lane if g["x"].get("lc10") is not None]
            if len(cs10) >= 5:
                v = round(sum(cs10) / len(cs10), 1)
                if abs(v) >= 4:
                    add("cs10", 0.25 + abs(v) / 25, f"{'+' if v > 0 else ''}{v:g}", tr("CS verschil op 10 minuten"),
                        tr("gemiddeld tegen je lane-tegenstander"), "good" if v > 0 else "bad", icon="⚘")
        # opgegeven games
        ff = [g for g in rich if g["x"].get("ff") and not g.get("win")]
        losses = [g for g in rich if not g.get("win")]
        if len(ff) >= 3 and losses:
            add("ff", 0.25 + len(ff) / len(losses) * 0.6, f"{round(100 * len(ff) / len(losses))}%",
                tr("van je verliespartijen eindigt in een surrender"), tr("{p0} van de {p1}", p0=len(ff), p1=len(losses)), "", icon="⚑")
        # multikills
        quad = sum((g["x"].get("multi") or [0, 0, 0, 0])[2] for g in rich)
        penta = sum((g["x"].get("multi") or [0, 0, 0, 0])[3] for g in rich)
        if penta:
            add("penta", 1.5 + penta, f"{penta}×", tr("pentakill"), tr("plus {p0} quadrakills", p0=quad) if quad else tr("legendarisch"), "good", icon="✪")
        elif quad >= 2:
            add("quadra", 0.6 + quad / 4, f"{quad}×", tr("quadrakill"), tr("zo dichtbij een penta…"), "good", icon="✪")
    # champions
    per = {}
    for g in games:
        per.setdefault(g["champ"], []).append(g)
    good = [(c, l) for c, l in per.items() if len(l) >= 5]
    if good:
        c, l = max(good, key=lambda cl: _smooth(sum(1 for g in cl[1] if g.get("win")), len(cl[1])))
        if _wr(l) >= wr_all + 8:
            add("best", (_wr(l) - wr_all) / 100 * len(l) ** 0.5, f"{_wr(l)}%", tr("winrate op {p0}", p0=champ_name(c)),
                tr("je beste champion · {p0} games", p0=len(l)), "good", icon="★")
        c2, l2 = min(good, key=lambda cl: _smooth(sum(1 for g in cl[1] if g.get("win")), len(cl[1])))
        if c2 != c and _wr(l2) <= wr_all - 10:
            add("trap", (wr_all - _wr(l2)) / 100 * len(l2) ** 0.5, f"{_wr(l2)}%", tr("winrate op {p0}", p0=champ_name(c2)),
                tr("veel gespeeld ({p0} games), maar het kost je LP", p0=len(l2)), "bad", icon="⚠")
    # langste winreeks
    best_run = run = 0
    for g in games:
        run = run + 1 if g.get("win") else 0
        best_run = max(best_run, run)
    if best_run >= 4:
        add("streak", 0.2 + best_run / 12, f"{best_run}", tr("wins op rij"), tr("je langste winreeks in deze games"), "good", icon="➶")
    cards.sort(key=lambda c: -c["score"])
    return cards[:9]


def profile_when(games):
    """Winrate per dagdeel, dag van de week, game in je sessie en lengte van de game."""
    def buckets(fn, keys):
        out = []
        for k in keys:
            lst = [g for g in games if fn(g) == k]
            out.append({"k": k, "n": len(lst), "wr": _wr(lst)})
        return out
    hour = lambda g: (time.localtime(g.get("t") or 0).tm_hour // 6 + 3) % 4      # 0 = ochtend .. 3 = nacht
    ses = {id(g): i for g, i in _sessions(games)}
    dur = lambda g: None if not g.get("dur") else 0 if g["dur"] < 25 * 60 else 1 if g["dur"] < 30 * 60 else 2 if g["dur"] < 35 * 60 else 3
    return {"day": buckets(hour, [0, 1, 2, 3]),
            "week": buckets(lambda g: time.localtime(g.get("t") or 0).tm_wday, list(range(7))),
            "session": buckets(lambda g: min(5, ses.get(id(g), 1)), [1, 2, 3, 4, 5]),
            "length": buckets(dur, [0, 1, 2, 3])}


def profile_people(rich):
    """Met en tegen wie: vaste teamgenoten, champions in je team en tegenstanders."""
    mates, rivals, allies, enemies = {}, {}, {}, {}
    for g in rich:
        win = bool(g.get("win"))
        for pu, name, champ in g["x"].get("mates") or []:
            if pu:
                m = mates.setdefault(pu, {"name": name, "games": 0, "wins": 0, "champs": {}})
                m["games"] += 1
                m["wins"] += win
                m["name"] = name or m["name"]
                m["champs"][champ] = m["champs"].get(champ, 0) + 1
            if champ:
                a = allies.setdefault(champ, [0, 0])
                a[0] += 1
                a[1] += win
        for pu, name, champ in g["x"].get("foes") or []:
            if pu:
                r = rivals.setdefault(pu, {"name": name, "games": 0, "wins": 0, "champs": {}})
                r["games"] += 1
                r["wins"] += win
                r["name"] = name or r["name"]
                r["champs"][champ] = r["champs"].get(champ, 0) + 1
            if champ:
                e = enemies.setdefault(champ, [0, 0])
                e[0] += 1
                e[1] += win

    def plist(d, lim):
        lst = [dict(v, champ=max(v["champs"], key=v["champs"].get) if v["champs"] else None)
               for v in d.values() if v["games"] >= 2 and v["name"]]
        for v in lst:
            v.pop("champs", None)
        return sorted(lst, key=lambda v: (-v["games"], -v["wins"]))[:lim]

    base = sum(1 for g in rich if g.get("win")) / len(rich) if rich else 0.5

    def clist(d, best, lim):       # alleen wie echt beter (of slechter) uitpakt dan je gewone winrate
        lst = [{"champ": c, "name": champ_name(c), "games": n, "wins": w} for c, (n, w) in d.items()
               if n >= 3 and ((w / n > base) if best else (w / n < base))]
        lst.sort(key=lambda v: _smooth(v["wins"], v["games"]), reverse=best)
        return lst[:lim]
    return {"duos": plist(mates, 5), "rivals": plist(rivals, 3), "allies": clist(allies, True, 4), "nemesis": clist(enemies, False, 4)}


_PB_CACHE = {"t": 0.0, "n": -1, "data": {}}
PERSONAL_BAN_MIN = 3          # minstens zoveel games tegen een champion
PERSONAL_BAN_MAX = 5


def personal_bans(role):
    """Je lastigste tegenstanders voor deze rol: champions waartegen jij duidelijk vaker verliest dan normaal.
    Games in deze rol tellen het zwaarst, en het zwaarst als hij je lane-tegenstander was."""
    rich = [g for g in GAMEBOOK.games if isinstance(g.get("x"), dict) and not g["x"].get("none") and g.get("queue") in SR_QUEUES]
    if time.time() - _PB_CACHE["t"] < 60 and _PB_CACHE["n"] == len(rich) and role in _PB_CACHE["data"]:
        return _PB_CACHE["data"][role]
    if _PB_CACHE["n"] != len(rich):
        _PB_CACHE.update(n=len(rich), data={})
    _PB_CACHE["t"] = time.time()
    out = []
    if len(rich) >= 10:
        base = sum(1 for g in rich if g.get("win")) / len(rich)
        acc = {}
        for g in rich:
            same = g.get("role") == role
            for _, _, champ in g["x"].get("foes") or []:
                if not champ:
                    continue
                w = (2.0 if g["x"].get("opp") == champ else 1.0) if same else 0.4
                a = acc.setdefault(champ, [0.0, 0.0, 0, 0])      # gewogen games, gewogen wins, echte games, echte wins
                a[0] += w
                a[1] += w if g.get("win") else 0
                a[2] += 1
                a[3] += 1 if g.get("win") else 0
        for champ, (n, w, rn, rw) in acc.items():
            if rn < PERSONAL_BAN_MIN:
                continue
            sm = (w + 2.5 * base * 2) / (n + 5)                 # voorzichtig: weinig games trekken naar je gewone winrate
            if sm < base - 0.04:
                out.append({"id": champ, "name": champ_name(champ), "games": rn, "wins": rw, "score": round(sm, 3)})
        out.sort(key=lambda c: c["score"])
        out = out[:PERSONAL_BAN_MAX]
    _PB_CACHE["data"][role] = out
    return out


def profile_records(games):
    def rec(key, label, fn, fmt, cond=lambda g: True):
        lst = [g for g in games if cond(g) and fn(g) is not None]
        if not lst:
            return None
        g = max(lst, key=fn)
        return {"key": key, "label": tr(label), "val": fmt(fn(g)), "champ": g["champ"], "name": champ_name(g["champ"]),
                "t": g.get("t"), "win": bool(g.get("win"))}
    mins = lambda g: max(1, (g.get("dur") or 1800) / 60)
    out = [rec("kills", "Meeste kills", lambda g: g.get("k") or 0, str),
           rec("kda", "Beste KDA", lambda g: ((g.get("k") or 0) + (g.get("a") or 0)) / max(1, g.get("d") or 0),
               lambda v: f"{v:.1f}", lambda g: (g.get("k") or 0) + (g.get("a") or 0) >= 8),
           rec("dmg", "Meeste schade", lambda g: g.get("dmg"), lambda v: f"{v / 1000:.1f}k"),
           rec("cs", "Beste CS/min", lambda g: (g.get("cs") / mins(g)) if g.get("cs") is not None else None, lambda v: f"{v:.1f}",
               lambda g: (g.get("dur") or 0) >= 15 * 60 and g.get("role") not in ("UTILITY",)),
           rec("vis", "Meeste vision", lambda g: g.get("vision"), str),
           rec("long", "Langste game", lambda g: g.get("dur"), lambda v: f"{v // 60}:{v % 60:02d}")]
    return [r for r in out if r]


def badge_counts():
    out, n = {}, 0
    for g in GAMEBOOK.games:
        for b in game_badges(g):
            out[b] = out.get(b, 0) + 1
        n = n + 1 if g.get("win") else 0
        if n >= 5 and n % 5 == 0:
            out["streak5"] = out.get("streak5", 0) + 1
    return out


# =============================================================================
# Matchup-kaart, reserveplan, rapportkaart na de game, LP-verloop, kleuraccent
# =============================================================================
LP_FILE = DATA_DIR / "fritz_lp.json"          # jouw LP door de tijd (Solo/Duo)
DIAG_MATCHUP = DIAG_DIR / "opgg_matchup_antwoord.txt"
DIAG_COUNTERS = DIAG_DIR / "opgg_counters_antwoord.txt"
OPGG_LANG = {"en": "en_US"}
MATCHUP_CACHE = LRU(80)
COUNTER_CACHE = LRU(40)
MATCHUP_MIN_PROB = 0.30                   # pas een matchup tonen als de lane-tegenstander redelijk zeker is
TIP_WORDS = ("tip", "advice", "guide", "strateg", "key_point", "how_to", "playstyle", "laning", "note")
TIP_SKIP = ("url", "image", "icon", "video", "title", "name")
WR_KEYS = ("win_rate", "winrate", "my_win_rate", "win_ratio")
WR_SKIP = ("rune", "item", "skill", "spell", "boot", "synerg", "starter", "core", "build", "perk",
           "shard", "stat_mod", "tier", "counter")


def opgg_lang():
    return OPGG_LANG.get(LANG, "en_US")


def _walk(obj, path=(), depth=0):
    """Alle (pad, waarde)-paren in een JSON-achtige structuur (sleutels in kleine letters)."""
    if depth > 40:
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            yield from _walk(v, path + (str(k).lower(),), depth + 1)
    elif isinstance(obj, list):
        for v in obj:
            yield from _walk(v, path + ("[]",), depth + 1)
    else:
        yield path, obj


def _find_key(obj, key, depth=0):
    if depth > 40:
        return None
    if isinstance(obj, dict):
        if key in obj:
            return obj[key]
        vals = obj.values()
    elif isinstance(obj, list):
        vals = obj
    else:
        return None
    for v in vals:
        hit = _find_key(v, key, depth + 1)
        if hit is not None:
            return hit
    return None


def parse_any(body):
    """OP.GG-antwoord als structuur: hun eigen notatie, of het grootste JSON-object in de tekst."""
    obj = parse_opgg(body)
    if obj is not None:
        return obj
    best, dec, text = None, json.JSONDecoder(), body or ""
    for m in re.finditer(r"[\{\[]", text):
        try:
            o, end = dec.raw_decode(text, m.start())
        except ValueError:
            continue
        if (isinstance(o, dict) and o) or (isinstance(o, list) and o):
            size = end - m.start()
            if best is None or size > best[0]:
                best = (size, o)
    return best[1] if best else None


def _diag(path, *head_and_body):
    *head, body = head_and_body
    try:
        path.write_text(" ".join(str(h) for h in head) + "\n\n" + str(body)[:200000], encoding="utf-8")
    except OSError:
        pass


def clean_tip(t):
    t = re.sub(r"<[^>]+>", "", str(t))
    t = re.sub(r"\*\*|__|`", "", t)
    return re.sub(r"\s+", " ", t).strip(" -•*\t")


def extract_tips(obj, body="", limit=3):
    """Tips uit een OP.GG-antwoord (velden met 'tip'/'guide'/... in de naam, anders opsommingstekens)."""
    out = []

    def add(t):
        t = clean_tip(t)
        if 25 <= len(t) <= 320 and " " in t and not t.lower().startswith(("http", "{", "[")) and t not in out:
            out.append(t)

    if obj is not None:
        for path, v in _walk(obj):
            if len(out) >= limit:
                return out
            if not isinstance(v, str):
                continue
            if any(w in seg for seg in path for w in TIP_WORDS) and \
                    not any(x in seg for seg in path[-2:] for x in TIP_SKIP):
                add(v)
    if not out:
        for line in (body or "").splitlines():
            if len(out) >= limit:
                break
            if re.match(r"\s*(?:[-*•]|\d+[.)])\s+\S", line):
                add(line)
    return out


def extract_winrate(obj):
    """Winrate van de matchup (0..1) + aantal games, of (None, None)."""
    best = None
    for path, v in _walk(obj):
        if isinstance(v, bool) or not isinstance(v, (int, float)) or not path:
            continue
        if path[-1] not in WR_KEYS or any(x in seg for seg in path[:-1] for x in WR_SKIP):
            continue
        if best is None or len(path) < len(best[2]):
            best = (v, None, path)
    if best is None:
        return None, None
    v = best[0] / 100 if best[0] > 1 else best[0]
    if not 0.2 <= v <= 0.8:
        return None, None
    games = None
    for path, x in _walk(obj):
        if path[:-1] == best[2][:-1] and path[-1] in ("play", "games", "total_games", "count") \
                and isinstance(x, int) and not isinstance(x, bool):
            games = x
            break
    return round(v, 4), games


def own_record(pred):
    gs = [g for g in GAMEBOOK.games if pred(g)]
    w = sum(1 for g in gs if g.get("win"))
    return {"w": w, "l": len(gs) - w}


def fetch_matchup(my_info, my_cid, role, opp_info, opp_cid, tips=True):
    """OP.GG: winrate + tips voor jouw champion tegen je lane-tegenstander (6 uur bewaard)."""
    key = (my_cid, role, opp_cid, LANG)
    hit = MATCHUP_CACHE.get(key)
    if hit and time.time() - hit["t"] < (6 * 3600 if hit["src"] else 600):
        return hit
    res = {"t": time.time(), "wr": None, "games": None, "tips": [], "src": None}
    app = f"FritzAutopilot/{APP_VERSION}"
    try:
        OPGG.ensure()
        tools = OPGG.tools or {}
        if "lol_get_lane_matchup_guide" in tools:
            pairs = list(zip(champion_variants(my_info, my_cid)[:2], champion_variants(opp_info, opp_cid)[:2]))
            for me_n, opp_n in pairs:
                for lg in dict.fromkeys([opgg_lang(), "en_US"]):
                    ok, body = OPGG.call("lol_get_lane_matchup_guide",
                                         {"lang": lg, "position": OPGG_POS[role], "my_champion": me_n,
                                          "opponent_champion": opp_n, "client_app": app})
                    _diag(DIAG_MATCHUP, me_n, "vs", opp_n, OPGG_POS[role], lg, body)
                    obj = parse_any(body)
                    tips = extract_tips(obj, body)
                    wr, games = extract_winrate(obj)
                    if tips or wr is not None:
                        res.update(tips=tips, wr=wr, games=games, src="OP.GG")
                        break
                if res["src"]:
                    break
        if tips and not res["tips"] and "lol_list_champion_details" in tools:
            for lg in dict.fromkeys([opgg_lang(), "en_US"]):
                ok, body = OPGG.call("lol_list_champion_details",
                                     {"lang": lg, "champions": champion_variants(opp_info, opp_cid)[:1],
                                      "desired_output_fields": ["data.champions[].{enemy_tips[],name}"],
                                      "client_app": app})
                obj = parse_any(body)
                tips = []
                for path, v in _walk(obj):
                    t = clean_tip(v) if isinstance(v, str) and "enemy_tips" in path else ""
                    if len(t) > 15 and t not in tips:
                        tips.append(t)
                if tips:
                    res["tips"], res["src"] = tips[:3], res["src"] or "OP.GG"
                    break
    except Exception:
        pass
    MATCHUP_CACHE[key] = res
    return res


def cs_update_matchup(bot, creds, view):
    """Matchup-kaart: zodra jouw champion en je lane-tegenstander (redelijk zeker) bekend zijn."""
    me = next((p for p in view.get("mine") or [] if p.get("me")), None)
    if not me or not me.get("champ"):
        return
    my = me["champ"]
    if me.get("state") == "locked" and UI.s.get("my_champ") != my:
        UI.set(my_champ=my)                                    # voor het kleuraccent
    role = me.get("role")
    if not role:
        return
    opp = next((p for p in view.get("theirs") or [] if p.get("champ") and p.get("role") == role
                and (p.get("picked") or (p.get("role_prob") or 0) >= MATCHUP_MIN_PROB)), None)
    if opp is None:
        return
    oc = opp["champ"]
    key = (my, role, oc, LANG)
    if key == bot.matchup_key:
        if me.get("state") == "locked" and key not in bot.matchup_logged and bot.matchup_result:
            bot.matchup_logged.add(key)
            _log_matchup(bot.matchup_result)
        return
    bot.matchup_key, bot.matchup_result = key, None
    minfo, oinfo = champ_info(creds, my), champ_info(creds, oc)
    base = {"champ": my, "champ_name": champ_name(my, minfo.get("name")), "opp": oc,
            "opp_name": champ_name(oc, oinfo.get("name")), "role": role, "prob": opp.get("role_prob"),
            "type": tr(PROFILE_NL.get(classify(oinfo), "onbekend type")),
            "vs": own_record(lambda g: g.get("champ") == my and g.get("opp") == oc),
            "role_vs": own_record(lambda g: g.get("role") == role and g.get("opp") == oc),
            "champ_rec": own_record(lambda g: g.get("champ") == my and g.get("role") == role),
            "wr": None, "games": None, "tips": [], "src": None, "loading": True}
    UI.set(matchup=base)

    def run():
        res = fetch_matchup(minfo, my, role, oinfo, oc)
        if bot.matchup_key != key:
            return
        m = dict(base)
        m.update(wr=res["wr"], games=res["games"], tips=res["tips"], src=res["src"], loading=False)
        bot.matchup_result = m
        UI.set(matchup=m)

    threading.Thread(target=run, daemon=True).start()


def _log_matchup(m):
    parts = []
    if m.get("wr") is not None:
        parts.append(tr("OP.GG-winrate {p0:.1%}", p0=m["wr"]))
    rec = m.get("vs") or {}
    if rec.get("w", 0) + rec.get("l", 0):
        parts.append(tr("jij {p0}W {p1}L", p0=rec["w"], p1=rec["l"]))
    if m.get("tips"):
        parts.append(tr("{p0} tips in het Live-tabblad", p0=len(m["tips"])))
    if parts:
        log(tr("Matchup {p0} tegen {p1}: {p2}.", p0=m["champ_name"], p1=m["opp_name"], p2=" · ".join(parts)),
            cat="runes", kind="info", card="")


# ---- Game-inzicht: alle lanes, winkans, gank-plan (champ select) ------------------

INTEL_MIN_PROB = 0.50          # een tegenstander telt pas mee in de winkans als Fritz vrij zeker is van zijn rol
OVERVIEW_CACHE = LRU(60)
ENEMY_TIPS_CACHE = LRU(60)
ROLE_ORDER = ("TOP", "JUNGLE", "MIDDLE", "BOTTOM", "UTILITY")


def _rate(v):
    if isinstance(v, bool) or not isinstance(v, (int, float)):
        return None
    v = v / 100 if v > 1 else v
    return round(v, 4) if 0.2 <= v <= 0.8 else None


def opgg_overview(info, cid, role):
    """OP.GG voor één champion in één rol: winrate, tier en synergie met elke teamgenoot-rol (6 uur bewaard)."""
    key = (cid, role)
    hit = OVERVIEW_CACHE.get(key)
    if hit and time.time() - hit["t"] < (6 * 3600 if hit["ok"] else 600):
        return hit
    res = {"t": time.time(), "ok": False, "wr": None, "tier": None, "games": None, "syn": {}, "vs": {}, "core": []}
    try:
        OPGG.ensure()
        if "lol_get_champion_analysis" in (OPGG.tools or {}):
            fields = ["data.summary.average_stats.{win_rate,tier,play}", "data.core_items.{ids[],ids_names[]}",
                      "data.strong_counters[].{champion_id,champion_name,counter_win_rate,my_win_rate,play,win,win_rate}"]
            fields += [f"data.synergies.{p}[].{{synergy_champion_id,synergy_champion_name,win_rate,play}}"
                       for p in ("top", "jungle", "mid", "adc", "support") if p != OPGG_POS[role]]
            for name in champion_variants(info, cid)[:2]:
                ok, body = OPGG.call("lol_get_champion_analysis", {
                    "game_mode": "ranked", "champion": name, "position": OPGG_POS[role], "lang": "en_US",
                    "desired_output_fields": fields, "client_app": f"FritzAutopilot/{APP_VERSION}"})
                obj = parse_any(body)
                if not obj:
                    continue
                avg = _find_key(obj, "average_stats")
                if isinstance(avg, dict):
                    res["wr"] = _rate(avg.get("win_rate"))
                    res["tier"] = avg.get("tier") if isinstance(avg.get("tier"), int) else None
                    res["games"] = avg.get("play") if isinstance(avg.get("play"), int) else None
                syn = _find_key(obj, "synergies")
                if isinstance(syn, dict):
                    for p, lst in syn.items():
                        r = next((k for k, v in OPGG_POS.items() if v == p), None)
                        for e in lst if r and isinstance(lst, list) else []:
                            if not isinstance(e, dict):
                                continue
                            try:
                                sc = int(e.get("synergy_champion_id"))
                            except (TypeError, ValueError):
                                continue
                            w = _rate(e.get("win_rate"))
                            if w is not None:
                                res["syn"].setdefault(r, {})[sc] = w
                core = _find_key(obj, "core_items")
                core = core[0] if isinstance(core, list) and core else core
                ids = core.get("ids") if isinstance(core, dict) else None
                res["core"] = [int(i) for i in ids if isinstance(i, (int, float)) or str(i).isdigit()][:4] if isinstance(ids, list) else []
                lst = _find_key(obj, "strong_counters")
                for c in lst if isinstance(lst, list) else []:
                    if not isinstance(c, dict):
                        continue
                    try:
                        oc = int(c.get("champion_id"))
                    except (TypeError, ValueError):
                        continue
                    mw = _rate(c.get("my_win_rate"))
                    if mw is None and _rate(c.get("counter_win_rate")) is not None:
                        mw = round(1 - _rate(c.get("counter_win_rate")), 4)
                    if mw is not None:
                        res["vs"][oc] = mw
                res["ok"] = res["wr"] is not None or bool(res["syn"]) or bool(res["vs"]) or bool(res["core"])
                if res["ok"]:
                    break
    except Exception:
        pass
    OVERVIEW_CACHE[key] = res
    return res


def enemy_tips(info, cid):
    """Tips om tegen deze champion te spelen (Riot-tips via OP.GG, 6 uur bewaard)."""
    key = (cid, LANG)
    hit = ENEMY_TIPS_CACHE.get(key)
    if hit and time.time() - hit["t"] < (6 * 3600 if hit["tips"] else 600):
        return hit["tips"]
    tips = []
    try:
        OPGG.ensure()
        if "lol_list_champion_details" in (OPGG.tools or {}):
            for lg in dict.fromkeys([opgg_lang(), "en_US"]):
                ok, body = OPGG.call("lol_list_champion_details", {
                    "lang": lg, "champions": champion_variants(info, cid)[:1],
                    "desired_output_fields": ["data.champions[].{enemy_tips[],name}"],
                    "client_app": f"FritzAutopilot/{APP_VERSION}"})
                for path, v in _walk(parse_any(body)):
                    t = clean_tip(v) if isinstance(v, str) and "enemy_tips" in path else ""
                    if len(t) > 15 and t not in tips:
                        tips.append(t)
                if tips:
                    break
    except Exception:
        pass
    ENEMY_TIPS_CACHE[key] = {"t": time.time(), "tips": tips[:3]}
    return tips[:3]


def lane_state(wr):
    if wr is None:
        return None
    return "win" if wr >= 0.52 else "lose" if wr <= 0.48 else "even"


def predict_win(lanes, me, own, base, syn_parts):
    """Ruwe schatting van je winkans: lane-matchups + jouw ervaring + teamsynergie (tussen 30% en 70%)."""
    parts = []
    mine = next((l for l in lanes if l["me"]), None)
    if mine and mine.get("wr") is not None and (mine.get("prob") or 0) >= INTEL_MIN_PROB:
        parts.append({"k": "lane", "d": round(mine["wr"] - 0.5, 4)})
    elif base is not None:
        parts.append({"k": "champ", "d": round(base - 0.5, 4)})
    other = [l for l in lanes if not l["me"] and l.get("wr") is not None and (l.get("prob") or 0) >= INTEL_MIN_PROB]
    if other:
        parts.append({"k": "team", "d": round(sum(l["wr"] - 0.5 for l in other) * 0.8, 4), "n": len(other)})
    n = own["w"] + own["l"]
    if n >= 3:
        r = (own["w"] + 0.5 * 8) / (n + 8)                    # weinig games? dan telt het minder mee
        parts.append({"k": "own", "d": round((r - 0.5) * 0.5, 4), "n": n})
    if syn_parts:
        parts.append({"k": "syn", "d": round(sum(syn_parts) / len(syn_parts) * 0.5, 4)})
    if not parts:
        return None
    p = max(0.30, min(0.70, 0.5 + sum(x["d"] for x in parts)))
    known = sum(1 for l in lanes if l.get("wr") is not None and (l.get("prob") or 0) >= INTEL_MIN_PROB)
    conf = "hoog" if known >= 4 else "redelijk" if known >= 2 else "laag"
    return {"p": round(p, 3), "parts": parts, "conf": conf, "known": known}


def jungle_plan(lanes, me_lane):
    """Gank-plan voor junglers: winnende lanes eerst, verliezende lanes beschermen."""
    plan = []
    for r in ("TOP", "MIDDLE", "BOTTOM"):
        ls = [l for l in lanes if l["role"] in ((r,) if r != "BOTTOM" else ("BOTTOM", "UTILITY"))]
        known = [l for l in ls if l.get("wr") is not None]
        if not ls or not any(l.get("ally") for l in ls):
            continue
        wr = round(sum(l["wr"] for l in known) / len(known), 4) if known else None
        syn = [l["syn"] for l in ls if l.get("syn") is not None]
        syn = round(sum(syn) / len(syn), 4) if syn else None
        score = (wr - 0.5 if wr is not None else 0) + ((syn - 0.5) * 0.5 if syn is not None else 0)
        plan.append({"role": r, "wr": wr, "syn": syn, "state": lane_state(wr), "score": round(score, 4),
                     "allies": [l["ally"] for l in ls if l.get("ally")], "enemies": [l["enemy"] for l in ls if l.get("enemy")]})
    plan.sort(key=lambda x: -x["score"])
    for i, x in enumerate(plan):
        x["prio"] = i + 1
    duel = None
    if me_lane and me_lane.get("wr") is not None and me_lane.get("enemy"):
        duel = lane_state(me_lane["wr"])
    return {"lanes": plan, "duel": duel}


def cs_update_intel(bot, creds, view):
    """Game-inzicht: per lane wie tegen wie, de OP.GG-winrates, jouw winkans en (jungle) een gank-plan."""
    mine, theirs = view.get("mine") or [], view.get("theirs") or []
    me = next((p for p in mine if p.get("me")), None)
    if not me or not me.get("champ") or not me.get("role"):
        return
    allies = {p["role"]: p["champ"] for p in mine if p.get("role") and p.get("champ")}
    enemies = {}
    for p in theirs:
        if p.get("role") and p.get("champ"):
            enemies[p["role"]] = (p["champ"], p.get("role_prob") if p.get("role_prob") is not None else 1.0)
    key = (me["champ"], me["role"], tuple(sorted(allies.items())), tuple(sorted(enemies.items())), LANG)
    if key == bot.intel_key:
        return
    bot.intel_key = key
    my, role = me["champ"], me["role"]
    lanes = []
    for r in ROLE_ORDER:
        a, (e, pr) = allies.get(r), enemies.get(r, (None, None))
        lanes.append({"role": r, "me": r == role, "ally": a, "ally_name": champ_name(a) if a else "",
                      "enemy": e, "enemy_name": champ_name(e) if e else "", "prob": pr,
                      "wr": None, "games": None, "state": None, "syn": None})
    own = own_record(lambda g: g.get("champ") == my and g.get("role") == role)
    state = {"role": role, "champ": my, "champ_name": champ_name(my), "lanes": lanes, "own": own,
             "comp": None, "phases": [], "personal": [], "gank_notes": {},
             "base": None, "tier": None, "pred": None, "plan": None, "jg_tips": [], "enemy_jg": None,
             "loading": True}
    # Soepel bijwerken: wat al bekend was blijft staan tot de nieuwe gegevens er zijn (anders verdwijnen
    # Teams, gank-plan en winrates bij elke nieuwe pick even en komen ze opnieuw binnen)
    prev = bot.intel_prev
    if prev and prev.get("role") == role:
        for l in lanes:
            o = next((x for x in prev["lanes"] if x["role"] == l["role"]), None)
            if not o:
                continue
            if o.get("ally") == l["ally"] and o.get("enemy") == l["enemy"]:
                l.update(wr=o.get("wr"), games=o.get("games"), state=o.get("state"))
            if o.get("ally") == l["ally"]:
                l["syn"] = o.get("syn")
        for k in ("comp", "phases", "personal", "gank_notes", "base", "tier", "pred", "plan"):
            state[k] = prev.get(k) if prev.get("champ") == my or k in ("comp", "plan", "gank_notes") else state[k]
        if prev.get("enemy_jg") and enemies.get("JUNGLE") and prev["enemy_jg"]["champ"] == enemies["JUNGLE"][0]:
            state["jg_tips"] = prev.get("jg_tips") or []
    bot.intel_prev = state
    if role != "JUNGLE" and enemies.get("JUNGLE"):
        ec = enemies["JUNGLE"][0]
        state["enemy_jg"] = {"champ": ec, "name": champ_name(ec)}
    UI.set(intel=json.loads(json.dumps(state)))

    def publish(done=False):
        if bot.intel_key != key:
            return False
        syn_parts = [l["syn"] - (state["base"] or 0.5) for l in lanes if not l["me"] and l.get("syn") is not None]
        state["pred"] = predict_win(lanes, me, own, state["base"], syn_parts)
        if role == "JUNGLE":
            state["plan"] = jungle_plan(lanes, next((l for l in lanes if l["me"]), None))
            for x in state["plan"]["lanes"]:
                x["notes"] = (state.get("gank_notes") or {}).get(x["role"], [])
        state["loading"] = not done
        UI.set(intel=json.loads(json.dumps(state)))
        return True

    def run():
        minfo = champ_info(creds, my)
        ov = opgg_overview(minfo, my, role)
        state["base"], state["tier"] = ov["wr"], ov["tier"]
        for l in lanes:
            if not l["me"] and l["ally"]:
                l["syn"] = (ov["syn"].get(l["role"]) or {}).get(l["ally"])
        if not publish():
            return
        # eerst je eigen lane, dan de rest
        for l in sorted(lanes, key=lambda x: not x["me"]):
            if not (l["ally"] and l["enemy"]):
                continue
            ainfo, einfo = champ_info(creds, l["ally"]), champ_info(creds, l["enemy"])
            m = fetch_matchup(ainfo, l["ally"], l["role"], einfo, l["enemy"], tips=l["me"])
            wr, games = m.get("wr"), m.get("games")
            if wr is None and l["me"]:
                wr = ov["vs"].get(l["enemy"])
            l.update(wr=wr, games=games, state=lane_state(wr))
            if not publish():
                return
        if state.get("enemy_jg"):
            ec = state["enemy_jg"]["champ"]
            state["jg_tips"] = enemy_tips(champ_info(creds, ec), ec)
        publish(done=True)
        cs_extend_intel(bot, creds, key, state, lanes, publish)

    threading.Thread(target=run, daemon=True).start()


# ---- Champion-kennis: abilities, CC, mobiliteit, schaling --------------------------
# Voor de hovercards, de teamsamenstelling, gank-tips en de lane-tips per fase. Basis komt uit je
# eigen client (abilities + cooldowns), aangevuld met OP.GG (tips en core items).
CC_PATTERNS = [("knock-up", r"knock(?:s|ed|ing)?\s+(?:\w+\s+){0,2}up\b|airborne|into the air"), ("stun", r"\bstun"),
               ("root", r"\broot|\bsnare|immobiliz"), ("charm", r"\bcharm"), ("fear", r"\bfear|\bflee|terrif"),
               ("taunt", r"\btaunt"), ("suppress", r"suppress"), ("silence", r"\bsilenc"), ("sleep", r"\bsleep|drows"),
               ("knockback", r"knock(?:s|ed|ing)?\s+(?:\w+\s+){0,2}back|knockback"),
               ("pull", r"\b(?:pull|drag)(?:s|ing|ged)?\s+(?:an?\s+|the\s+|all\s+)?(?:enem|them|target|champion|units|him|her\b)"),
               ("slow", r"\bslow"), ("polymorph", r"polymorph"), ("blind", r"\bblind"), ("grounded", r"\bground")]
HARD_CC = ("knock-up", "stun", "root", "charm", "fear", "taunt", "suppress", "sleep", "knockback", "pull", "polymorph")
MOBILITY_RE = re.compile(r"\bdash|\bblink|\bleap|\blunge|\bjumps?\b|teleport|charges? (?:forward|toward|to)|"
                         r"surges? forward|\bvault|\bdives?\b|swaps? places|untargetable", re.I)
# Welke abilities een dash, sprong, blink of teleport zijn. De beschrijvingen zijn daar te wisselend voor
# (Galio's E 'charges' bijvoorbeeld), dus voor bekende champions een vaste lijst; nieuwe champions via de tekst.
MOBILITY_KEYS = {
    "aatrox": "E", "ahri": "R", "akali": "ER", "akshan": "E", "alistar": "W", "ambessa": "ER", "amumu": "Q",
    "anivia": "", "annie": "", "aphelios": "", "ashe": "", "aurelionsol": "W", "aurora": "WR", "azir": "E", "bard": "E",
    "belveth": "Q", "blitzcrank": "", "brand": "", "braum": "W", "briar": "WR", "caitlyn": "E", "camille": "ER",
    "cassiopeia": "", "chogath": "", "corki": "W", "darius": "R", "diana": "E", "drmundo": "", "draven": "",
    "ekko": "ER", "elise": "E", "evelynn": "ER", "ezreal": "E", "fiddlesticks": "R", "fiora": "Q", "fizz": "QE",
    "galio": "ER", "gangplank": "", "garen": "", "gnar": "E", "gragas": "E", "graves": "E", "gwen": "E", "hecarim": "R",
    "heimerdinger": "", "hwei": "", "illaoi": "", "irelia": "Q", "ivern": "Q", "janna": "", "jarvaniv": "QR", "jax": "Q",
    "jayce": "Q", "jhin": "", "jinx": "", "ksante": "WER", "kaisa": "R", "kalista": "", "karma": "", "karthus": "",
    "kassadin": "R", "katarina": "E", "kayle": "", "kayn": "QR", "kennen": "", "khazix": "E", "kindred": "Q", "kled": "E",
    "kogmaw": "", "leblanc": "W", "leesin": "QW", "leona": "E", "lillia": "", "lissandra": "E", "lucian": "E", "lulu": "",
    "lux": "", "malphite": "R", "malzahar": "", "maokai": "W", "masteryi": "Q", "mel": "", "milio": "", "missfortune": "",
    "monkeyking": "WE", "wukong": "WE", "mordekaiser": "", "morgana": "", "naafiri": "E", "nami": "", "nasus": "",
    "nautilus": "Q", "neeko": "R", "nidalee": "W", "nilah": "E", "nocturne": "R", "nunu": "", "nunuwillump": "", "olaf": "",
    "orianna": "", "ornn": "E", "pantheon": "WR", "poppy": "E", "pyke": "ER", "qiyana": "WE", "quinn": "E", "rakan": "WE",
    "rammus": "", "reksai": "ER", "rell": "W", "renata": "", "renataglasc": "", "renekton": "E", "rengar": "R",
    "riven": "QE", "rumble": "", "ryze": "R", "samira": "E", "sejuani": "Q", "senna": "", "seraphine": "", "sett": "R",
    "shaco": "Q", "shen": "ER", "shyvana": "R", "singed": "", "sion": "R", "sivir": "", "skarner": "E", "smolder": "E",
    "sona": "", "soraka": "", "swain": "", "sylas": "E", "syndra": "", "tahmkench": "W", "taliyah": "R", "talon": "QE",
    "taric": "", "teemo": "", "thresh": "", "tristana": "W", "trundle": "", "tryndamere": "E", "twistedfate": "R",
    "twitch": "", "udyr": "", "urgot": "E", "varus": "", "vayne": "Q", "veigar": "", "velkoz": "", "vex": "R", "vi": "QR",
    "viego": "WR", "viktor": "", "vladimir": "", "volibear": "R", "warwick": "QR", "xayah": "R", "xerath": "",
    "xinzhao": "E", "yasuo": "ER", "yone": "QER", "yorick": "", "yuumi": "", "zac": "E", "zed": "WR", "zeri": "E",
    "ziggs": "W", "zilean": "", "zoe": "R", "zyra": "",
}
# Champions die via hun passive kunnen dashen/springen (staat niet bij Q/W/E/R)
PASSIVE_MOBILITY = {"kalista", "rengar"}
# Ults waarmee een champion van ver een gevecht in komt (helpen in een andere lane)
ROAM_ULTS = {"galio", "shen", "pantheon", "nocturne", "twistedfate", "ryze", "taliyah", "bard", "rell"}


def mobility_keys(alias, name):
    """Vaste lijst voor bekende champions; None = onbekend (dan beslist de beschrijving)."""
    for k in (norm_name(alias), norm_name(name)):
        if k in MOBILITY_KEYS:
            return MOBILITY_KEYS[k]
    return None


HEAL_RE = re.compile(r"\bheal|restor\w* (?:\w+ )?health|lifesteal|omnivamp|drain", re.I)
SCALE_LATE = {"Kayle", "Kassadin", "Vayne", "Veigar", "Nasus", "Senna", "KogMaw", "Jinx", "Azir", "Viktor", "Ryze",
              "Cassiopeia", "Kindred", "MasterYi", "Jax", "Smolder", "Aphelios", "Twitch", "Vladimir", "AurelionSol",
              "Gangplank", "Gwen", "Kaisa", "Zeri", "Sion", "ChoGath", "Ornn", "Karthus", "Anivia", "Fiora", "Yasuo",
              "Yone", "Hwei", "Mel", "Belveth", "Sivir", "Swain", "Malphite", "Seraphine"}
SCALE_EARLY = {"Renekton", "Pantheon", "LeeSin", "Elise", "Draven", "Lucian", "Darius", "Olaf", "XinZhao", "JarvanIV",
               "Rengar", "Nidalee", "Kalista", "Leblanc", "Talon", "Qiyana", "Riven", "Kled", "Graves", "Shaco",
               "RekSai", "Udyr", "Volibear", "Trundle", "Samira", "Leona", "Blitzcrank", "Pyke", "Taliyah", "Lillia",
               "Naafiri", "Briar", "Wukong", "MonkeyKing", "Sett", "Irelia", "Caitlyn", "Tristana", "Zed", "Ekko"}
CLASS_CURVE = {"marksman": (0.5, 0.75, 0.95), "mage": (0.6, 0.8, 0.85), "assassin": (0.8, 0.85, 0.6),
               "fighter": (0.75, 0.85, 0.7), "tank": (0.6, 0.85, 0.8), "support": (0.7, 0.75, 0.7)}
DETAILS_CACHE = LRU(200)
_OV_BUSY = set()
KIT_CACHE = LRU(200)
ITEM_DB = {"t": 0.0, "items": {}}


def _clean_text(t):
    t = re.sub(r"<br\s*/?>", " ", str(t or ""))
    return clean_tip(re.sub(r"\{\{[^}]*\}\}", "", t))


def cc_of(text):
    low = str(text or "").lower()
    return [name for name, rx in CC_PATTERNS if re.search(rx, low)]


def champ_details_batch(creds, cids):
    """OP.GG: tips + abilities voor maximaal 10 champions in één aanroep (6 uur bewaard)."""
    out, todo = {}, []
    for c in cids:
        hit = DETAILS_CACHE.get((c, LANG))
        if hit and time.time() - hit["t"] < (6 * 3600 if hit["ok"] else 600):
            out[c] = hit
        elif c:
            todo.append(c)
    if not todo:
        return out
    infos = {c: champ_info(creds, c) for c in todo}
    names = {c: (champion_variants(infos[c], c) or [""])[0] for c in todo}
    found = {}
    try:
        OPGG.ensure()
        if "lol_list_champion_details" in (OPGG.tools or {}):
            for lg in dict.fromkeys([opgg_lang(), "en_US"]):
                ok, body = OPGG.call("lol_list_champion_details", {
                    "lang": lg, "champions": [n for n in names.values() if n][:10],
                    "desired_output_fields": ["data.champions[].{ally_tips[],enemy_tips[],key,name,tags[]}",
                                              "data.champions[].spells[].{cooldown_burn[],description,name}",
                                              "data.champions[].passive.{description,name}"],
                    "client_app": f"FritzAutopilot/{APP_VERSION}"})
                lst = _find_key(parse_any(body), "champions")
                for ch in lst if isinstance(lst, list) else []:
                    if not isinstance(ch, dict):
                        continue
                    cid = None
                    try:
                        cid = int(ch.get("key"))
                    except (TypeError, ValueError):
                        nn = norm_name(ch.get("name"))
                        cid = next((c for c, n in names.items() if norm_name(n) == nn
                                    or norm_name(infos[c].get("name")) == nn), None)
                    if cid not in infos:
                        continue
                    tips = lambda k: [t for t in (_clean_text(x) for x in ch.get(k) or [] if isinstance(x, str)) if len(t) > 15][:4]
                    sp = [s for s in ch.get("spells") or [] if isinstance(s, dict)]
                    found[cid] = {"ally_tips": tips("ally_tips"), "enemy_tips": tips("enemy_tips"),
                                  "spells": [{"name": _clean_text(s.get("name")), "desc": _clean_text(s.get("description")),
                                              "cd": s.get("cooldown_burn")} for s in sp],
                                  "passive": ch.get("passive") if isinstance(ch.get("passive"), dict) else None}
                if found:
                    break
    except Exception:
        pass
    for c in todo:
        rec = dict(found.get(c) or {"ally_tips": [], "enemy_tips": [], "spells": [], "passive": None},
                   t=time.time(), ok=c in found)
        DETAILS_CACHE[(c, LANG)] = rec
        out[c] = rec
    return out


def item_db(creds):
    """Itemnamen, prijzen en icoontjes uit je client (1 uur bewaard)."""
    if ITEM_DB["items"] and time.time() - ITEM_DB["t"] < 3600:
        return ITEM_DB["items"]
    items = {}
    try:
        st, data = lcu_request(creds, "GET", "/lol-game-data/assets/v1/items.json")
        for it in data if st == 200 and isinstance(data, list) else []:
            if isinstance(it, dict) and isinstance(it.get("id"), int):
                desc = str(it.get("description") or "").lower()
                items[it["id"]] = {"name": it.get("name") or "", "price": it.get("priceTotal") or 0,
                                   "icon": it.get("iconPath") or "",
                                   "cats": [str(c) for c in it.get("categories") or [] if isinstance(c, str)],
                                   "from": [int(c) for c in it.get("from") or [] if str(c).isdigit()],
                                   "gw": "grievous" in desc or "zware wonden" in desc or "wonden" in desc and "genezing" in desc}
    except Exception:
        pass
    if items:
        ITEM_DB.update(t=time.time(), items=items)
    return items


def item_view(creds, iid):
    it = item_db(creds).get(iid) or {}
    icon = it.get("icon") or ""
    return {"id": iid, "name": it.get("name") or str(iid), "price": it.get("price") or 0,
            "icon": "/asset?p=" + quote(icon) if str(icon).startswith(LCU_ASSETS) else ""}


def champ_kit(creds, cid, role=None, details=None):
    """Alles wat Fritz over één champion weet, voor hovercards en analyses."""
    key = (cid, role, LANG)
    hit = KIT_CACHE.get(key)
    if hit and time.time() - hit["t"] < 1800 and (details is None or hit.get("det_ok")):
        return hit
    info = champ_info(creds, cid)
    det = (details or {}).get(cid) or DETAILS_CACHE.get((cid, LANG)) or {}
    alias = (CHAMP_SUMMARY.get(cid) or {}).get("alias") or info.get("alias") or ""
    roles = [str(r).lower() for r in info.get("roles") or []]
    dmg = dmg_type(info)
    spells, cc, mob, texts = [], set(), [], []
    lcu_sp = {str(s.get("spellKey") or "").upper(): s for s in info.get("spells") or [] if isinstance(s, dict)}
    known_mob = mobility_keys(alias, info.get("name"))
    op_sp = det.get("spells") or []
    for i, k in enumerate("QWER"):
        ls, os_ = lcu_sp.get(k) or {}, (op_sp[i] if i < len(op_sp) else {})
        name = ls.get("name") or os_.get("name") or k
        desc = _clean_text(ls.get("description") or ls.get("dynamicDescription") or "")
        en_desc = os_.get("desc") or desc                    # OP.GG (Engels) voor de herkenning van CC/dashes
        cds = ls.get("cooldownCoefficients") or []
        if not cds and os_.get("cd"):
            raw = os_["cd"] if isinstance(os_["cd"], list) else str(os_["cd"]).split("/")
            cds = [float(x) for x in raw if re.fullmatch(r"\d+(?:\.\d+)?", str(x).strip())]
        cds = [round(float(x), 1) for x in cds if isinstance(x, (int, float)) and x > 0][:5 if k != "R" else 3]
        s_cc = [c for c in cc_of(en_desc + " " + desc)]
        s_mob = (k in known_mob) if known_mob is not None else bool(MOBILITY_RE.search(en_desc + " " + desc))
        cc.update(s_cc)
        if s_mob:
            mob.append(k)
        texts.append(en_desc + " " + desc)
        spells.append({"key": k, "name": _clean_text(name), "cd": cds, "cc": s_cc, "mob": s_mob,
                       "desc": (desc or en_desc)[:260], "en": (en_desc + " " + desc).lower()[:900]})
    pas = info.get("passive") or {}
    texts.append(str(pas.get("description") or "") + " " + str((det.get("passive") or {}).get("description") or ""))
    cls = next((r for r in roles if r in CLASS_CURVE), "fighter")
    curve = (1.0, 0.75, 0.45) if alias in SCALE_EARLY else (0.45, 0.75, 1.0) if alias in SCALE_LATE else CLASS_CURVE[cls]
    ov = opgg_overview(info, cid, role) if role else {}
    kit = {"t": time.time(), "det_ok": bool(det.get("ok")), "id": cid, "name": champ_name(cid, info.get("name")),
           "title": info.get("title") or "", "alias": alias, "roles": roles, "cls": cls, "dmg": dmg,
           "spells": spells, "passive": {"name": _clean_text(pas.get("name")), "desc": _clean_text(pas.get("description"))[:260]},
           "cc": [c for c, _ in CC_PATTERNS if c in cc], "hard_cc": [c for c in HARD_CC if c in cc], "mob": mob,
           "heal": bool(HEAL_RE.search(" ".join(texts))), "curve": curve,
           "pmob": norm_name(alias) in PASSIVE_MOBILITY or norm_name(info.get("name")) in PASSIVE_MOBILITY,
           "roam": norm_name(alias) in ROAM_ULTS or norm_name(info.get("name")) in ROAM_ULTS,
           "ally_tips": det.get("ally_tips") or [], "enemy_tips": det.get("enemy_tips") or [],
           "core": (ov or {}).get("core") or [], "wr": (ov or {}).get("wr"), "tier": (ov or {}).get("tier")}
    KIT_CACHE[key] = kit
    return kit


def kit_fast(creds, cid, role):
    """Kit zonder op OP.GG te wachten: de versie uit champ select als die er is, anders alleen uit de client."""
    hit = KIT_CACHE.get((cid, role, LANG))
    if hit:
        return hit
    return champ_kit(creds, cid, None)


def kit_card(creds, cid, role, side):
    """Inhoud van een hovercard (voor het dashboard)."""
    det = champ_details_batch(creds, [cid])
    if not role:
        role = ROLE_MEMORY.get(cid) or next(iter(sorted((role_probs(cid, champ_info(creds, cid)) or {}).items(),
                                                        key=lambda x: -x[1])), (None,))[0]
    k = champ_kit(creds, cid, role, det)
    tips = k["enemy_tips"] if side == "enemy" else k["ally_tips"]
    rec = own_record(lambda g: g.get("opp") == cid) if side == "enemy" else own_record(lambda g: g.get("champ") == cid)
    core = [item_view(creds, i) for i in (k["core"] or [])[:3]]
    return {"id": cid, "name": k["name"], "title": k["title"], "role": role, "side": side, "dmg": k["dmg"],
            "cls": k["cls"], "spells": k["spells"], "passive": k["passive"], "cc": k["hard_cc"] or k["cc"][:3],
            "mob": k["mob"] + (["P"] if k.get("pmob") else []), "heal": k["heal"], "tips": tips[:3], "core": core, "wr": k["wr"], "rec": rec,
            "curve": k["curve"]}


# ---- Teamsamenstelling en item-advies ------------------------------------------------

def team_comp(kits):
    n = max(1, len(kits))
    ad = sum(1 if k["dmg"] == "phys" else 0.5 if k["dmg"] == "mixed" else 0 for k in kits)
    ap = sum(1 if k["dmg"] == "magic" else 0.5 if k["dmg"] == "mixed" else 0 for k in kits)
    tot = max(ad + ap, 0.01)
    curve = [round(sum(k["curve"][i] for k in kits) / n, 3) for i in range(3)] if kits else [0, 0, 0]
    return {"n": len(kits), "ad": round(ad / tot, 3), "ap": round(ap / tot, 3),
            "front": round(sum(1 if k["cls"] == "tank" else 0.5 if k["cls"] == "fighter" else 0 for k in kits), 1),
            "cc": sum(min(3, len(k["hard_cc"])) for k in kits),
            "heal": sum(1 for k in kits if k["heal"]),
            "assassins": sum(1 for k in kits if k["cls"] == "assassin"), "curve": curve}


def item_advice(me, enemy):
    """Korte item-tips tegen de vijandelijke teamsamenstelling."""
    out = []
    if not me or not enemy or enemy["n"] < 3:
        return out
    if enemy["ad"] >= 0.7:
        out.append(tr("De vijand doet vooral AD-schade ({p0}%): armor loont, bijvoorbeeld Plated Steelcaps.",
                      p0=round(enemy["ad"] * 100)))
    elif enemy["ap"] >= 0.7:
        out.append(tr("De vijand doet vooral magic damage ({p0}%): magic resist loont, bijvoorbeeld Mercury's Treads.",
                      p0=round(enemy["ap"] * 100)))
    if enemy["heal"] >= 2:
        item = "Bramble Vest" if me["cls"] == "tank" else "Oblivion Orb" if me["dmg"] == "magic" else "Executioner's Calling"
        out.append(tr("{p0} champions met healing: koop op tijd anti-heal ({p1}).", p0=enemy["heal"], p1=item))
    if enemy["cc"] >= 8:
        out.append(tr("Veel crowd control bij de vijand: Mercury's Treads of Cleanse helpen je om niet vast te staan."))
    if enemy["front"] >= 2.5 and me["cls"] not in ("tank", "support"):
        item = "Void Staff" if me["dmg"] == "magic" else "Lord Dominik's Regards / Black Cleaver"
        out.append(tr("Veel frontline bij de vijand: {p0} helpt je door hun tanks heen.", p0=item))
    if enemy["assassins"] >= 2 and me["cls"] in ("mage", "marksman"):
        out.append(tr("Twee assassins in het andere team: speel veilig en denk aan Zhonya's of Guardian Angel."))
    return out[:3]


def curve_word(c):
    i = max(range(3), key=lambda x: c[x]) if c else 1
    return ("vroeg", "midden", "laat")[i]


# ---- Tips per fase, gank-tips en persoonlijke tips -----------------------------------

# Wat een ult doet, herkend aan de beschrijving (Engels van OP.GG + die uit je client)
ULT_KINDS = [
    ("global", r"\bglobal|anywhere on the map|all enemy champions|every enemy champion|across the map|to any (?:allied|location)|"
               r"teleports? to (?:an? )?(?:allied|target)"),
    ("revive", r"cannot die|can't die|unable to die|cannot be reduced below|revive|resurrect|zombie|stasis|invulnerab"),
    ("execute", r"missing health|execut|lethal|below \d+% (?:maximum )?health|kills? (?:the )?target if"),
    ("stealth", r"invisib|camouflag|\bstealth"),
    ("untarget", r"untargetable"),
    ("aoe", r"\barea\b|nearby enem|all enem|multiple enem|enemies (?:in|within|around|hit)|in a (?:line|cone|circle|zone|radius)|"
            r"surrounding|each enemy|shockwave|barrage|storm|explod"),
    ("heal", r"\bheal|restor\w* (?:\w+ )?health|lifesteal|omnivamp"),
    ("shield", r"\bshield"),
]
CC_VERB = {"knock-up": "in de lucht gooien", "stun": "stunnen", "root": "vastzetten", "charm": "charmen",
           "fear": "laten vluchten", "taunt": "tauntten", "suppress": "uitschakelen", "sleep": "in slaap brengen",
           "knockback": "wegduwen", "pull": "naar zich toe trekken", "polymorph": "veranderen in een beestje"}


def ult_kinds(r):
    txt = r.get("en") or str(r.get("desc") or "").lower()
    return [k for k, rx in ULT_KINDS if re.search(rx, txt)]


def ult_tip(kit):
    """Eén heldere zin over de ult van je tegenstander: wat hij doet en wat jij daarmee moet."""
    r = next((x for x in kit["spells"] if x["key"] == "R"), None)
    if not r:
        return None
    n = kit["name"]
    kinds = ult_kinds(r)
    hard = [c for c in r["cc"] if c in HARD_CC]
    if kit.get("roam"):
        txt = tr("Vanaf level 6 kan {p0} met de ult (R) van ver een gevecht in komen om een teamgenoot te helpen. "
                 "Is {p0} uit beeld, reken dan op een extra tegenstander bij een gank of dive.", p0=n)
    elif "global" in kinds and r["mob"]:
        txt = tr("Vanaf level 6 kan {p0} met de ult (R) overal op de map opduiken. Kijk vaak naar de minimap: is {p0} uit beeld, "
                 "push dan niet te ver door.", p0=n)
    elif "global" in kinds:
        txt = tr("Vanaf level 6 raakt de ult (R) van {p0} je overal op de map. Met weinig health ben je nooit helemaal veilig: "
                 "ga op tijd terug naar de base.", p0=n)
    elif r["mob"] and hard:
        txt = tr("Vanaf level 6 kan {p0} met de ult (R) op je afspringen en je {p1}. Sta niet alleen te ver naar voren "
                 "en hou je Flash klaar als die ult er is.", p0=n, p1=CC_VERB.get(hard[0], hard[0]))
    elif hard and "aoe" in kinds:
        txt = tr("Vanaf level 6 kan {p0} met de ult (R) meerdere mensen tegelijk {p1}. Ga in teamfights niet dicht bij "
                 "elkaar staan.", p0=n, p1=CC_VERB.get(hard[0], hard[0]))
    elif r["mob"] and "untarget" in kinds:
        txt = tr("Vanaf level 6 kan {p0} met de ult (R) onaantastbaar verspringen: wat je op dat moment gooit, mist. "
                 "Bewaar je belangrijkste spell tot de ult voorbij is.", p0=n)
    elif "revive" in kinds:
        txt = tr("Vanaf level 6 kan {p0} met de ult (R) een tijd niet doodgaan. Gebruik je zwaarste spells pas als dat "
                 "voorbij is, of loop even weg.", p0=n)
    elif "execute" in kinds:
        txt = tr("Vanaf level 6 doet de ult (R) van {p0} meer schade naarmate je minder health hebt. Met weinig levens: "
                 "uit de buurt blijven.", p0=n)
    elif "stealth" in kinds:
        txt = tr("Vanaf level 6 kan {p0} met de ult (R) onzichtbaar worden. Een Control Ward of Oracle Lens helpt je om "
                 "{p0} te zien.", p0=n)
    elif r["mob"]:
        txt = tr("Vanaf level 6 kan {p0} met de ult (R) snel een gevecht in of uit springen. Ga pas all-in als die "
                 "ult op cooldown is.", p0=n)
    elif hard:
        txt = tr("Vanaf level 6 kan {p0} je met de ult (R) {p1}. Ga niet alleen vechten als die ult klaar staat.",
                 p0=n, p1=CC_VERB.get(hard[0], hard[0]))
    elif "aoe" in kinds:
        txt = tr("Vanaf level 6 doet {p0} met de ult (R) in één keer veel schade in een gebied. Sta in teamfights niet "
                 "op een kluitje.", p0=n)
    elif "heal" in kinds:
        txt = tr("Vanaf level 6 healt {p0} veel met de ult (R). Koop op tijd anti-heal en maak het gevecht snel af.", p0=n)
    elif "untarget" in kinds:
        txt = tr("Vanaf level 6 kan {p0} met de ult (R) even niet geraakt worden. Bewaar je belangrijkste spell tot "
                 "{p0} weer zichtbaar is.", p0=n)
    else:
        txt = tr("Vanaf level 6 wordt {p0} sterker door de ult (R). Speel voorzichtiger zodra {p0} level 6 is.", p0=n)
    return txt


def phase_tips(creds, me_kit, opp_kit, matchup_tips):
    out = []
    for t in (matchup_tips or [])[:2]:
        out.append({"phase": "1-5", "text": t})
    if opp_kit:
        txt = ult_tip(opp_kit)
        if txt:
            out.append({"phase": "6", "text": txt})
        if opp_kit["core"]:
            it = item_view(creds, opp_kit["core"][0])
            if opp_kit["cls"] in ("tank", "support"):
                txt = tr("Zodra {p0} {p1} heeft, is {p0} een stuk lastiger neer te krijgen: trade liever daarvoor.",
                         p0=opp_kit["name"], p1=it["name"])
            else:
                txt = tr("Zodra {p0} {p1} heeft, doet {p0} merkbaar meer schade: trade daarna voorzichtiger.",
                         p0=opp_kit["name"], p1=it["name"])
            if me_kit and me_kit["core"]:
                txt += " " + tr("Jouw eerste sterke moment is {p0}.", p0=item_view(creds, me_kit["core"][0])["name"])
            out.append({"phase": "item", "text": txt})
    return out


def gank_notes(ally_kits, enemy_kits):
    notes = []
    for k in enemy_kits:
        mob = [s for s in k["spells"] if s["mob"] and s["key"] != "R"]
        ult = any(s["mob"] and s["key"] == "R" for s in k["spells"])
        if k.get("pmob"):
            notes.append(tr("{p0} kan via de passive wegspringen: zorg dat je CC klaar hebt voor je instapt.", p0=k["name"]))
        elif mob:
            keys = "/".join(x["key"] for x in mob)
            notes.append(tr("{p0} kan wegkomen met de {p1} (dash): gank vlak nadat die gebruikt is.", p0=k["name"], p1=keys))
        elif ult:
            notes.append(tr("{p0} heeft buiten de ult (R) geen dash: gank voor level 6, of als Flash weg is.",
                            p0=k["name"]))
        else:
            notes.append(tr("{p0} heeft geen dash, alleen Flash: gank als Flash op cooldown is, dan komt {p0} niet meer weg.",
                            p0=k["name"]))
    for k in ally_kits:
        if k["hard_cc"]:
            notes.append(tr("{p0} kan iemand {p1}: gank samen, dan zit je doelwit vast.", p0=k["name"],
                            p1=CC_VERB.get(k["hard_cc"][0], k["hard_cc"][0])))
    return notes[:3]


def personal_tips(creds, champ, role):
    """Lessen uit je eigen games met deze champion."""
    gs = [g for g in GAMEBOOK.games if g.get("champ") == champ and (not role or g.get("role") == role)]
    out = []
    if len(gs) < 5:
        return out
    name = champ_name(champ)
    wr_all = sum(1 for g in gs if g.get("win")) / len(gs)
    by = {}
    for g in gs:
        if g.get("opp"):
            by.setdefault(classify(champ_info(creds, g["opp"])), []).append(g)
    for cls, lst in sorted(by.items(), key=lambda x: -len(x[1])):
        if len(lst) >= 4 and cls != "default":
            w = sum(1 for g in lst if g.get("win"))
            if abs(w / len(lst) - wr_all) >= 0.15:
                out.append(tr("Met {p0} win je {p1} van de {p2} games tegen een {p3} (normaal {p4}%).", p0=name, p1=w,
                              p2=len(lst), p3=tr(PROFILE_NL.get(cls, cls)), p4=round(wr_all * 100)))
                break
    wins, losses = [g for g in gs if g.get("win")], [g for g in gs if not g.get("win")]
    if len(wins) >= 3 and len(losses) >= 3:
        dw = sum(g.get("d", 0) for g in wins) / len(wins)
        dl = sum(g.get("d", 0) for g in losses) / len(losses)
        if dl - dw >= 2:
            out.append(tr("In je gewonnen games met {p0} sterf je gemiddeld {p1:.1f}x, in verloren games {p2:.1f}x: minder sterven is hier de sleutel.",
                          p0=name, p1=dw, p2=dl))
        rw = [r["cs_min"] for r in (game_rates(g) for g in wins) if r]
        rl = [r["cs_min"] for r in (game_rates(g) for g in losses) if r]
        if len(rw) >= 3 and len(rl) >= 3 and sum(rw) / len(rw) - sum(rl) / len(rl) >= 0.8:
            out.append(tr("Je wint vooral als je farmt: {p0:.1f} CS/min in je wins tegen {p1:.1f} in je losses.",
                          p0=sum(rw) / len(rw), p1=sum(rl) / len(rl)))
    return out[:3]


def cs_extend_intel(bot, creds, key, state, lanes, publish):
    """Tweede ronde voor het game-inzicht: abilities, teamsamenstelling, tips per fase, persoonlijke tips."""
    ids = [l["ally"] for l in lanes if l["ally"]] + [l["enemy"] for l in lanes if l["enemy"]]
    det = champ_details_batch(creds, ids)
    if bot.intel_key != key:
        return
    kit = {}
    for l in lanes:
        if l["ally"]:
            kit[("a", l["role"])] = champ_kit(creds, l["ally"], l["role"], det)
        if l["enemy"]:
            kit[("e", l["role"])] = champ_kit(creds, l["enemy"], l["role"], det)
    allies = [v for (s, _), v in kit.items() if s == "a"]
    enemies = [v for (s, _), v in kit.items() if s == "e"]
    mine, theirs = team_comp(allies), team_comp(enemies)
    role = state["role"]
    me_kit, opp_kit = kit.get(("a", role)), kit.get(("e", role))
    state["comp"] = {"mine": mine, "theirs": theirs, "advice": item_advice(me_kit, theirs),
                     "curve_mine": curve_word(mine["curve"]), "curve_theirs": curve_word(theirs["curve"])}
    m = bot.matchup_result or {}
    state["phases"] = phase_tips(creds, me_kit, opp_kit, m.get("tips")) if role != "JUNGLE" else []
    state["personal"] = personal_tips(creds, state["champ"], role)
    if role == "JUNGLE":
        state["gank_notes"] = {}
        for r0 in ("TOP", "MIDDLE", "BOTTOM"):
            rs = (r0,) if r0 != "BOTTOM" else ("BOTTOM", "UTILITY")
            state["gank_notes"][r0] = gank_notes([kit[("a", r)] for r in rs if ("a", r) in kit],
                                                 [kit[("e", r)] for r in rs if ("e", r) in kit])
    state["kits_ok"] = True
    try:
        jplan = jungle_plan(lanes, next((l for l in lanes if l["me"]), None)) if role == "JUNGLE" else None
        state["gameplan"] = game_plan(creds, kit, mine, theirs, lanes, role, bot.matchup_result or {}, jplan,
                                      state.get("personal") or [], state.get("jg_tips") or [])
    except Exception:
        state["gameplan"] = []
    publish(done=True)


# ---- Gameplan: wat de draft betekent (vooraf bepaald, geen live-aanwijzingen) ----------------------
# Riot staat geen meldingen toe die tijdens de game op basis van de actuele situatie zeggen wat je moet doen
# (of 'X is level 6'). Dit plan komt daarom volledig uit de draft: teamsamenstelling, matchup en kits.

def _pct(v, d=1):
    t = f"{v * 100:.{d}f}%"
    return t.replace(".", ",") if LANG == "nl" else t


def _num(n):
    t = f"{n:,}"
    return t.replace(",", ".") if LANG == "nl" else t


def _names(kits, limit=3):
    return ", ".join(k["name"] for k in kits[:limit])


def game_plan(creds, kit, mine, theirs, lanes, role, matchup, jplan, personal, jg_tips):
    allies = [v for (s_, _), v in kit.items() if s_ == "a"]
    enemies = [v for (s_, _), v in kit.items() if s_ == "e"]
    secs = []
    # -- winconditie: schaling, engage, schade, healing, assassins
    win = []
    if mine["n"] >= 4 and theirs["n"] >= 4:
        cm, ct = mine["curve"], theirs["curve"]
        de, dl = cm[0] - ct[0], cm[2] - ct[2]
        if dl >= 0.05 and de <= 0.02:
            win.append(tr("Jullie schalen beter. Zij moeten het vroeg winnen: geef geen vroege drakes of plates weg in 50/50-"
                          "gevechten, trade liever cross-map. Met twee items per persoon draait het in jullie voordeel."))
        elif de >= 0.05 and dl <= 0.02:
            win.append(tr("Jullie zijn sterker in de eerste 20 minuten. Zet dat om in torens, drakes en grubs; laat de game "
                          "niet slepen, want later zijn zij sterker."))
        elif de <= -0.04 and dl <= -0.04:
            win.append(tr("Op papier zijn zij in elke fase iets sterker. Jullie winnen deze via vision, picks en betere "
                          "objective-trades, niet via eerlijke 5v5's."))
        elif de >= 0.04 and dl >= 0.04:
            win.append(tr("Op papier zijn jullie in elke fase iets sterker: speel je eigen spel en vermijd onnodige risico's."))
        else:
            win.append(tr("Beide teams pieken rond het midden van de game: de tweede en derde item-spikes en het eerste "
                          "gevecht om soul of Baron beslissen."))
        if mine["cc"] - theirs["cc"] >= 4 and mine["front"] >= 1.5:
            win.append(tr("Jullie hebben de betere engage ({p0} tegen {p1} hard CC, frontline {p2} tegen {p3}): gevechten "
                          "rond objectives liggen jullie beter dan losse skirmishes.", p0=mine["cc"], p1=theirs["cc"],
                          p2=f"{mine['front']:g}", p3=f"{theirs['front']:g}"))
        elif theirs["cc"] - mine["cc"] >= 4 and theirs["front"] >= 1.5:
            win.append(tr("Zij hebben de engage ({p0} tegen {p1} hard CC): bepaal je positie vóór een objective, vecht niet "
                          "in smalle jungle-gangen en speel breed.", p0=theirs["cc"], p1=mine["cc"]))
        ass = [k for k in enemies if k["cls"] == "assassin"]
        carries = [k for k in allies if k["cls"] in ("marksman", "mage")]
        fronts = [k for k in allies if k["cls"] in ("tank", "fighter")]
        if len(ass) >= 2 and carries:
            win.append(tr("{p0} zoeken jullie carries ({p1}): houd die dicht bij {p2} en plan Zhonya's of Guardian Angel "
                          "in als het moet.", p0=_names(ass), p1=_names(carries), p2=_names(fronts) or tr("de frontline")))
        if mine["ad"] >= 0.75:
            ap = [k["name"] for k in allies if k["dmg"] == "magic"]
            win.append(tr("Jullie schade is voor {p0}% AD{p1}. Zij kunnen met armor veel tegenhouden: Black Cleaver of "
                          "Lord Dominik's worden voor jullie AD-spelers belangrijker.", p0=round(mine["ad"] * 100),
                          p1=tr(" en alleen {p0} brengt magic damage", p0=", ".join(ap)) if ap else ""))
        elif mine["ap"] >= 0.75:
            win.append(tr("Jullie schade is voor {p0}% magic damage: magic resist is voor hen de logische koop. Void Staff "
                          "en magic penetration worden voor jullie belangrijk.", p0=round(mine["ap"] * 100)))
        heal = [k for k in enemies if k["heal"]]
        if len(heal) >= 2:
            win.append(tr("{p0} healen veel: zorg dat jullie team minstens twee anti-heal items heeft.", p0=_names(heal)))
    if win:
        secs.append({"k": "win", "title": tr("Winconditie"), "items": win[:4]})
    # -- jouw lane
    me_kit, opp = kit.get(("a", role)), kit.get(("e", role))
    if role != "JUNGLE" and me_kit and opp:
        lane = []
        wr, games = matchup.get("wr"), matchup.get("games")
        if wr is not None:
            gtxt = tr(" ({p0} games)", p0=_num(games)) if games else ""
            if wr >= 0.52:
                lane.append(tr("{p0} wint {p1} tegen {p2}{p3}: jij hebt het voordeel. Speel op trades rond je cooldowns "
                               "en pak plates.", p0=me_kit["name"], p1=_pct(wr), p2=opp["name"], p3=gtxt))
            elif wr <= 0.48:
                lane.append(tr("{p0} wint maar {p1} tegen {p2}{p3}: een lastige lane. Speel op farm en waves, en "
                               "speel je jungler pas in als hij in de buurt is.", p0=me_kit["name"], p1=_pct(wr), p2=opp["name"], p3=gtxt))
            else:
                lane.append(tr("Gelijke matchup ({p0}{p1}): wave-management en jungle-hulp maken het verschil.", p0=_pct(wr), p1=gtxt))
        cm, co = me_kit["curve"], opp["curve"]
        if co[0] - cm[0] >= 0.15:
            lane.append(tr("{p0} is vroeg sterker dan {p1}: neem de eerste levels geen lange trades en speel voor je "
                           "eerste item.", p0=opp["name"], p1=me_kit["name"]))
        elif cm[0] - co[0] >= 0.15:
            lane.append(tr("Jij bent vroeg sterker dan {p0}: de eerste levels zijn jouw kans om druk te zetten.", p0=opp["name"]))
        if cm[2] - co[2] >= 0.15:
            lane.append(tr("Later in de game ben jij sterker dan {p0}: een gelijke lane is voor jou al winst.", p0=opp["name"]))
        esc_ = [x["key"] for x in opp["spells"] if x["mob"]]
        hard = [(x["key"], next(c for c in x["cc"] if c in HARD_CC)) for x in opp["spells"] if any(c in HARD_CC for c in x["cc"])]
        if esc_ or hard:
            parts = []
            if esc_:
                parts.append(tr("dash op {p0}", p0="/".join(esc_)))
            if hard:
                parts.append(tr("{p0} op {p1}", p0=hard[0][1], p1=hard[0][0]))
            lane.append(tr("{p0} heeft {p1}: houd daar rekening mee voor je instapt.", p0=opp["name"], p1=" · ".join(parts)))
        u = ult_tip(opp)
        if u:
            lane.append(u)
        for t_ in (matchup.get("tips") or [])[:1]:
            lane.append(t_)
        if opp["core"]:
            it = item_view(creds, opp["core"][0])
            lane.append(tr("De eerste grote spike van {p0} is {p1}.", p0=opp["name"], p1=it["name"]))
        for t_ in personal[:1]:
            lane.append(t_)
        secs.append({"k": "lane", "title": tr("Jouw lane: {p0} tegen {p1}", p0=me_kit["name"], p1=opp["name"]), "items": lane[:5]})
    # -- jungle
    jg = []
    if role == "JUNGLE" and jplan:
        for x in jplan["lanes"]:
            rs = (x["role"],) if x["role"] != "BOTTOM" else ("BOTTOM", "UTILITY")
            a_ = [kit[("a", r)] for r in rs if ("a", r) in kit]
            e_ = [kit[("e", r)] for r in rs if ("e", r) in kit]
            if not a_ or not e_:
                continue
            bits = []
            if x.get("wr") is not None:
                bits.append(tr("{p0} tegen {p1}: {p2} winrate (OP.GG)", p0=" + ".join(k["name"] for k in a_),
                               p1=" + ".join(k["name"] for k in e_), p2=_pct(x["wr"], 0)))
            esc_e = [k for k in e_ if any(sp["mob"] and sp["key"] != "R" for sp in k["spells"])]
            if not esc_e:
                bits.append(tr("geen dash bij {p0}, alleen Flash", p0=" en ".join(k["name"] for k in e_) if LANG == "nl"
                               else " and ".join(k["name"] for k in e_)))
            cc_a = [k for k in a_ if k["hard_cc"]]
            if cc_a:
                bits.append(tr("{p0} heeft {p1} om je gank af te maken", p0=cc_a[0]["name"], p1=cc_a[0]["hard_cc"][0]))
            lbl = tr("{p0}. {p1}", p0=x["prio"], p1=ROLE_NL[x["role"]].capitalize())
            jg.append(lbl + ": " + "; ".join(bits) + ".")
        bot = next((x for x in jplan["lanes"] if x["role"] == "BOTTOM"), None)
        top = next((x for x in jplan["lanes"] if x["role"] == "TOP"), None)
        if bot and bot.get("state") == "win":
            jg.append(tr("Jullie botlane staat sterker: de eerste drake is goed te spelen."))
        elif bot and bot.get("state") == "lose":
            jg.append(tr("Jullie botlane heeft het lastig: speel de eerste drake alleen met prio, anders grubs of de topkant."))
        if top and top.get("state") == "win":
            jg.append(tr("Jullie toplane staat sterker: voidgrubs zijn goed te spelen."))
        ej, mj = kit.get(("e", "JUNGLE")), kit.get(("a", "JUNGLE"))
        if ej and mj:
            if ej["curve"][0] - mj["curve"][0] >= 0.15:
                jg.append(tr("{p0} is vroeg sterker dan {p1}: ward je buffs en ga geen vroege 1-tegen-1 aan.", p0=ej["name"], p1=mj["name"]))
            elif mj["curve"][0] - ej["curve"][0] >= 0.15:
                jg.append(tr("Jij bent vroeg sterker dan {p0}: invaden en counterjungle kunnen lonen, zeker met prio in je lanes.", p0=ej["name"]))
    elif role != "JUNGLE":
        ej = kit.get(("e", "JUNGLE"))
        if ej:
            w = curve_word(ej["curve"])
            if w == "vroeg":
                jg.append(tr("Hun jungler {p0} is vroeg sterk: het eerste gank-moment ligt meestal rond 3:00 (na een full clear). "
                             "Zorg dan voor een ward en een wave die niet naar hun toren duwt.", p0=ej["name"]))
            else:
                jg.append(tr("Hun jungler {p0} is pas later op zijn sterkst en farmt liever: in het begin kun je meer risico nemen, "
                             "maar houd de river in de gaten.", p0=ej["name"]))
            for t_ in jg_tips[:1]:
                jg.append(t_)
    if jg:
        secs.append({"k": "jungle", "title": tr("Jungle"), "items": jg[:5]})
    return secs


# ---- Ban-advies -------------------------------------------------------------------

def ban_advice(creds, role, planned):
    """Wie je het beste kunt bannen: champions waartegen jij vaak verliest + OP.GG-counters van je pick."""
    out, seen = [], set()
    try:                                  # eerst je persoonlijke lastigste tegenstanders (uit de hele wedstrijden)
        for c in personal_bans(role)[:2] if role else []:
            out.append({"id": c["id"], "name": c["name"],
                        "why": tr("jij wint {p0} van de {p1} games ertegen", p0=c["wins"], p1=c["games"])})
            seen.add(c["id"])
    except Exception:
        pass
    by = {}
    for g in GAMEBOOK.games:
        if g.get("opp") and (not role or g.get("role") == role) and g["opp"] not in seen:
            by.setdefault(g["opp"], []).append(g)
    for opp, lst in sorted(by.items(), key=lambda x: sum(1 for g in x[1] if g.get("win")) / len(x[1])):
        w = sum(1 for g in lst if g.get("win"))
        if len(lst) >= 3 and w / len(lst) <= 0.35:
            out.append({"id": opp, "name": champ_name(opp), "why": tr("jij wint {p0} van de {p1} games ertegen", p0=w, p1=len(lst))})
            seen.add(opp)
        if len(out) >= 2:
            break
    if planned and role:
        ov = opgg_overview(champ_info(creds, planned), planned, role)
        for opp, wr in sorted(ov.get("vs", {}).items(), key=lambda x: x[1]):
            if opp in seen or wr > 0.48:
                continue
            out.append({"id": opp, "name": champ_name(opp),
                        "why": tr("{p0} wint maar {p1}% tegen deze champion (OP.GG)", p0=champ_name(planned), p1=round(wr * 100, 1))})
            seen.add(opp)
            if len(out) >= 3:
                break
    return out[:3]


def cs_update_bans(bot, creds, view, sess):
    """Ban-advies tonen zolang je nog moet bannen."""
    me = next((p for p in view.get("mine") or [] if p.get("me")), None)
    if not me or not me.get("role") or bot.ban_adv_key == me["role"]:
        return
    my_cell = sess.get("localPlayerCellId")
    acts = [a for g in sess.get("actions") or [] for a in g if isinstance(a, dict)]
    if not any(a.get("type") == "ban" and a.get("actorCellId") == my_cell for a in acts):
        return
    bot.ban_adv_key = me["role"]
    role = me["role"]
    planned = next((c for c, _ in pick_list(role)), None)          # champion-id (de lijst bevat (id, naam))

    def run():
        items = ban_advice(creds, role, planned)
        if bot.ban_adv_key == role:
            UI.set(banadv={"role": role, "items": items, "planned": planned,
                           "planned_name": champ_name(planned) if planned else ""})

    threading.Thread(target=run, daemon=True).start()


# ---- Tipkaart bij het begin van de game (dashboard + Discord) ------------------------

def build_game_tips():
    """Korte tipkaart bij het begin van de game: de kern van het gameplan (draft, lane, jungle)."""
    it = UI.s.get("intel") or {}
    tips = []
    kinds = {"win": "plan", "lane": "lane", "jungle": "jungle"}
    for sec in it.get("gameplan") or []:
        for t_ in sec["items"][:2 if sec["k"] == "lane" else 1]:
            tips.append({"kind": kinds.get(sec["k"], "lane"), "text": t_})
    if not tips:
        m = UI.s.get("matchup") or {}
        if m.get("tips"):
            tips.append({"kind": "lane", "text": m["tips"][0]})
    return tips[:4]


def send_game_tips():
    tips = build_game_tips()
    UI.set(gametips={"t": int(time.time()), "tips": tips})
    if not tips:
        return
    it = UI.s.get("intel") or {}
    champ = it.get("champ") or UI.s.get("my_champ")
    p = (it.get("pred") or {}).get("p")
    title = tr("Tips voor deze game") + (f" · {champ_name(champ)}" if champ else "")
    text = "\n".join(f"• {t['text']}" for t in tips)
    if p is not None:
        text += "\n\n" + tr("Fritz schat je winkans op {p0}%.", p0=round(p * 100))
    notify("tips", title, text, color=0x0AC8B9, champ=champ)


# ---- Tijdens de game: jouw paneel --------------------------------------------------

def ingame_panel(creds, game):
    """CS/min tegenover je gemiddelde, goud, je lane-tegenstander en een build die past bij hun team."""
    me = next((p for p in game["mine"] if p.get("me")), None)
    if not me:
        return None
    t = max(game.get("time") or 0, 1)
    mins = t / 60
    champ, role = me.get("champ"), me.get("role")
    cmp = compare_stats(champ, role, None) or {}
    goal = (SETTINGS.get("goal") or {}).get("cs")
    gold = game.get("gold")
    tips = (UI.s.get("gametips") or {}).get("tips") or []
    opp = ingame_opponent(creds, game, me)
    build = ingame_build(creds, game, me)
    plan = (UI.s.get("intel") or {}).get("gameplan") or ingame_plan(creds, game, me)
    if plan is None and not me.get("role"):
        plan = []
    return {"cs_min": round(me.get("cs", 0) / mins, 1) if mins >= 1 else None, "cs": me.get("cs", 0),
            "avg_cs": cmp.get("cs_min"), "goal_cs": goal, "gold": round(gold) if isinstance(gold, (int, float)) else None,
            "tips": tips, "champ": champ, "level": me.get("level"), "opp": opp, "build": build, "plan": plan,
            "kda": f"{me.get('k', 0)}/{me.get('d', 0)}/{me.get('a', 0)}"}


# ---- In de game: je lane-tegenstander (met zijn OP.GG-profiel als zijn naam zichtbaar is) ----
REGION = {"code": None, "t": 0.0}
OPGG_REGIONS = {"EUW": "euw", "EUNE": "eune", "NA": "na", "KR": "kr", "BR": "br", "LAN": "lan", "LAS": "las",
                "OCE": "oce", "TR": "tr", "RU": "ru", "JP": "jp", "TW": "tw", "VN": "vn", "SG": "sg", "PH": "ph",
                "TH": "th", "ME": "me"}
PROFILE_CACHE = LRU(40)
_PROFILE_BUSY = set()


def my_region(creds):
    """Je server (EUW, NA, ...) uit de client; nodig om iemand op OP.GG op te zoeken."""
    if REGION["code"] or time.time() - REGION["t"] < 60:
        return REGION["code"]
    REGION["t"] = time.time()
    code = None
    st, d = lcu_request(creds, "GET", "/riotclient/region-locale")
    if st == 200 and isinstance(d, dict):
        code = str(d.get("region") or d.get("webRegion") or "").upper() or None
    if not code:
        st, d = lcu_request(creds, "GET", "/lol-platform-config/v1/namespaces/LoginDataPacket/platformId")
        if st == 200 and isinstance(d, str):
            code = re.sub(r"\d+$", "", d.upper()) or None
    code = {"EUN": "EUNE", "OC": "OCE", "LA": "LAN"}.get(code, code)
    REGION["code"] = code if code in OPGG_REGIONS else None
    return REGION["code"]


def opgg_profile_url(region, name, tag):
    return f"https://op.gg/lol/summoners/{OPGG_REGIONS[region]}/{quote(name)}-{quote(tag)}"


def summoner_profile(region, name, tag, champ):
    """OP.GG-profiel: Solo/Duo-rang, winrate, hot streak en zijn games op deze champion (30 min bewaard)."""
    key = (region, name.lower(), tag.lower())
    hit = PROFILE_CACHE.get(key)
    if hit and time.time() - hit["t"] < (1800 if hit["ok"] else 300):
        return hit
    res = {"t": time.time(), "ok": False, "tier": None, "div": None, "lp": None, "w": 0, "l": 0, "hot": False, "champs": []}
    try:
        OPGG.ensure()
        if "lol_get_summoner_profile" in (OPGG.tools or {}):
            ok, body = OPGG.call("lol_get_summoner_profile", {
                "game_name": name, "tag_line": tag, "region": region, "lang": "en_US",
                "desired_output_fields": ["data.summoner.league_stats[].{game_type,win,lose,is_hot_streak}",
                                          "data.summoner.league_stats[].tier_info.{tier,division,lp}",
                                          "data.summoner.most_champions.champion_stats[].{id,champion_name,play,win,lose,kill,death,assist}"],
                "client_app": f"FritzAutopilot/{APP_VERSION}"})
            obj = parse_any(body)
            stats = _find_key(obj, "league_stats")
            solo = None
            for e in stats if isinstance(stats, list) else []:
                if isinstance(e, dict) and "SOLO" in str(e.get("game_type") or "").upper():
                    solo = e
                    break
            if solo:
                ti = solo.get("tier_info") if isinstance(solo.get("tier_info"), dict) else {}
                tier = str(ti.get("tier") or "").upper() or None
                res.update(tier=tier if tier in TIERS else None, div=ti.get("division"), lp=ti.get("lp"),
                           w=int(solo.get("win") or 0), l=int(solo.get("lose") or 0), hot=bool(solo.get("is_hot_streak")))
            cs_ = _find_key(obj, "champion_stats")
            for c in cs_ if isinstance(cs_, list) else []:
                if not isinstance(c, dict):
                    continue
                try:
                    cid = int(c.get("id") or 0)
                except (TypeError, ValueError):
                    cid = 0
                n = int(c.get("play") or 0)
                if n:
                    res["champs"].append({"id": cid, "name": str(c.get("champion_name") or ""), "n": n,
                                          "w": int(c.get("win") or 0),
                                          "kda": round((float(c.get("kill") or 0) + float(c.get("assist") or 0)) /
                                                       max(float(c.get("death") or 0), 1), 2)})
            res["ok"] = bool(solo) or bool(res["champs"])
    except Exception:
        pass
    PROFILE_CACHE[key] = res
    return res


# ---- Profiel van je tegenstander rechtstreeks uit de League-client (geen netwerkvertraging) ----
GAME_PUUIDS = {"t": 0.0, "map": {}}
ROMAN_DIV = {"I": 1, "II": 2, "III": 3, "IV": 4}


def game_puuids(creds):
    """championId -> puuid van iedereen in de huidige game, uit de gameflow-sessie van de client."""
    if GAME_PUUIDS["map"] and time.time() - GAME_PUUIDS["t"] < 60:
        return GAME_PUUIDS["map"]
    GAME_PUUIDS["t"] = time.time()
    out = {}
    st, d = lcu_request(creds, "GET", "/lol-gameflow/v1/session")
    gd = (d or {}).get("gameData") if st == 200 and isinstance(d, dict) else None
    if isinstance(gd, dict):
        for team in ("teamOne", "teamTwo"):
            for p in gd.get(team) or []:
                if isinstance(p, dict) and p.get("championId") and p.get("puuid"):
                    out[int(p["championId"])] = p["puuid"]
        for p in gd.get("playerChampionSelections") or []:
            if isinstance(p, dict) and p.get("championId") and p.get("puuid"):
                out.setdefault(int(p["championId"]), p["puuid"])
    GAME_PUUIDS["map"] = out
    return out


def lookup_puuid(creds, name, tag):
    """Riot ID -> puuid via de client (als de gameflow-sessie hem niet gaf)."""
    for path in (f"/lol-summoner/v1/alias/lookup?gameName={quote(name)}&tagLine={quote(tag)}",
                 f"/lol-summoner/v1/summoners?name={quote(name + '#' + tag)}"):
        st, d = lcu_request(creds, "GET", path)
        if st == 200 and isinstance(d, dict) and d.get("puuid"):
            return d["puuid"]
    return None


def client_profile(creds, puuid, champ):
    """Rang (Solo/Duo) en de laatste 20 games van een speler, uit je eigen League-client."""
    key = ("lcu", puuid)
    hit = PROFILE_CACHE.get(key)
    if hit and time.time() - hit["t"] < 600:
        return hit
    res = {"t": time.time(), "ok": False, "tier": None, "div": None, "lp": None, "w": 0, "l": 0, "hot": False,
           "champs": [], "recent": None, "src": "client"}
    st, r = lcu_request(creds, "GET", f"/lol-ranked/v1/ranked-stats/{puuid}")
    q = ((r or {}).get("queueMap") or {}).get("RANKED_SOLO_5x5") if st == 200 and isinstance(r, dict) else None
    if isinstance(q, dict):
        tier = str(q.get("tier") or "").upper()
        if tier in TIERS:
            res.update(tier=tier, div=ROMAN_DIV.get(str(q.get("division") or "")), lp=q.get("leaguePoints"),
                       w=int(q.get("wins") or 0), l=int(q.get("losses") or 0))
        res["ok"] = True
    st, mh = lcu_request(creds, "GET", f"/lol-match-history/v1/products/lol/{puuid}/matches?begIndex=0&endIndex=19")
    if st == 200 and isinstance(mh, dict):
        gl = (mh.get("games") or {}).get("games") if isinstance(mh.get("games"), dict) else mh.get("games")
        rows = []
        for g in gl if isinstance(gl, list) else []:
            parts = [x for x in g.get("participants") or [] if isinstance(x, dict)]
            if len(parts) == 1:
                rows.append((g.get("gameCreation") or 0, parts[0].get("championId"), bool((parts[0].get("stats") or {}).get("win"))))
        rows.sort(key=lambda x: -x[0])
        if rows:
            streak = 0
            for _, _, w in rows:
                if not w:
                    break
                streak += 1
            on = [w for _, c, w in rows if c == champ]
            res.update(recent={"n": len(rows), "w": sum(1 for *_, w in rows if w)}, hot=streak >= 3 or res["hot"])
            if on:
                res["champs"] = [{"id": champ, "name": "", "n": len(on), "w": sum(on), "kda": None, "recent": True}]
            res["ok"] = True
    PROFILE_CACHE[key] = res
    return res


def ingame_opponent(creds, game, me):
    role = me.get("role")
    o = next((p for p in game["theirs"] if p.get("picked")), None) or \
        next((p for p in game["theirs"] if role and p.get("role") == role), None)
    if not o or not o.get("champ"):
        return None
    out = {"champ": o["champ"], "champ_name": o.get("champ_name"), "level": o.get("level"), "k": o.get("k"),
           "d": o.get("d"), "a": o.get("a"), "cs": o.get("cs"), "cs_diff": (me.get("cs") or 0) - (o.get("cs") or 0),
           "gold_diff": (me.get("gold") or 0) - (o.get("gold") or 0),
           "lvl_diff": (me.get("level") or 1) - (o.get("level") or 1), "dead": o.get("dead"),
           "items": [item_view(creds, i) for i in (o.get("items") or []) if i and i not in (3340, 3363, 3364, 2055)][:6],
           "picked": bool(o.get("picked")), "riot": None, "url": None, "profile": None, "hidden": False, "bot": False}
    name, tag = str(o.get("name") or ""), str(o.get("tag") or "")
    champ_names = {str(o.get("champ_name") or "").lower(), str(champ_name(o["champ"])).lower()}
    if o.get("bot"):
        out["bot"] = True                         # bot in een custom game: geen profiel
        return out
    if not tag or not name or name.lower() in champ_names:
        out["hidden"] = True                      # streamer mode: naam verborgen, dan zoeken we niets op
        return out
    out["riot"] = f"{name}#{tag}"
    region = my_region(creds)
    if region:
        out["url"] = opgg_profile_url(region, name, tag)
    # 1. de League-client zelf: direct, geen netwerk
    puuid = game_puuids(creds).get(o["champ"])
    ckey = ("lcu", puuid or f"{name}#{tag}")
    chit = PROFILE_CACHE.get(ckey)
    if chit and chit["ok"]:
        out["profile"] = {"ok": True, "tier": chit["tier"], "div": chit["div"], "lp": chit["lp"], "w": chit["w"],
                          "l": chit["l"], "hot": chit["hot"], "champ": (chit["champs"] or [None])[0],
                          "recent": chit["recent"], "src": "client"}
        return out
    if not chit and ckey not in _PROFILE_BUSY:
        _PROFILE_BUSY.add(ckey)

        def run_client():
            try:
                pu = puuid or lookup_puuid(creds, name, tag)
                if pu:
                    res = client_profile(creds, pu, o["champ"])
                    PROFILE_CACHE[ckey] = res
                else:
                    PROFILE_CACHE[ckey] = {"t": time.time(), "ok": False}
            finally:
                _PROFILE_BUSY.discard(ckey)
        threading.Thread(target=run_client, daemon=True).start()
        out["profile"] = {"loading": True}
        return out
    if ckey in _PROFILE_BUSY:
        out["profile"] = {"loading": True}
        return out
    # 2. lukt dat niet: OP.GG
    if not region:
        return out
    key = (region, name.lower(), tag.lower())
    hit = PROFILE_CACHE.get(key)
    if hit:
        champ_row = next((c for c in hit["champs"] if c["id"] == o["champ"] or
                          c["name"].lower() in champ_names), None)
        out["profile"] = {"ok": hit["ok"], "tier": hit["tier"], "div": hit["div"], "lp": hit["lp"], "w": hit["w"],
                          "l": hit["l"], "hot": hit["hot"], "champ": champ_row}
    elif key not in _PROFILE_BUSY:
        _PROFILE_BUSY.add(key)

        def run():
            try:
                summoner_profile(region, name, tag, o["champ"])
            finally:
                _PROFILE_BUSY.discard(key)
        threading.Thread(target=run, daemon=True).start()
        out["profile"] = {"loading": True}
    else:
        out["profile"] = {"loading": True}
    return out


# ---- In de game: aanbevolen build, aangepast aan het andere team ----
# Per behoefte een paar bekende items per type champion. Fritz kiest eerst uit de situationele items van
# OP.GG voor jouw champion; pas als daar niets bij zit, uit deze lijst (alleen items die je client kent).
NEED_ITEMS = {
    "antiheal": {"marksman": [3033], "phys": [6609, 3123], "magic": [3165, 3916], "tank": [3075, 3076], "support": [3011, 3916]},
    "mr": {"tank": [2504, 4401, 3065], "fighter": [3156, 3065], "assassin": [3156], "marksman": [3156, 3139],
           "mage": [3102, 4645], "support": [3222, 2504]},
    "armor": {"tank": [3143, 3110, 3075], "fighter": [6333, 3026], "assassin": [6333], "marksman": [3026],
              "mage": [3157], "support": [3190, 3109]},
    "pen": {"phys": [3036, 6694, 3071], "magic": [3135]},
    "burst": {"mage": [3157], "marksman": [3026], "assassin": [3026], "fighter": [6333]},
    "cc": {"marksman": [3139], "mage": [3111], "assassin": [3111], "fighter": [3111], "tank": [3111], "support": [3111]},
}
NEED_CATS = {"mr": "SpellBlock", "armor": "Armor", "pen": None}
BOOTS = {"mr": 3111, "armor": 3047, "cc": 3111}
INGAME_COMP = {"key": None, "comp": None, "kits": None, "busy": False}


def _enemy_comp(creds, game):
    """Teamsamenstelling van de tegenstanders: uit champ select als die er is, anders hier berekend."""
    theirs = [p["champ"] for p in game["theirs"] if p.get("champ")]
    key = tuple(sorted(theirs))
    if INGAME_COMP["key"] == key and INGAME_COMP["comp"]:
        return INGAME_COMP["comp"], INGAME_COMP["kits"]
    if not INGAME_COMP["busy"]:
        INGAME_COMP["busy"] = True

        def run():
            try:
                kits = [kit_fast(creds, c, p.get("role")) for c, p in
                        ((p["champ"], p) for p in game["theirs"] if p.get("champ"))]
                INGAME_COMP.update(key=key, comp=team_comp(kits), kits=kits)
            except Exception:
                pass
            INGAME_COMP["busy"] = False
        threading.Thread(target=run, daemon=True).start()
    return None, None


INGAME_PLAN = {"key": None, "plan": None, "busy": False}


def ingame_plan(creds, game, me):
    """Gameplan als er geen champ select was (Fritz later gestart): uit de champions in de game."""
    role = me.get("role")
    key = (tuple(p["champ"] for p in game["mine"]), tuple(p["champ"] for p in game["theirs"]), role, LANG)
    if INGAME_PLAN["key"] == key:
        return INGAME_PLAN["plan"]
    if not INGAME_PLAN["busy"] and role:
        INGAME_PLAN["busy"] = True

        def run():
            try:
                kit = {}
                for side, lst in (("a", game["mine"]), ("e", game["theirs"])):
                    for p in lst:
                        if p.get("champ") and p.get("role"):
                            kit[(side, p["role"])] = kit_fast(creds, p["champ"], p["role"])
                mine_ = team_comp([v for (s_, _), v in kit.items() if s_ == "a"])
                theirs_ = team_comp([v for (s_, _), v in kit.items() if s_ == "e"])
                INGAME_PLAN.update(key=key, plan=game_plan(creds, kit, mine_, theirs_, [], role, {}, None, [], []))
            except Exception:
                INGAME_PLAN.update(key=key, plan=[])
            INGAME_PLAN["busy"] = False
        threading.Thread(target=run, daemon=True).start()
    return None


def item_need(db, item, owned):
    """Hoeveel goud je nog moet uitgeven voor 'item', met de components die je al hebt (elk maar één keer)."""
    pool = list(owned)
    have = []

    def need(i, top=False):
        if not top and i in pool:
            pool.remove(i)
            have.append(i)
            return 0
        it = db.get(i) or {}
        comps = [c for c in it.get("from") or [] if c in db]
        combine = max(0, (it.get("price") or 0) - sum(db[c].get("price") or 0 for c in comps))
        return combine + sum(need(c) for c in comps)
    if item in pool:
        return 0, []
    return need(item, top=True), have


def ingame_build(creds, game, me):
    champ, role = me.get("champ"), me.get("role")
    if not champ or not role:
        return None
    build = BUILD_CACHE.get((champ, role))
    if not build and (champ, role) not in _OV_BUSY:
        _OV_BUSY.add((champ, role))
        def fetch():
            try:
                champion_build(champ_info(creds, champ), champ, role)
            except Exception:
                pass                                   # OP.GG even niet bereikbaar: later opnieuw
            finally:
                _OV_BUSY.discard((champ, role))
        threading.Thread(target=fetch, daemon=True).start()
    db = item_db(creds)
    owned = set(me.get("items") or [])
    core = [i for i in ((build or {}).get("core") or []) if i in db][:3]
    boots = [i for i in ((build or {}).get("boots") or []) if i in db][:1]
    options = [i for i in ((build or {}).get("situational") or []) if i in db]
    comp, kits = _enemy_comp(creds, game)
    info = champ_info(creds, champ)
    dmg = dmg_type(info)
    cls = next((r for r in (str(x).lower() for x in info.get("roles") or []) if r in CLASS_CURVE), "fighter")
    needs = []                                            # (behoefte, reden)
    if comp and comp.get("n", 0) >= 3:
        healers = [k["name"] for k in kits or [] if k["heal"]]
        if len(healers) >= 2:
            needs.append(("antiheal", tr("{p0} en {p1} healen veel", p0=healers[0], p1=healers[1])))
        if comp["ap"] >= 0.65:
            needs.append(("mr", tr("{p0}% van hun schade is magic damage", p0=round(comp["ap"] * 100))))
        elif comp["ad"] >= 0.65:
            needs.append(("armor", tr("{p0}% van hun schade is AD", p0=round(comp["ad"] * 100))))
        if comp["front"] >= 2.5 and cls not in ("tank", "support"):
            tanks = [k["name"] for k in kits or [] if k["cls"] == "tank"][:2]
            needs.append(("pen", tr("ze hebben veel frontline ({p0})", p0=", ".join(tanks)) if tanks
                          else tr("ze hebben veel frontline")))
        if comp["assassins"] >= 2 and cls in ("mage", "marksman"):
            needs.append(("burst", tr("twee assassins die op jou jagen")))
        if comp["cc"] >= 9:
            needs.append(("cc", tr("veel crowd control bij de tegenstanders")))
    # wat de tegenstanders al gekocht hebben: veel armor of MR -> penetratie eerder
    stack = {"Armor": 0, "SpellBlock": 0}
    for p in game["theirs"]:
        for i in p.get("items") or []:
            for c in (db.get(i) or {}).get("cats") or []:
                if c in stack and (db.get(i) or {}).get("price", 0) >= 1000:
                    stack[c] += 1
    res_cat = "Armor" if dmg == "phys" else "SpellBlock" if dmg == "magic" else None
    if res_cat and stack[res_cat] >= 3 and cls not in ("tank", "support") and not any(n == "pen" for n, _ in needs):
        needs.append(("pen", tr("ze hebben al {p0} items met {p1} gekocht", p0=stack[res_cat],
                                p1="armor" if res_cat == "Armor" else "magic resist")))

    def fits(item, need):
        it = db.get(item) or {}
        if need == "antiheal":
            return it.get("gw")
        if need == "pen":
            return ("ArmorPenetration" in it["cats"]) if dmg == "phys" else ("MagicPenetration" in it["cats"])
        cat = NEED_CATS.get(need)
        return bool(cat and cat in it.get("cats", []) and "Boots" not in it.get("cats", []))

    path = list(core)
    picks = []
    for need, why in needs:
        cand = next((i for i in options if i not in path and fits(i, need)), None)
        if cand is None:
            pool = NEED_ITEMS.get(need, {})
            lst = pool.get(cls) or pool.get(dmg) or pool.get("phys" if dmg != "magic" else "magic") or []
            cand = next((i for i in lst if i in db and i not in path and i not in [x for x, _, _ in picks]), None)
        if cand is not None and cand not in [x for x, _, _ in picks]:
            picks.append((cand, need, why))
    boot = boots[0] if boots else None
    swap_boot = next((BOOTS[n] for n, _ in needs if n in BOOTS and BOOTS[n] in db), None)
    boot_why = None
    if swap_boot and boot != swap_boot:
        boot, boot_why = swap_boot, next(w for n, w in needs if BOOTS.get(n) == swap_boot)
    rest = [i for i in options if i not in path and i not in [x for x, _, _ in picks]][:max(0, 3 - len(picks))]

    def view(i, **extra):
        v = item_view(creds, i)
        v.update(own=i in owned, **extra)
        if not v["own"]:
            n, have = item_need(db, i, me.get("items") or [])
            v["need"] = n
            v["have"] = [(db.get(h) or {}).get("name") or "" for h in have]
        return v
    seq = [view(i, kind="core") for i in core] + ([view(boot, kind="boots", why=boot_why)] if boot else [])
    nxt = next((x for x in seq if not x["own"]), None)
    return {"path": seq, "next": nxt["id"] if nxt else None,
            "situational": [view(i, kind=n, why=w) for i, n, w in picks] + [view(i, kind="option") for i in rest],
            "loading": build is None, "comp_known": comp is not None}


# ---- Na de game: goudgrafiek, badges, doel, weekoverzicht ---------------------------
BADGES = {"penta": ("Pentakill", "5 kills achter elkaar"), "quadra": ("Quadrakill", "4 kills achter elkaar"),
          "perfect": ("Perfecte game", "gewonnen zonder te sterven"), "farmer": ("Farmmachine", "9+ CS per minuut"),
          "comeback": ("Comeback", "gewonnen na 5k goud achter"), "streak5": ("Op dreef", "5 wins op rij"),
          "vision": ("Ziener", "2+ vision score per minuut"), "carry": ("Carry", "KDA van 10 of meer")}


def game_badges(g):
    out = []
    mins = max((g.get("dur") or 0) / 60, 1)
    if (g.get("multi") or 0) >= 5:
        out.append("penta")
    elif (g.get("multi") or 0) == 4:
        out.append("quadra")
    if g.get("win") and g.get("d", 0) == 0:
        out.append("perfect")
    if g.get("cs") is not None and g["cs"] / mins >= 9:
        out.append("farmer")
    if g.get("vision") is not None and g["vision"] / mins >= 2:
        out.append("vision")
    if (g.get("k", 0) + g.get("a", 0)) / max(g.get("d", 0), 1) >= 10 and g.get("k", 0) + g.get("a", 0) >= 10:
        out.append("carry")
    if g.get("win") and (g.get("gold_min") or 0) <= -5000:
        out.append("comeback")
    return out


def win_streak_end(games):
    """Is de laatste game de 5e (10e, ...) winst op rij?"""
    n = 0
    for g in reversed(games):
        if not g.get("win"):
            break
        n += 1
    return n >= 5 and n % 5 == 0


# Goudverloop tijdens de game bijhouden (itemwaarde jouw team min de tegenstanders, per minuut). Als League na
# de game geen tijdlijn geeft (bij custom games vaak niet), toont het eindscherm deze grafiek.
LIVE_TRACK = {"key": None, "diff": {}, "evs": []}


def track_live_gold(game):
    key = tuple(sorted(p["champ"] for p in game["mine"] + game["theirs"]))
    if LIVE_TRACK["key"] != key or (game.get("time") or 0) < 30 and LIVE_TRACK["diff"] and max(LIVE_TRACK["diff"]) > 2:
        LIVE_TRACK.update(key=key, diff={}, evs=[])
    m = int((game.get("time") or 0) // 60)
    LIVE_TRACK["diff"][m] = sum(p.get("gold") or 0 for p in game["mine"]) - sum(p.get("gold") or 0 for p in game["theirs"])
    LIVE_TRACK["evs"] = game.get("evs") or LIVE_TRACK["evs"]


def tracked_gold_graph():
    d = LIVE_TRACK["diff"]
    if len(d) < 3:
        return None
    last, diff = 0, []
    for m in range(0, max(d) + 1):                  # gaten (Fritz even niet bij) opvullen met de vorige waarde
        last = d.get(m, last)
        diff.append(int(last))
    return {"diff": diff, "events": list(LIVE_TRACK["evs"]), "approx": True}


def fetch_gold_graph(creds, game_id):
    """Goudverschil per minuut (jouw team min de tegenstanders) + dragons, barons en first blood."""
    st, tl = lcu_request(creds, "GET", f"/lol-match-history/v1/game-timelines/{game_id}")
    st2, gm = lcu_request(creds, "GET", f"/lol-match-history/v1/games/{game_id}")
    if st != 200 or st2 != 200 or not isinstance(tl, dict) or not isinstance(gm, dict):
        return None
    st3, me = lcu_request(creds, "GET", "/lol-summoner/v1/current-summoner")
    puuid = me.get("puuid") if st3 == 200 and isinstance(me, dict) else None
    ident = {i.get("participantId"): (i.get("player") or {}).get("puuid")
             for i in gm.get("participantIdentities") or [] if isinstance(i, dict)}
    team = {p.get("participantId"): p.get("teamId") for p in gm.get("participants") or [] if isinstance(p, dict)}
    my_pid = next((pid for pid, pu in ident.items() if pu and pu == puuid), None)
    my_team = team.get(my_pid)
    if my_team is None:
        return None
    diff, events, fb = [], [], False
    for i, fr in enumerate(tl.get("frames") or []):
        if not isinstance(fr, dict):
            continue
        pf = fr.get("participantFrames") or {}
        tot = 0
        for v in pf.values() if isinstance(pf, dict) else []:
            if isinstance(v, dict):
                g = v.get("totalGold") or 0
                tot += g if team.get(v.get("participantId")) == my_team else -g
        diff.append(int(tot))
        for ev in fr.get("events") or []:
            if not isinstance(ev, dict):
                continue
            m = round((ev.get("timestamp") or 0) / 60000, 1)
            kind = ev.get("type")
            if kind == "CHAMPION_KILL" and not fb:
                fb = True
                events.append({"m": m, "type": "fb", "mine": team.get(ev.get("killerId")) == my_team})
            elif kind == "ELITE_MONSTER_KILL":
                mt = str(ev.get("monsterType") or "").upper()
                typ = "dragon" if "DRAGON" in mt else "baron" if "BARON" in mt else "herald" if "HERALD" in mt \
                    else "grubs" if "HORDE" in mt else "atakhan" if "ATAKHAN" in mt else None
                if typ:
                    mine = (ev.get("killerTeamId") == my_team) if ev.get("killerTeamId") else team.get(ev.get("killerId")) == my_team
                    events.append({"m": m, "type": typ, "mine": mine})
    if len(diff) < 3:
        return None
    return {"diff": diff, "events": events[:40]}


def goal_view():
    """Voortgang naar je rank-doel, met een prognose op basis van je LP-tempo (laatste 14 dagen)."""
    g = SETTINGS.get("goal") or {}
    if g.get("tier") not in TIERS:
        return {"cs": g.get("cs")} if g.get("cs") else None
    target = lp_abs(g["tier"], g.get("division") or "IV", 0)
    with _lp_lock:
        hist = list(LP_HIST)
    cur = hist[-1]["abs"] if hist else None
    out = {"tier": g["tier"], "division": g.get("division") or "", "date": g.get("date") or "",
           "label": f"{TIER_NL[g['tier']]}{'' if TIERS.index(g['tier']) >= 7 else ' ' + (g.get('division') or 'IV')}",
           "target": target, "cur": cur, "cs": g.get("cs")}
    if cur is None or target is None:
        return out
    out["left"] = max(0, target - cur)
    out["reached"] = cur >= target
    start = next((p for p in hist if p["t"] >= time.time() - 14 * 86400), None)
    if start and hist[-1]["t"] - start["t"] >= 86400:
        rate = (cur - start["abs"]) / ((hist[-1]["t"] - start["t"]) / 86400)
        out["rate"] = round(rate, 1)
        if rate > 0 and not out["reached"]:
            out["eta"] = int(time.time() + out["left"] / rate * 86400)
    return out


def week_summary():
    now = datetime.now()
    since = (now - timedelta(days=7)).timestamp()
    gs = [g for g in GAMEBOOK.games if (g.get("t") or 0) >= since]
    if not gs:
        return None
    w = sum(1 for g in gs if g.get("win"))
    with _lp_lock:
        hist = [p for p in LP_HIST]
    before = next((p for p in reversed(hist) if p["t"] < since), None)
    lp = hist[-1]["abs"] - before["abs"] if hist and before else None
    by = {}
    for g in gs:
        by.setdefault(g["champ"], []).append(g)
    best = max(by.items(), key=lambda x: (sum(1 for g in x[1] if g.get("win")), len(x[1])))
    top = max(gs, key=lambda g: ((g.get("k", 0) + g.get("a", 0)) / max(g.get("d", 0), 1), g.get("win")))
    badges = [b for g in gs for b in game_badges(g)]
    return {"games": len(gs), "wins": w, "losses": len(gs) - w, "lp": lp,
            "best": (best[0], sum(1 for g in best[1] if g.get("win")), len(best[1])), "top": top, "badges": badges}


def week_check():
    """Zondagavond (vanaf 20:00) één weekoverzicht naar Discord."""
    now = datetime.now()
    if now.weekday() != 6 or now.hour < 20:
        return
    wk = now.strftime("%G-W%V")
    if SETTINGS.get("week_sent") == wk or not notify_cfg()["events"].get("week"):
        return
    s = week_summary()
    SETTINGS["week_sent"] = wk
    save_settings()
    if not s:
        return
    champ, bw, bn = s["best"]
    top = s["top"]
    fields = [(tr("Games"), f"{s['games']} ({s['wins']}W {s['losses']}L)"),
              (tr("Winrate"), f"{round(s['wins'] / s['games'] * 100)}%")]
    if s["lp"] is not None:
        fields.append(("LP", f"{s['lp']:+d}"))
    fields.append((tr("Beste champion"), f"{champ_name(champ)} ({bw}/{bn})"))
    fields.append((tr("Hoogtepunt"), f"{champ_name(top['champ'])} {top.get('k', 0)}/{top.get('d', 0)}/{top.get('a', 0)}"))
    if s["badges"]:
        fields.append((tr("Badges"), ", ".join(sorted({tr(BADGES[b][0]) for b in s["badges"] if b in BADGES}))))
    notify("week", tr("Jouw week in League"), "", color=0xC8AA6E, fields=fields, champ=champ)


# ---- Reserveplan: suggesties als je eigen picks niet kunnen ----------------------

def dmg_type(info):
    d = str((info.get("tacticalInfo") or {}).get("damageType") or "").lower()
    return "phys" if "phys" in d else "magic" if "magic" in d else "mixed"


def opgg_counters(opp_info, opp_cid, role):
    """OP.GG: {champion-id: winrate tegen deze tegenstander} (strong_counters)."""
    key = (opp_cid, role)
    hit = COUNTER_CACHE.get(key)
    if hit and time.time() - hit["t"] < (6 * 3600 if hit["data"] else 600):
        return hit["data"]
    data = {}
    try:
        OPGG.ensure()
        if "lol_get_champion_analysis" in (OPGG.tools or {}):
            for name in champion_variants(opp_info, opp_cid)[:2]:
                ok, body = OPGG.call("lol_get_champion_analysis", {
                    "game_mode": "ranked", "champion": name, "position": OPGG_POS[role], "lang": "en_US",
                    "desired_output_fields": ["data.strong_counters[].{champion_id,champion_name,counter_win_rate,"
                                              "my_win_rate,play,win,win_rate}"],
                    "client_app": f"FritzAutopilot/{APP_VERSION}"})
                _diag(DIAG_COUNTERS, name, OPGG_POS[role], body)
                lst = _find_key(parse_any(body), "strong_counters")
                for c in lst if isinstance(lst, list) else []:
                    if not isinstance(c, dict):
                        continue
                    try:
                        cid = int(c.get("champion_id"))
                    except (TypeError, ValueError):
                        continue
                    wr = c.get("counter_win_rate")
                    if not isinstance(wr, (int, float)) and isinstance(c.get("my_win_rate"), (int, float)):
                        mw = c["my_win_rate"] / 100 if c["my_win_rate"] > 1 else c["my_win_rate"]
                        wr = 1 - mw
                    if isinstance(wr, (int, float)):
                        wr = wr / 100 if wr > 1 else wr
                        if 0.2 <= wr <= 0.8:
                            data[cid] = round(wr, 4)
                if data or ok:
                    break
    except Exception:
        pass
    COUNTER_CACHE[key] = {"t": time.time(), "data": data}
    return data


# ---- Slim picken uit je picklijst -------------------------------------------------------
PICK_RANK_COST = 0.02      # zoveel winrate-punten 'kost' elke plek lager in je picklijst
PICK_SMART_MIN_GAIN = 0.015  # pas van je #1 afwijken als een ander duidelijk beter past
PICK_OPP_MIN_PROB = 0.40   # de lane-tegenstander telt pas mee als Fritz vrij zeker is van zijn rol


def smart_context(creds, s, me, role):
    """Wat er nu bekend is: teamgenoten per rol, tegenstanders met geschatte rol en je lane-tegenstander."""
    allies = {}
    for p in s.get("myTeam") or []:
        if not isinstance(p, dict) or p.get("cellId") == me:
            continue
        c = p.get("championId") or p.get("championPickIntent")
        r = LCU_ROLE.get(str(p.get("assignedPosition") or "").lower())
        if c and r:
            allies[r] = c
    their = [p for p in s.get("theirTeam") or [] if isinstance(p, dict) and p.get("championId")]
    infos = {p["championId"]: champ_info(creds, p["championId"]) for p in their}
    probs = {c: role_probs(c, i) for c, i in infos.items()}
    fixed = {p["championId"]: LCU_ROLE[str(p.get("assignedPosition")).lower()]
             for p in their if str(p.get("assignedPosition") or "").lower() in LCU_ROLE}
    est = assign_roles(probs, fixed) if probs else {}
    opp = next((c for c, r in est.items() if r == role and
                (c == OPP_PICK["cid"] or probs.get(c, {}).get(role, 0) >= PICK_OPP_MIN_PROB)), None)
    return {"allies": allies, "enemies": list(infos), "enemy_roles": est, "opp": opp}


def smart_pick_eval(creds, role, avail, ctx):
    """Kiest uit je beschikbare picks wie het best past. Geeft {choice, why, comfort, scores}."""
    opp, allies = ctx["opp"], ctx["allies"]
    if not opp and len(allies) < 2:
        return {"choice": avail[0], "comfort": True,
                "why": tr("nog te weinig bekend over beide teams, dus je #1")}
    oinfo = champ_info(creds, opp) if opp else {}
    counters = opgg_counters(oinfo, opp, role) if opp else {}
    a_dmg = [dmg_type(champ_info(creds, c)) for c in allies.values()]
    ad_share = (sum(1 if d == "phys" else 0.5 if d == "mixed" else 0 for d in a_dmg) / len(a_dmg)) if a_dmg else 0.5
    rows = []
    for i, cid in enumerate(avail[:5]):
        info = champ_info(creds, cid)
        name = champ_name(cid, info.get("name"))
        score, why = -PICK_RANK_COST * i, []
        ov = opgg_overview(info, cid, role)
        if opp:
            wr = counters.get(cid)
            if wr is None:
                wr = (ov.get("vs") or {}).get(opp)
            if wr is None:
                wr = fetch_matchup(info, cid, role, oinfo, opp, tips=False).get("wr")
            if wr is not None:
                score += wr - 0.5
                if wr >= 0.515:
                    why.append(tr("sterk tegen {p0} ({p1:.0%})", p0=champ_name(opp), p1=wr))
                elif wr <= 0.475:
                    why.append(tr("lastig tegen {p0} ({p1:.0%})", p0=champ_name(opp), p1=wr))
            rec = own_record(lambda g, c=cid: g.get("champ") == c and g.get("opp") == opp)
            n = rec["w"] + rec["l"]
            if n >= 3:
                score += ((rec["w"] + 1) / (n + 2) - 0.5) * 0.15
                if rec["w"] / n >= 0.6:
                    why.append(tr("jij won {p0} van {p1} keer tegen {p2}", p0=rec["w"], p1=n, p2=champ_name(opp)))
        if len(a_dmg) >= 2:
            d = dmg_type(info)
            if ad_share >= 0.75 and d == "magic":
                score += 0.03
                why.append(tr("je team heeft vooral AD, {p0} brengt AP", p0=name))
            elif ad_share <= 0.25 and d == "phys":
                score += 0.03
                why.append(tr("je team heeft vooral AP, {p0} brengt AD", p0=name))
            elif (ad_share >= 0.75 and d == "phys") or (ad_share <= 0.25 and d == "magic"):
                score -= 0.01
        syn = [(r, a, (ov.get("syn") or {}).get(r, {}).get(a)) for r, a in allies.items()]
        syn = [(r, a, w) for r, a, w in syn if w is not None]
        if syn:
            avg = sum(w for _, _, w in syn) / len(syn)
            score += (avg - 0.5) * 0.5
            best = max(syn, key=lambda x: x[2])
            if best[2] >= 0.525:
                why.append(tr("goede combinatie met {p0} ({p1:.0%})", p0=champ_name(best[1]), p1=best[2]))
        rows.append({"id": cid, "name": name, "score": round(score, 4), "why": why, "rank": i + 1})
    if not rows:
        return {"choice": avail[0], "comfort": True, "why": tr("geen gegevens")}
    comfort = rows[0]
    best = max(rows, key=lambda r: r["score"])
    if best is comfort or best["score"] - comfort["score"] < PICK_SMART_MIN_GAIN:
        best = comfort
    basis = []
    if opp:
        basis.append(tr("tegenstander {p0}", p0=champ_name(opp)))
    if allies:
        basis.append(tr("{p0} teamgenoten bekend", p0=len(allies)))
    if best is comfort:
        why = "; ".join(comfort["why"][:2]) or tr("niemand anders past duidelijk beter")
    else:
        why = "; ".join(best["why"][:2]) or tr("past beter bij deze teams")
    return {"choice": best["id"], "comfort": False, "why": why + (" · " + ", ".join(basis) if basis else ""),
            "scores": [{"id": r["id"], "name": r["name"], "score": r["score"], "why": r["why"][:2]} for r in rows]}


def suggest_picks(bot, creds, s, all_actions, me, role):
    """Top 3 champions uit je eigen pool die nu kunnen, met de reden erbij."""
    allies = [p for p in s.get("myTeam") or [] if isinstance(p, dict) and p.get("cellId") != me]
    taken = set(bot.banned_ids(s, all_actions))
    taken |= {a.get("championId") for a in all_actions
              if a.get("type") == "pick" and a.get("completed") and a.get("actorCellId") != me}
    for p in allies:
        taken |= {p.get("championId"), p.get("championPickIntent")}
    taken -= {0, None}

    pool = {}

    def entry(cid):
        return pool.setdefault(cid, {"n": 0, "w": 0, "pts": 0, "pref": False})

    for g in GAMEBOOK.games:
        if g.get("role") == role and g.get("champ"):
            e = entry(g["champ"])
            e["n"] += 1
            e["w"] += 1 if g.get("win") else 0
    for r in ROLES:
        for cid, _ in pick_list(r):
            entry(cid)["pref"] = True
    st, mast = lcu_request(creds, "GET", "/lol-champion-mastery/v1/local-player/champion-mastery")
    if st == 200 and isinstance(mast, list):
        for m in sorted((m for m in mast if isinstance(m, dict) and m.get("championId")),
                        key=lambda m: -(m.get("championPoints") or 0))[:40]:
            entry(m["championId"])["pts"] = m.get("championPoints") or 0

    their = [p for p in s.get("theirTeam") or [] if isinstance(p, dict) and p.get("championId")]
    infos = {p["championId"]: champ_info(creds, p["championId"]) for p in their}
    probs = {c: role_probs(c, i) for c, i in infos.items()}
    fixed = {p["championId"]: LCU_ROLE[str(p.get("assignedPosition")).lower()]
             for p in their if str(p.get("assignedPosition") or "").lower() in LCU_ROLE}
    est = assign_roles(probs, fixed) if probs else {}
    opp = next((c for c, r in est.items() if r == role and probs.get(c, {}).get(role, 0) >= MATCHUP_MIN_PROB), None)
    counters = opgg_counters(infos[opp], opp, role) if opp else {}

    team = [dmg_type(champ_info(creds, c)) for c in
            (p.get("championId") or p.get("championPickIntent") for p in allies) if c]
    phys, magic = team.count("phys"), team.count("magic")

    out = []
    for cid, e in pool.items():
        if cid in taken or (bot.pickable and cid not in bot.pickable):
            continue
        info = champ_info(creds, cid)
        if not info:
            continue
        fit = role_probs(cid, info).get(role, 0)
        if fit < 0.12 and e["n"] < 2:
            continue
        score, reasons = 0.0, []
        if e["n"]:
            score += ((e["w"] + 1) / (e["n"] + 2) - 0.5) * 0.7 + min(e["n"], 10) / 40
            if e["n"] >= 2 and e["w"] * 2 >= e["n"]:
                reasons.append(tr("jij: {p0}W {p1}L als {p2}", p0=e["w"], p1=e["n"] - e["w"], p2=ROLE_NL[role]))
        score += min(fit, 0.8) / 0.8 * 0.2
        if e["pts"]:
            score += min(math.log10(e["pts"] + 1) / 6, 1) * 0.15
        if e["pref"]:
            score += 0.08
        cwr = counters.get(cid)
        if cwr is not None:
            score += (cwr - 0.5) * 0.6
            if cwr >= 0.51:
                reasons.append(tr("sterk tegen {p0} ({p1:.0%})", p0=champ_name(opp), p1=cwr))
        d = dmg_type(info)
        if phys >= 3 and d == "magic":
            score += 0.1
            reasons.append(tr("je team mist AP-schade"))
        elif magic >= 3 and d == "phys":
            score += 0.1
            reasons.append(tr("je team mist AD-schade"))
        if not reasons:
            if e["pts"] >= 50000:
                reasons.append(tr("veel ervaring ({p0}k punten)", p0=e["pts"] // 1000))
            elif fit >= 0.3:
                reasons.append(tr("past goed als {p0}", p0=ROLE_NL[role]))
            else:
                reasons.append(tr("uit je eigen pool"))
        out.append({"id": cid, "name": champ_name(cid, info.get("name")), "score": round(score, 3),
                    "reason": " · ".join(reasons[:2])})
    out.sort(key=lambda x: -x["score"])
    return out[:3], opp


def start_suggest(bot, creds, s, all_actions, me):
    if bot.suggest_started:
        return
    bot.suggest_started = True
    role = bot.role or DEFAULT_ROLE

    def run():
        try:
            items, opp = suggest_picks(bot, creds, s, all_actions, me, role)
        except Exception:
            items = []
        sug = "\n".join(f"• **{i['name']}** – {i['reason']}" for i in items)
        notify("action", tr("Kies zelf je champion"),
               tr("Geen van je picks voor {p0} is beschikbaar.", p0=ROLE_NL[role])
               + (("\n\n" + tr("Suggesties:") + "\n" + sug) if items else ""), 0xF0B232)
        if not items:
            return
        UI.set(suggest={"role": role, "items": items})
        log(tr("Suggesties voor {p0}: {p1}. Klik er een aan in het Live-tabblad om hem te hoveren; locken doe je zelf.",
               p0=ROLE_NL[role], p1=", ".join(f"{i['name']} ({i['reason']})" for i in items)),
            cat="pick", kind="hl")

    threading.Thread(target=run, daemon=True).start()


def cs_extras(bot, creds, sess, view):
    """Extra's naast de bot: matchup-kaart en hoveren op jouw verzoek (klik op een suggestie)."""
    try:
        cs_update_matchup(bot, creds, view)
    except Exception:
        pass
    try:
        cs_update_intel(bot, creds, view)
    except Exception:
        pass
    try:
        cs_update_bans(bot, creds, view, sess)
    except Exception:
        pass
    cid, bot.manual_hover = bot.manual_hover, None
    if not cid:
        return
    me = sess.get("localPlayerCellId")
    acts = [a for g in sess.get("actions") or [] for a in g if isinstance(a, dict)]
    act = next((a for a in acts if a.get("actorCellId") == me and a.get("type") == "pick"
                and not a.get("completed")), None)
    if not act:
        return
    st, _ = lcu_request(creds, "PATCH", f"/lol-champ-select/v1/session/actions/{act['id']}", {"championId": cid})
    if st in OK:
        log(tr("{p0} gehoverd op jouw verzoek. Locken doe je zelf.", p0=champ_name(cid)), cat="pick", kind="info")
    else:
        log(tr("Hoveren van {p0} lukte niet (status {p1}).", p0=champ_name(cid), p1=st), cat="pick", kind="warn")


# ---- LP-verloop ------------------------------------------------------------------

def _load_lp():
    try:
        data = json.loads(LP_FILE.read_text(encoding="utf-8"))
        return [p for p in data if isinstance(p, dict) and isinstance(p.get("abs"), int) and (p.get("lp") or 0) >= 0] \
            if isinstance(data, list) else []
    except (OSError, ValueError):
        return []


LP_HIST = _load_lp()
_lp_lock = threading.Lock()


def record_lp(rank):
    """Slaat je Solo/Duo-stand op als die veranderd is (voor de LP-grafiek)."""
    if not valid_rank(rank):
        return
    a = lp_abs(rank["tier"], rank.get("division"), rank.get("lp"))
    if a is None:
        return
    with _lp_lock:
        last = LP_HIST[-1] if LP_HIST else None
        if last and last["abs"] == a and last["tier"] == rank["tier"] and last.get("div") == rank.get("division"):
            return
        LP_HIST.append({"t": int(time.time()), "tier": rank["tier"], "div": rank.get("division") or "",
                        "lp": rank.get("lp") or 0, "abs": a})
        del LP_HIST[:-3000]
        write_safely(LP_FILE, json.dumps(LP_HIST))


def fetch_rank(creds):
    st, data = lcu_request(creds, "GET", "/lol-ranked/v1/current-ranked-stats")
    return parse_solo(data) if st == 200 else None


# ---- Rapportkaart na de game -------------------------------------------------------

def parse_eog(d):
    """Jouw stats uit /lol-end-of-game/v1/eog-stats-block (meteen na de game beschikbaar)."""
    if not isinstance(d, dict):
        return None
    lp = d.get("localPlayer") or {}
    st = lp.get("stats") or {}
    low = {str(k).lower(): v for k, v in st.items()} if isinstance(st, dict) else {}

    def g(*keys):
        for k in keys:
            v = low.get(k.lower())
            if isinstance(v, (int, float)) and not isinstance(v, bool):
                return v
        return None

    k = g("CHAMPIONS_KILLED", "kills")
    dur = d.get("gameLength") or d.get("gameDuration") or 0
    if isinstance(dur, (int, float)) and dur > 20000:
        dur /= 1000
    if k is None or not lp.get("championId") or dur < 60:
        return None
    win = None
    for t in d.get("teams") or []:
        if isinstance(t, dict) and t.get("isPlayerTeam"):
            win = bool(t.get("isWinningTeam"))
    if win is None and g("WIN", "win") is not None:
        win = bool(g("WIN", "win"))
    return {"id": d.get("gameId"), "champ": lp["championId"], "win": win, "k": k,
            "d": g("NUM_DEATHS", "deaths") or 0, "a": g("ASSISTS", "assists") or 0,
            "cs": (g("MINIONS_KILLED", "totalMinionsKilled") or 0) + (g("NEUTRAL_MINIONS_KILLED", "neutralMinionsKilled") or 0),
            "vision": g("VISION_SCORE", "visionScore"), "dmg": g("TOTAL_DAMAGE_DEALT_TO_CHAMPIONS", "totalDamageDealtToChampions"),
            "multi": g("LARGEST_MULTI_KILL", "largestMultiKill"), "dur": int(dur)}


# ---- Eindscherm: alle tien spelers met de echte stats uit de client ----
POST_STATS = {
    "k": ("CHAMPIONS_KILLED", "kills"), "d": ("NUM_DEATHS", "deaths"), "a": ("ASSISTS", "assists"),
    "cs_lane": ("MINIONS_KILLED", "totalMinionsKilled"), "cs_jg": ("NEUTRAL_MINIONS_KILLED", "neutralMinionsKilled"),
    "cs_enemy_jg": ("NEUTRAL_MINIONS_KILLED_ENEMY_JUNGLE", "neutralMinionsKilledEnemyJungle"),
    "gold": ("GOLD_EARNED", "goldEarned"), "dmg": ("TOTAL_DAMAGE_DEALT_TO_CHAMPIONS", "totalDamageDealtToChampions"),
    "taken": ("TOTAL_DAMAGE_TAKEN", "totalDamageTaken"), "mitig": ("TOTAL_DAMAGE_SELF_MITIGATED", "damageSelfMitigated"),
    "heal": ("TOTAL_HEAL", "totalHeal"), "turret": ("TOTAL_DAMAGE_DEALT_TO_TURRETS", "damageDealtToTurrets"),
    "build": ("TOTAL_DAMAGE_DEALT_TO_BUILDINGS", "damageDealtToBuildings"),
    "obj": ("TOTAL_DAMAGE_DEALT_TO_OBJECTIVES", "damageDealtToObjectives"), "vision": ("VISION_SCORE", "visionScore"),
    "wards": ("WARD_PLACED", "wardsPlaced"), "wk": ("WARD_KILLED", "wardsKilled"), "cc": ("TIME_CCING_OTHERS", "timeCCingOthers"),
    "towers": ("TURRETS_KILLED", "turretKills"), "level": ("LEVEL", "champLevel"), "multi": ("LARGEST_MULTI_KILL", "largestMultiKill"),
}
DUEL_ROWS = {
    "JUNGLE": ["cs_jg", "cs_enemy_jg", "obj", "kp", "dmg", "gold", "vision", "taken"],
    "UTILITY": ["vision", "wards", "wk", "cc", "kp", "heal", "dmg", "taken"],
    None: ["dmg", "gold", "cs", "turret", "obj", "kp", "vision", "taken"],
}
POST_LABELS = {"dmg": "Schade aan champions", "gold": "Goud verdiend", "cs": "CS", "turret": "Schade aan torens",
               "obj": "Schade aan objectives", "kp": "Kill participation", "vision": "Vision score",
               "taken": "Schade opgevangen", "cs_jg": "Monsters gedood", "cs_enemy_jg": "Counter-jungle (camps)",
               "wards": "Wards geplaatst", "wk": "Wards opgeruimd", "cc": "CC op tegenstanders (s)", "heal": "Healing",
               "mitig": "Schade tegengehouden"}


def _stat_get(stats, keys):
    low = {str(k).lower(): v for k, v in (stats or {}).items()}
    for k in keys:
        v = low.get(k.lower())
        if isinstance(v, (int, float)) and not isinstance(v, bool):
            return v
    return None


def post_players(d):
    """Alle spelers uit het eindscherm (eog-stats-block), met genormaliseerde stats."""
    out = []
    for t in (d or {}).get("teams") or []:
        if not isinstance(t, dict):
            continue
        for p in t.get("players") or []:
            if not isinstance(p, dict) or not p.get("championId"):
                continue
            st = {k: _stat_get(p.get("stats"), keys) or 0 for k, keys in POST_STATS.items()}
            if not st["turret"]:
                st["turret"] = st["build"]
            st["cs"] = st["cs_lane"] + st["cs_jg"]
            pos = str(p.get("detectedTeamPosition") or p.get("selectedPosition") or "").lower()
            out.append({"team": "mine" if t.get("isPlayerTeam") else "theirs", "champ": int(p["championId"]),
                        "name": p.get("riotIdGameName") or p.get("gameName") or p.get("summonerName") or "",
                        "me": bool(p.get("isLocalPlayer")), "role": LCU_ROLE.get(pos) or ROLE_MEMORY.get(int(p["championId"])),
                        "items": [i for i in p.get("items") or [] if isinstance(i, int) and i], "st": st})
    return out


def post_details(players, my_champ, win):
    """Duel met je lane-tegenstander, je plek in de game en je hoogtepunten."""
    if len(players) < 6:
        return None
    me = next((p for p in players if p["me"]), None) or next((p for p in players if p["team"] == "mine" and p["champ"] == my_champ), None)
    if not me:
        return None
    me["me"] = True
    kills = {t: sum(p["st"]["k"] for p in players if p["team"] == t) or 1 for t in ("mine", "theirs")}
    for p in players:
        p["st"]["kp"] = round((p["st"]["k"] + p["st"]["a"]) / kills[p["team"]] * 100)
    team_dmg = sum(p["st"]["dmg"] for p in players if p["team"] == "mine") or 1
    team_gold = sum(p["st"]["gold"] for p in players if p["team"] == "mine") or 1
    # prestatiescore: hoe verhoudt iedereen zich tot de beste in de game, per onderdeel
    weights = {"kda": .22, "dmg": .2, "kp": .15, "gold": .13, "vision": .1, "obj": .1, "taken": .05, "cc": .05}
    for p in players:
        p["st"]["kda"] = round((p["st"]["k"] + p["st"]["a"]) / max(p["st"]["d"], 1), 2)
    maxes = {k: max(p["st"].get(k, 0) for p in players) or 1 for k in weights}
    for p in players:
        sc = sum(w * min(1, p["st"].get(k, 0) / maxes[k]) for k, w in weights.items())
        if (p["team"] == "mine") == bool(win):
            sc += .06
        p["score"] = round(min(10, sc * 10 / .9), 1)
    ranked = sorted(players, key=lambda p: -p["score"])
    for i, p in enumerate(ranked):
        p["rank"] = i + 1
    opp = next((p for p in players if p["team"] == "theirs" and me["role"] and p["role"] == me["role"]), None)
    rows = []
    if opp:
        for k in DUEL_ROWS.get(me["role"], DUEL_ROWS[None]):
            a_, b_ = me["st"].get(k, 0), opp["st"].get(k, 0)
            if a_ or b_:
                rows.append({"k": k, "label": tr(POST_LABELS[k]), "me": a_, "opp": b_})
    # hoogtepunten: waar jij de beste was (van de game of van je team)
    hl = []
    for k in ("dmg", "gold", "cs", "vision", "turret", "obj", "taken", "heal", "cc", "cs_enemy_jg", "wk", "kp"):
        v = me["st"].get(k, 0)
        if not v:
            continue
        if v >= max(p["st"].get(k, 0) for p in players):
            hl.append({"k": k, "label": tr(POST_LABELS[k]), "v": v, "scope": "game"})
        elif v >= max(p["st"].get(k, 0) for p in players if p["team"] == "mine"):
            hl.append({"k": k, "label": tr(POST_LABELS[k]), "v": v, "scope": "team"})
    hl.sort(key=lambda h: h["scope"] != "game")
    board = {t: [{"champ": p["champ"], "champ_name": champ_name(p["champ"]), "name": p["name"], "role": p["role"], "me": p["me"], "k": p["st"]["k"],
                  "d": p["st"]["d"], "a": p["st"]["a"], "cs": p["st"]["cs"], "gold": p["st"]["gold"], "dmg": p["st"]["dmg"],
                  "level": p["st"]["level"] or 18, "score": p["score"], "rank": p["rank"], "items": p["items"][:7]}
                 for p in sorted((x for x in players if x["team"] == t), key=lambda x: ROLES.index(x["role"]) if x["role"] in ROLES else 9)]
             for t in ("mine", "theirs")}
    return {"board": board, "dmg_max": max(p["st"]["dmg"] for p in players), "rank": me["rank"], "score": me["score"],
            "mvp": me["rank"] == 1, "team_best": all(me["score"] >= p["score"] for p in players if p["team"] == "mine"),
            "opp": {"champ": opp["champ"], "name": champ_name(opp["champ"]), "score": opp["score"], "rank": opp["rank"]} if opp else None,
            "duel": rows, "won": sum(1 for r in rows if r["me"] > r["opp"]), "highlights": hl[:6],
            "share": {"dmg": round(me["st"]["dmg"] / team_dmg * 100), "gold": round(me["st"]["gold"] / team_gold * 100),
                      "kp": me["st"]["kp"]}}


def game_rates(g):
    mins = (g.get("dur") or 0) / 60
    if mins < 5 or g.get("cs") is None:
        return None
    return {"kda": (g.get("k", 0) + g.get("a", 0)) / max(g.get("d", 0), 1), "cs_min": g["cs"] / mins,
            "vis_min": (g.get("vision") or 0) / mins, "dmg_min": (g.get("dmg") or 0) / mins}


def compare_stats(champ, role, exclude_id):
    """Je gemiddelde: op deze champion (≥3 games), anders in deze rol, anders alles."""
    for base, pred in (("champ", lambda g: g.get("champ") == champ),
                       ("role", lambda g: bool(role) and g.get("role") == role),
                       ("all", lambda g: True)):
        rows = [r for r in (game_rates(g) for g in GAMEBOOK.games if g.get("id") != exclude_id and pred(g)) if r]
        if len(rows) >= 3 or (base == "all" and rows):
            avg = {k: round(sum(r[k] for r in rows) / len(rows), 2) for k in rows[0]}
            return dict(avg, base=base, n=len(rows))
    return None


def make_report(g, p):
    dur = max(int(g.get("dur") or 0), 1)
    mins = dur / 60
    champ = g.get("champ") or p.get("champ")
    role = p.get("role") or g.get("role")
    k, d, a = g.get("k", 0), g.get("d", 0), g.get("a", 0)
    rep = {"id": g.get("id") or int(p["ended"]), "t": int(time.time()), "champ": champ, "name": champ_name(champ),
           "role": role, "win": g.get("win"), "k": k, "d": d, "a": a, "kda": round((k + a) / max(d, 1), 2),
           "cs": g.get("cs"), "cs_min": round(g["cs"] / mins, 1) if g.get("cs") is not None else None,
           "vision": g.get("vision"), "vis_min": round(g["vision"] / mins, 2) if g.get("vision") is not None else None,
           "dmg": g.get("dmg"), "dmg_min": round(g["dmg"] / mins) if g.get("dmg") is not None else None,
           "dur": dur, "queue": SR_QUEUES.get(p.get("queue"), ""),
           "lp": None, "lp_state": "pending" if p.get("queue") == 420 and p.get("rank") else "none",
           "rank": None, "change": None}
    rep["cmp"] = compare_stats(champ, role, g.get("id"))
    rep["badges"] = game_badges(g)
    if g.get("win") and win_streak_end([x for x in GAMEBOOK.games if x.get("id") != g.get("id")] + [g]):
        rep["badges"].append("streak5")
    rep["gold"] = None
    return rep


class PostGame:
    """Maakt na elke game een rapportkaart (stats vs je eigen gemiddelde + LP-verandering)."""

    def __init__(self):
        self.cur = None
        self.pending = None
        self.last_try = 0.0

    def game_started(self, creds):
        if self.cur is not None:
            return
        try:
            qid = get_queue_id(creds)
        except Exception:
            qid = None
        cs = UI.s.get("cs") or {}
        me = next((p for p in cs.get("mine") or [] if p.get("me")), {})
        UI.set(report=None, post_state=None)           # rapport van de vorige game hoort niet bij deze
        self.cur = {"start": time.time(), "queue": qid, "rank": (lambda r: r if valid_rank(r) else None)(fetch_rank(creds)) if qid == 420 else None,
                    "champ": UI.s.get("my_champ") or me.get("champ"), "role": me.get("role")}
        try:
            send_game_tips()
        except Exception:
            pass

    def game_ended(self):
        if self.cur is not None:
            self.pending = dict(self.cur, ended=time.time(), report=None)
            self.cur = None
            UI.set(post_state={"state": "waiting"})

    def give_up(self, why):
        """Geen rapportkaart voor deze game: zeg dat in het eindscherm (in plaats van eindeloos te laden)."""
        UI.set(post_state={"state": "none", "why": why})

    def tick(self, creds):
        p = self.pending
        if not p or time.time() - self.last_try < 3:
            return
        self.last_try = time.time()
        if time.time() - p["ended"] > 300:
            if p["report"] is None:
                self.give_up(tr("League gaf geen eindscherm-gegevens voor deze game."))
            return self.finish()
        if p["report"] is None:
            st, d = lcu_request(creds, "GET", "/lol-end-of-game/v1/eog-stats-block")
            g = parse_eog(d) if st == 200 else None
            eog_players = post_players(d) if g else []
            if g and p.get("champ") and g["champ"] != p["champ"]:
                g = None
            if g is None:                                     # anders: uit de match history
                g = next((x for x in reversed(GAMEBOOK.games) if (x.get("t") or 0) >= p["start"] - 900
                          and x.get("cs") is not None and (not p.get("champ") or x.get("champ") == p["champ"])), None)
            if g is None:
                if time.time() - p["ended"] > 45:
                    self.give_up(tr("League heeft (nog) geen eindscherm-gegevens voor deze game. Komen ze alsnog, dan verschijnt je rapportkaart vanzelf."))
                return
            if (g.get("dur") or 0) < 240 and p.get("queue") in SR_QUEUES:
                self.pending = None                           # remake: geen rapport
                self.give_up(tr("Remake: voor deze game maakt Fritz geen rapportkaart."))
                return
            p["report"] = make_report(g, p)
            UI.set(post_state={"state": "done"})
            try:
                p["report"]["post"] = post_details(eog_players, g.get("champ"), g.get("win")) if eog_players else None
            except Exception:
                p["report"]["post"] = None
            threading.Thread(target=self.gold_job, args=(creds, p["report"]), daemon=True).start()
        rep = p["report"]
        if rep["lp_state"] == "pending":
            rank = fetch_rank(creds)
            old = p["rank"]
            if valid_rank(rank):
                a = lp_abs(rank["tier"], rank["division"], rank["lp"])
                b = lp_abs(old["tier"], old["division"], old["lp"])
                if a is not None and b is not None and (a != b or time.time() - p["ended"] > 90):
                    rep.update(lp=a - b, lp_state="done", rank=rank_text(rank))
                    if (rank["tier"], rank["division"]) != (old["tier"], old["division"]):
                        up = a > b
                        rep["change"] = {"kind": "promo" if up else "demo",
                                         "text": tr("Promotie naar {p0}!" if up else "Gedegradeerd naar {p0}.",
                                                    p0=rank_text(rank).split(" · ")[0])}
                    record_lp(rank)
            elif time.time() - p["ended"] > 120:
                rep["lp_state"] = "none"
        UI.set(report=rep)
        if rep["lp_state"] != "pending":
            self.finish()

    def gold_job(self, creds, rep):
        """Goudgrafiek ophalen (de tijdlijn staat er soms pas na een minuut). Tot die er is (of als hij er
        niet komt, zoals bij custom games) de grafiek die Fritz tijdens de game zelf bijhield."""
        approx = tracked_gold_graph()
        if approx and not rep.get("gold"):
            rep["gold"] = approx
            if (UI.s.get("report") or {}).get("id") == rep["id"]:
                UI.set(report=dict(rep))
        for _ in range(8):
            try:
                gold = fetch_gold_graph(creds, rep["id"])
            except Exception:
                gold = None
            if gold:
                rep["gold"] = gold
                gmin = min(gold["diff"])
                rec = next((x for x in GAMEBOOK.games if x.get("id") == rep["id"]), None)
                if rec is not None:
                    rec["gold_min"] = gmin
                    GAMEBOOK.save()
                if rep.get("win") and gmin <= -5000 and "comeback" not in rep["badges"]:
                    rep["badges"].append("comeback")
                rep["gold_state"] = "done"
                if (SETTINGS.get("last_report") or {}).get("id") == rep["id"]:
                    SETTINGS["last_report"] = rep
                    save_settings()
                if (UI.s.get("report") or {}).get("id") == rep["id"]:
                    UI.set(report=dict(rep))
                return
            time.sleep(20)
        rep["gold_state"] = "none" if not rep.get("gold") else "approx"     # geen tijdlijn van League
        if (UI.s.get("report") or {}).get("id") == rep["id"]:
            UI.set(report=dict(rep))

    def finish(self):
        rep = self.pending and self.pending.get("report")
        self.pending = None
        if rep:
            if rep["lp_state"] == "pending":
                rep["lp_state"] = "none"
            SETTINGS["last_report"] = rep
            save_settings()
            UI.set(report=rep)
            notify_report(rep)


POSTGAME = PostGame()


# ---- Meldingen op Discord (webhook) -----------------------------------------------
NOTIFY_EVENTS = ("accept", "action", "report", "tips", "week")
DISCORD_WEBHOOK_RE = re.compile(r"^https://(?:(?:ptb|canary)\.)?discord(?:app)?\.com/api/webhooks/\d{5,25}/[\w-]{20,120}/?$")
NOTIFY_STATE = {"last": None}             # laatste verzendpoging (voor Instellingen)
CHAMP_ICON_URL = "https://raw.communitydragon.org/latest/plugins/rcp-be-lol-game-data/global/default/v1/champion-icons/{}.png"


def notify_cfg():
    n = SETTINGS.get("notify") if isinstance(SETTINGS.get("notify"), dict) else {}
    ev = n.get("events") if isinstance(n.get("events"), dict) else {}
    url = n.get("url") if isinstance(n.get("url"), str) and DISCORD_WEBHOOK_RE.match(n.get("url") or "") else ""
    return {"url": url, "on": bool(n.get("on", True)), "events": {k: bool(ev.get(k, True)) for k in NOTIFY_EVENTS}}


def _post_discord(url, payload):
    """Stuurt één bericht naar de webhook. Geeft (ok, uitleg)."""
    data = json.dumps(payload).encode()
    for attempt in range(2):
        req = urllib.request.Request(url, data=data, method="POST", headers={
            "Content-Type": "application/json", "User-Agent": f"DiscordBot (https://github.com, {APP_VERSION}) FritzAutopilot"})
        try:
            with urllib.request.urlopen(req, timeout=8) as r:
                r.read()
            res = (True, "ok")
        except urllib.error.HTTPError as e:
            if e.code == 429 and attempt == 0:                 # te snel: even wachten en nog één keer
                try:
                    wait = float(json.loads(e.read() or b"{}").get("retry_after") or 1)
                except (ValueError, AttributeError):
                    wait = 1.0
                time.sleep(min(wait, 5))
                continue
            res = (False, tr("Discord weigert de webhook (HTTP {p0}). Klopt de link nog?", p0=e.code)
                   if e.code in (401, 403, 404) else f"HTTP {e.code}")
        except Exception as e:
            res = (False, tr("Geen verbinding met Discord ({p0}).", p0=e.__class__.__name__))
        NOTIFY_STATE["last"] = {"t": int(time.time()), "ok": res[0], "msg": res[1]}
        return res
    return False, "HTTP 429"


def notify(event, title, text="", color=0xC8AA6E, fields=None, champ=None, wait=False, footer=None):
    """Bericht op je Discord-kanaal, als je dat in Instellingen aanzette."""
    cfg = notify_cfg()
    if not cfg["url"] or (event != "test" and not (cfg["on"] and cfg["events"].get(event))):
        return None
    embed = {"title": str(title)[:256], "color": int(color),
             "footer": {"text": (footer + " · " if footer else "") + "Fritz Autopilot"},
             "timestamp": datetime.now().astimezone().isoformat()}
    if text:
        embed["description"] = str(text)[:3500]
    if fields:
        embed["fields"] = [{"name": str(n)[:256], "value": str(v)[:1024] or "–", "inline": True} for n, v in fields][:12]
    if champ:
        embed["thumbnail"] = {"url": CHAMP_ICON_URL.format(int(champ))}
    payload = {"username": "Fritz Autopilot", "embeds": [embed], "allowed_mentions": {"parse": []}}
    if wait:
        return _post_discord(cfg["url"], payload)
    threading.Thread(target=_post_discord, args=(cfg["url"], payload), daemon=True).start()
    return None


def notify_payload():
    cfg = notify_cfg()
    hint = ("…/" + cfg["url"].rstrip("/").rsplit("/", 1)[-1][-6:]) if cfg["url"] else ""
    return {"set": bool(cfg["url"]), "hint": hint, "on": cfg["on"], "events": cfg["events"], "last": NOTIFY_STATE["last"]}


def notify_report(rep):
    """Rapportkaart als Discord-bericht."""
    if not rep:
        return
    lp = ""
    if rep.get("lp") is not None:
        lp = f"{'+' if rep['lp'] >= 0 else '−'}{abs(rep['lp'])} LP"
    title = f"{tr('Winst') if rep.get('win') else tr('Verlies')} · {rep.get('name')}" + (f" · {lp}" if lp else "")
    c = rep.get("cmp") or {}

    def val(k, d):
        v = rep.get(k)
        if v is None:
            return "–"
        s = f"{v:.{d}f}"
        if c.get(k) is not None:
            diff = v - c[k]
            s += f"  ({'▲ +' if diff >= 0 else '▼ −'}{abs(diff):.{d}f})"
        return s

    fields = [("KDA", f"{rep.get('k')}/{rep.get('d')}/{rep.get('a')} · {val('kda', 2)}"),
              ("CS/min", val("cs_min", 1)), (tr("Vision/min"), val("vis_min", 2)), (tr("Schade/min"), val("dmg_min", 0))]
    if rep.get("rank"):
        fields.append((tr("Rang"), rep["rank"]))
    text = rep["change"]["text"] if rep.get("change") else ""
    foot = tr("▲▼ = verschil met je gemiddelde ({p0} games)", p0=c.get("n")) if c else None
    notify("report", title, text, 0x3DDC97 if rep.get("win") else 0xE84057, fields, champ=rep.get("champ"), footer=foot)


# ---- Lettertype van het dashboard ------------------------------------------------
FONT_IDS = ("classic", "rift", "elegant", "modern", "esports", "scifi", "strak", "rond")


class DashboardHandler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def send(self, code, body=b"", ctype="application/json"):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "max-age=86400" if ctype.startswith("image/") else "no-store")
        self.end_headers()
        self.wfile.write(body)

    def send_video(self, src, ctype="video/webm"):
        """Video met ondersteuning voor 'Range'. Leest in stukjes van schijf (niet alles in het geheugen)."""
        try:
            total = src.stat().st_size if isinstance(src, Path) else len(src)
        except OSError:
            return self.send(404)
        start, end, code = 0, total - 1, 200
        m = re.match(r"bytes=(\d*)-(\d*)$", (self.headers.get("Range") or "").strip())
        if m and (m.group(1) or m.group(2)):
            if m.group(1):
                start = int(m.group(1))
                end = min(int(m.group(2)), total - 1) if m.group(2) else total - 1
            else:
                start = max(0, total - int(m.group(2)))
            if start > end:
                self.send_response(416)
                self.send_header("Content-Range", f"bytes */{total}")
                self.end_headers()
                return
            code = 206
        try:
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Accept-Ranges", "bytes")
            self.send_header("Content-Length", str(end - start + 1))
            if code == 206:
                self.send_header("Content-Range", f"bytes {start}-{end}/{total}")
            self.send_header("Cache-Control", "no-store")    # staat al op schijf; browser hoeft niet te bewaren
            self.end_headers()
            if isinstance(src, Path):
                with open(src, "rb") as f:
                    f.seek(start)
                    left = end - start + 1
                    while left > 0:
                        chunk = f.read(min(256 * 1024, left))
                        if not chunk:
                            break
                        self.wfile.write(chunk)
                        left -= len(chunk)
            else:
                self.wfile.write(src[start:end + 1])
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
            pass                                  # browser heeft het verzoek afgebroken

    def do_GET(self):
        path, _, query = self.path.partition("?")
        if path == "/":
            page = DASHBOARD_HTML
            if IS_TEST:
                page = (page.replace("<title>Fritz Autopilot</title>", "<title>Fritz Autopilot TEST</title>")
                        .replace("Vibecode beta v__VERSION__", "Vibecode beta v__VERSION__ · TEST"))
            html = (page.replace("__TOKEN__", UI_TOKEN).replace("__VERSION__", APP_VERSION)
                    .replace("__LANG__", LANG).replace("__LANGS__", json.dumps(LANGUAGES))
                    .replace("__I18N__", json.dumps(I18N.get(LANG) or {}, ensure_ascii=False).replace("</", "<\\/"))
                    .replace("__TRKEYS__", json.dumps(UI_TEMPLATES, ensure_ascii=False))
                    .replace("__FONT__", SETTINGS.get("font") if SETTINGS.get("font") in FONT_IDS else "classic"))
            self.send(200, html.encode("utf-8"),
                      "text/html; charset=utf-8")
        elif path == "/api/state":
            UI.last_poll = time.time()
            try:
                since = int(parse_qs(query).get("since", ["0"])[0])
            except ValueError:
                since = 0
            self.send(200, json.dumps(UI.snapshot(since)).encode())
        elif path in ("/favicon.png", "/app-icon.png"):
            self.send(200, APP_ICON_PNG, "image/png")
        elif path == "/favicon.ico":
            self.send(200, make_ico(APP_ICON_PNG), "image/x-icon")
        elif path == "/manifest.webmanifest":
            manifest = {"name": "Fritz Autopilot", "short_name": "Fritz Autopilot", "start_url": "/?app=1",
                        "display": "standalone", "background_color": "#010a13", "theme_color": "#010a13",
                        "icons": [{"src": f"/app-icon.png?v={APP_VERSION}", "sizes": "256x256", "type": "image/png"}]}
            self.send(200, json.dumps(manifest).encode(), "application/manifest+json")
        elif path == "/api/notify":
            if self.headers.get("X-Token") != UI_TOKEN:
                return self.send(403)
            self.send(200, json.dumps(notify_payload()).encode())
        elif path == "/api/champions":
            names = {}
            for k, v in sorted(CHAMP_SUMMARY.items()):          # bij dubbele namen: het laagste (echte) id
                if v.get("name") and v["name"] not in names:
                    names[v["name"]] = k
            self.send(200, json.dumps({"names": names}).encode())
        elif path == "/api/ping":
            self.send(200, json.dumps({"app": "lol-autopilot", "version": APP_VERSION}).encode())
        elif path.startswith("/splash/") and path[8:].isdigit():
            cid = int(path[8:])
            q = parse_qs(query)
            skin = int(q.get("skin", ["0"])[0]) if q.get("skin", ["0"])[0].isdigit() else 0
            centered = q.get("c", ["0"])[0] == "1"
            key = (cid, skin, centered)
            data = SPLASH_CACHE.get(key)
            if data is None:
                data = splash_bytes(cid, skin, centered)
                if data:
                    SPLASH_CACHE[key] = data
            if data:
                self.send(200, data, "image/jpeg")
            else:
                self.send(404)
        elif path == "/asset":
            ap = parse_qs(query).get("p", [""])[0]
            if not ap.startswith(LCU_ASSETS) or ".." in ap:
                return self.send(404)
            data = ASSET_CACHE.get(ap)
            if data is None:
                data = fetch_asset(ap)
                if data and len(data) < 200_000:       # grote splash art niet in het geheugen houden
                    ASSET_CACHE[ap] = data
            if data:
                ctype = "image/jpeg" if ap.lower().endswith((".jpg", ".jpeg")) else "image/png"
                self.send(200, data, ctype)
            else:
                self.send(404)
        elif path == "/api/config":
            self.send(200, json.dumps({"config": current_config(), "keystones": keystone_list(), "own_count": len(own_media()),
                                       "personal_bans": {r: personal_bans(r) for r in ROLES},
                                       "spells": {str(k): v for k, v in SPELL_NAMES.items()}}).encode())
        elif path == "/api/runes":
            self.send(200, json.dumps(runes_payload()).encode())
        elif path == "/api/stats":
            if UI.creds and time.time() - GAMEBOOK.last_refresh > 60:
                GAMEBOOK.refresh_at.append(time.time())
            sc = parse_qs(query).get("scope", ["all"])[0]
            self.send(200, json.dumps(stats_payload(sc if sc in ("all", "ranked", "30d") else "all")).encode())
        elif path == "/api/showcase" and "own" in parse_qs(query):
            self.send(200, json.dumps({"list": own_media()}).encode())
        elif path == "/api/showcase":
            own = own_media()
            if ART_SOURCE == "own" and own:           # Instellingen: alleen je eigen artwork
                pool = list(own)
            else:
                bad = [x.lower() for x in SHOWCASE_EXCLUDE]
                pool = [e for e in showcase_list() if not any(b in (e.get("name") or "").lower() for b in bad)]
                if len(pool) > SHOWCASE_POOL_SIZE:      # elke dag een andere selectie (vaste keuze per dag)
                    pool = random.Random(date.today().toordinal()).sample(pool, SHOWCASE_POOL_SIZE)
                pool = pool + own                        # jouw eigen video's/afbeeldingen doen altijd mee
            lst = with_focus(pool)
            self.send(200, json.dumps({"list": lst}).encode())
        elif path == "/api/champ-card":
            q = parse_qs(query)
            try:
                cid = int(q.get("c", ["0"])[0])
            except ValueError:
                return self.send(400)
            role = q.get("role", [""])[0].upper()
            role = role if role in ROLES else None
            side = "enemy" if q.get("side", [""])[0] == "enemy" else "ally"
            if not cid or not UI.creds:
                return self.send(404)
            try:
                self.send(200, json.dumps(kit_card(UI.creds, cid, role, side)).encode())
            except Exception:
                self.send(500)
        elif path.startswith("/api/champ-art/") and path[15:].isdigit():
            self.send(200, json.dumps(champ_art(int(path[15:]), "all" in parse_qs(query))).encode())
        elif path == "/own":
            rel = parse_qs(query).get("f", [""])[0]
            try:
                base = OWN_MEDIA_DIR.resolve()
                f = (OWN_MEDIA_DIR / rel).resolve()
            except (OSError, ValueError):
                return self.send(404)
            ext = f.suffix.lower()
            if base not in f.parents or ext not in OWN_TYPES or not f.is_file():
                return self.send(404)
            if OWN_TYPES[ext].startswith("video"):
                return self.send_video(f, OWN_TYPES[ext])
            if f.stat().st_size > OWN_IMAGE_MAX:
                return self.send(404)
            self.send(200, f.read_bytes(), OWN_TYPES[ext])
        elif path.startswith("/api/media/") and path[11:].isdigit():
            self.send(200, json.dumps(champion_media(int(path[11:]))).encode())
        elif path == "/video":
            ref = parse_qs(query).get("p", [""])[0]
            if not (ref.startswith(LCU_ASSETS) and ".." not in ref and ref.lower().endswith(".webm")):
                return self.send(404)
            src = video_source(ref) if VIDEOS_ENABLED else None
            if src:
                self.send_video(src)
            else:
                self.send(404)
        elif path.startswith("/icon/") and path[6:].isdigit():
            cid = int(path[6:])
            data = ICON_CACHE.get(cid)
            if data is None:
                data = fetch_asset(f"/lol-game-data/assets/v1/champion-icons/{cid}.png")
                if data:
                    ICON_CACHE[cid] = data
            if data:
                self.send(200, data, "image/png")
            else:
                self.send(404)
        else:
            self.send(404)

    def do_POST(self):
        path, _, query = self.path.partition("?")
        if path == "/api/closed":
            # het dashboard-venster wordt gesloten (sendBeacon kan geen headers sturen)
            q = parse_qs(query)
            if q.get("t", [""])[0] == UI_TOKEN:
                UI.closed_at = time.time()
                if "w" in q:
                    g = lambda k: q.get(k, ["0"])[0]
                    save_window(g("w"), g("h"), g("x"), g("y"), g("m") == "1", q.get("ew", [None])[0], q.get("eh", [None])[0])
            return self.send(204)
        if self.headers.get("X-Token") != UI_TOKEN:
            return self.send(403)
        try:
            length = int(self.headers.get("Content-Length") or 0)
            if length > 512 * 1024:                     # nooit grote berichten in het geheugen halen
                return self.send(413)
            data = json.loads(self.rfile.read(length) or b"{}") if length else {}
        except ValueError:
            data = {}
        if not isinstance(data, dict):
            data = {}
        if self.path == "/api/toggle" and data.get("feature") in FEATURE_FLAGS:
            name, label = FEATURE_FLAGS[data["feature"]]
            on = bool(data.get("on"))
            globals()[name] = on
            log(tr('{p0} staat nu {p1}.', p0=label, p1='aan' if on else 'uit'), cat="system", kind="info" if on else "warn")
            self.send(200, b"{}")
        elif self.path == "/api/art-pos" and str(data.get("id", "")).isdigit():
            try:
                y = max(0, min(100, int(data.get("y"))))
            except (TypeError, ValueError):
                return self.send(400)
            SETTINGS.setdefault("art_y", {})[str(data["id"])] = y
            save_settings()
            self.send(200, b"{}")
        elif self.path == "/api/quick" and data.get("key") in ("items", "ban_source", "learn", "pick_mode", "spells"):
            # snelle schakelaars op het overzicht: één instelling aanpassen zonder de hele configuratie
            cfg = current_config()
            if data["key"] == "spells":                         # {"role": ROL, "d": id, "f": id}
                v = data.get("value") if isinstance(data.get("value"), dict) else {}
                try:
                    r, d, f = v.get("role"), int(v.get("d")), int(v.get("f"))
                except (TypeError, ValueError):
                    return self.send(400)
                if r not in ROLES or d not in SPELL_NAMES or f not in SPELL_NAMES or d == f \
                        or (r == "JUNGLE") != (SMITE in (d, f)):          # Smite alleen (en altijd) in de jungle
                    return self.send(400)
                cfg["spells_d"][r], cfg["spells"][r] = d, f
                log(tr('Summoners als {p0}: {p1} (D) + {p2} (F)', p0=ROLE_NL.get(r, r), p1=SPELL_NAMES[d], p2=SPELL_NAMES[f]),
                    cat="spells", kind="info")
            elif data["key"] == "pick_mode":                      # {"ROL": "smart" | "order"}
                if isinstance(data.get("value"), dict):
                    cfg["pick_mode"].update(data["value"])
            else:
                cfg[data["key"]] = data.get("value")
            cfg = _clean_config(cfg)
            SETTINGS["config"] = cfg
            save_settings()
            apply_config(cfg)
            self.send(200, json.dumps({"config": cfg}).encode())
        elif self.path == "/api/config":
            rune_styles()                                  # zodat pagina's echt gecontroleerd worden
            cfg = _clean_config(data.get("config"))
            SETTINGS["config"] = cfg
            save_settings()
            apply_config(cfg)
            self.send(200, json.dumps({"config": cfg}).encode())
        elif self.path == "/api/lang" and data.get("lang") in dict(LANGUAGES):
            global LANG
            LANG = data["lang"]
            SETTINGS["lang"] = LANG
            save_settings()
            self.send(200, b"{}")
        elif self.path == "/api/config-reset":
            SETTINGS.pop("config", None)
            save_settings()
            cfg = default_config()
            apply_config(cfg)
            log(tr('Instellingen teruggezet naar de standaard.'), cat="system", kind="info", card="")
            self.send(200, json.dumps({"config": cfg}).encode())
        elif self.path == "/api/art-focus" and (re.fullmatch(r"\d{1,9}v?", str(data.get("id", ""))) or
                                                 (str(data.get("id", "")).startswith("own:") and len(str(data["id"])) < 300)):
            try:                                   # waar het gezicht zit in een artwork (0..1), per skin
                fx, fy = (max(0.0, min(1.0, float(data.get(k)))) for k in ("x", "y"))
            except (TypeError, ValueError):
                return self.send(400)
            SETTINGS.setdefault("focus", {})[str(data["id"])] = {"x": round(fx, 3), "y": round(fy, 3),
                                                                  "manual": bool(data.get("manual")),
                                                                  "v": 3 if str(data["id"]).endswith("v") else FOCUS_VERSION}
            save_settings()
            self.send(200, b"{}")
        elif self.path == "/api/hover":
            try:
                cid = int(data.get("champ"))
            except (TypeError, ValueError):
                return self.send(400)
            sug = UI.s.get("suggest") or {}
            if cid not in {i.get("id") for i in sug.get("items") or []}:
                return self.send(400)
            champ_select_ref = UI.bot
            if champ_select_ref is not None:
                champ_select_ref.manual_hover = cid
            self.send(200, b"{}")
        elif self.path == "/api/open":
            url = str(data.get("url") or "")
            if not re.fullmatch(r"https://op\.gg/lol/summoners/[a-z]{2,4}/[^\s\"'<>]{1,120}", url):
                return self.send(400)
            threading.Thread(target=lambda: webbrowser.open(url), daemon=True).start()
            self.send(200, b"{}")
        elif self.path == "/api/opp":
            # zelf je lane-tegenstander kiezen (0 = weer automatisch)
            try:
                cid = int(data.get("cid") or 0)
            except (TypeError, ValueError):
                return self.send(400)
            cs, live = UI.s.get("cs") or {}, UI.s.get("live") or {}
            me = next((p for p in (cs.get("mine") or []) + (live.get("mine") or []) if p.get("me")), None)
            role = (me or {}).get("role") or (UI.bot.role if UI.bot is not None else None)
            enemies = {p.get("champ") for p in (cs.get("theirs") or []) + (live.get("theirs") or []) if p.get("champ")}
            if cid and (cid not in enemies or not role):
                return self.send(400)
            set_opp_pick(cid, role)
            if cs:                                               # meteen zichtbaar, niet pas bij de volgende ronde
                for p in cs.get("theirs") or []:
                    p["picked"] = bool(cid) and p.get("champ") == cid
            self.send(200, json.dumps({"cid": cid, "role": role}).encode())
        elif self.path == "/api/font" and data.get("font") in FONT_IDS:
            SETTINGS["font"] = data["font"]
            save_settings()
            self.send(200, b"{}")
        elif self.path == "/api/notify":
            n = dict(SETTINGS["notify"]) if isinstance(SETTINGS.get("notify"), dict) else {}
            if "url" in data:
                url = str(data.get("url") or "").strip()
                if url and not DISCORD_WEBHOOK_RE.match(url):
                    return self.send(400, json.dumps({"error": tr(
                        "Dit is geen Discord-webhooklink. Die begint met https://discord.com/api/webhooks/")}).encode())
                n["url"] = url
                NOTIFY_STATE["last"] = None
            if isinstance(data.get("events"), dict):
                n["events"] = {k: bool(data["events"].get(k, True)) for k in NOTIFY_EVENTS}
            if "on" in data and bool(data["on"]) != bool(n.get("on", True)):
                n["on"] = bool(data["on"])
                log(tr('{p0} staat nu {p1}.', p0=tr("Discord-meldingen"), p1='aan' if n["on"] else 'uit'),
                    cat="system", kind="info" if n["on"] else "warn")
            SETTINGS["notify"] = n
            save_settings()
            self.send(200, json.dumps(notify_payload()).encode())
        elif self.path == "/api/queue":
            ok, msg = queue_action(str(data.get("action") or ""), data.get("roles"))
            self.send(200, json.dumps({"ok": ok, "msg": msg, "roles": queue_roles()}).encode())
        elif self.path == "/api/window":
            save_window(data.get("w"), data.get("h"), data.get("x"), data.get("y"), bool(data.get("max")),
                        data.get("ew"), data.get("eh"))
            self.send(200, b"{}")
        elif self.path == "/api/own-name":
            rel = str(data.get("id") or "")[4:] if str(data.get("id") or "").startswith("own:") else ""
            ent = next((e for e in own_media() if e["id"] == "own:" + rel), None)
            if not ent or ent.get("sig") != data.get("sig"):
                return self.send(404)
            nm = data.get("name")
            nm = re.sub(r"[\x00-\x1f<>]", "", str(nm))[:60].strip() if nm else None
            SETTINGS.setdefault("own_names", {})[rel] = {"sig": ent["sig"], "name": nm,
                                                         "skin": data.get("skin") if isinstance(data.get("skin"), int) else None}
            save_settings()
            _own_cache["t"] = 0.0
            self.send(200, b"{}")
        elif self.path == "/api/goal":
            g = {}
            if data.get("tier") in TIERS:
                g["tier"] = data["tier"]
                g["division"] = data.get("division") if data.get("division") in DIVISIONS else "IV"
                if re.fullmatch(r"\d{4}-\d{2}-\d{2}", str(data.get("date") or "")):
                    g["date"] = data["date"]
            try:
                cs = float(data.get("cs") or 0)
                if 3 <= cs <= 14:
                    g["cs"] = round(cs, 1)
            except (TypeError, ValueError):
                pass
            SETTINGS["goal"] = g
            save_settings()
            self.send(200, json.dumps(goal_view() or {}).encode())
        elif self.path == "/api/notify-test":
            if not notify_cfg()["url"]:
                return self.send(400, json.dumps({"error": tr("Stel eerst een webhook-link in.")}).encode())
            ok, msg = notify("test", tr("Test van Fritz Autopilot"),
                             tr("Het werkt! Hier komen je meldingen binnen."), 0xC8AA6E, wait=True)
            self.send(200, json.dumps(dict(notify_payload(), ok=ok, msg=msg)).encode())
        elif self.path == "/api/report-dismiss":
            UI.set(report=None)
            self.send(200, b"{}")
        elif self.path == "/api/quit":
            log(tr('App wordt gestopt via het dashboard.'), cat="system", kind="warn")
            self.send(200, b"{}")
            UI.stop_event.set()
        else:
            self.send(404)


def make_ico(png):
    """Windows-icoonbestand (.ico) met daarin het PNG-icoon (256x256)."""
    import struct
    header = struct.pack("<HHH", 0, 1, 1)
    entry = struct.pack("<BBBBHHII", 0, 0, 0, 0, 1, 32, len(png), 6 + 16)
    return header + entry + png


# ---- Windows-taakbalk: venster en snelkoppeling onder hetzelfde Fritz-icoon ----------
# Windows groepeert taakbalkknoppen op "AppUserModelID". Het dashboard is een Edge-venster en
# kreeg daardoor een eigen knop naast je vastgezette Fritz-icoon. Hieronder krijgen zowel de
# snelkoppeling als het venster hetzelfde ID, plus het icoon en de opdracht om Fritz te starten.
APP_ID = "FritzAutopilot.Test" if IS_TEST else "FritzAutopilot.Dashboard"


def app_paths():
    here = Path(__file__).resolve()
    ico = SYS_DIR / "fritz_autopilot.ico"
    try:
        data = make_ico(APP_ICON_PNG)
        if not ico.exists() or ico.read_bytes() != data:
            ico.write_bytes(data)
    except OSError:
        pass
    exe = Path(sys.executable)
    if exe.name.lower() == "python.exe" and exe.with_name("pythonw.exe").exists():
        exe = exe.with_name("pythonw.exe")                 # zonder zwart venster
    return exe, here, ico


class _Win:
    """Kleine set Windows-functies via ctypes (alleen op Windows gebruikt)."""
    def __init__(self):
        import ctypes
        from ctypes import wintypes
        self.c, self.wt = ctypes, wintypes

        class GUID(ctypes.Structure):
            _fields_ = [("Data1", ctypes.c_ulong), ("Data2", ctypes.c_ushort),
                        ("Data3", ctypes.c_ushort), ("Data4", ctypes.c_ubyte * 8)]

        class PROPERTYKEY(ctypes.Structure):
            _fields_ = [("fmtid", GUID), ("pid", ctypes.c_ulong)]

        class PROPVARIANT(ctypes.Structure):
            _fields_ = [("vt", ctypes.c_ushort), ("r1", ctypes.c_ushort), ("r2", ctypes.c_ushort),
                        ("r3", ctypes.c_ushort), ("pwszVal", ctypes.c_wchar_p), ("pad", ctypes.c_void_p)]
        self.GUID, self.PROPERTYKEY, self.PROPVARIANT = GUID, PROPERTYKEY, PROPVARIANT
        self.user32, self.shell32, self.ole32 = ctypes.windll.user32, ctypes.windll.shell32, ctypes.windll.ole32
        self.IID_IPropertyStore = self.guid("886D8EEB-8CF2-4446-8D02-CDBA1DBDCF99")

    def guid(self, text):
        import uuid
        u, g = uuid.UUID(text), self.GUID()
        g.Data1, g.Data2, g.Data3 = u.time_low, u.time_mid, u.time_hi_version
        for i, b in enumerate(u.bytes[8:]):
            g.Data4[i] = b
        return g

    def key(self, pid):
        k = self.PROPERTYKEY()
        k.fmtid, k.pid = self.guid("9F4C2855-9F79-4B39-A8D0-E1D42DE1D5F3"), pid   # PKEY_AppUserModel_*
        return k

    def method(self, obj, index, restype, *argtypes):
        c = self.c
        vtbl = c.cast(c.cast(obj, c.POINTER(c.c_void_p))[0], c.POINTER(c.c_void_p))
        return c.WINFUNCTYPE(restype, c.c_void_p, *argtypes)(vtbl[index])

    def set_props(self, store, values):
        """values: {pid: tekst}. 5 = AppUserModelID, 2 = opdracht, 3 = icoon, 4 = naam."""
        c = self.c
        set_value = self.method(store, 6, c.c_long, c.POINTER(self.PROPERTYKEY), c.POINTER(self.PROPVARIANT))
        keep = []
        ok = True
        for pid, text in values.items():
            pv = self.PROPVARIANT()
            pv.vt = 31                                         # VT_LPWSTR
            pv.pwszVal = text
            keep.append(pv)
            k = self.key(pid)
            ok = set_value(store, c.byref(k), c.byref(pv)) >= 0 and ok
        commit = self.method(store, 7, c.c_long)
        ok = commit(store) >= 0 and ok
        self.method(store, 2, c.c_ulong)(store)                # Release
        return ok

    def window_store(self, hwnd):
        c = self.c
        store = c.c_void_p()
        hr = self.shell32.SHGetPropertyStoreForWindow(self.wt.HWND(hwnd), c.byref(self.IID_IPropertyStore),
                                                      c.byref(store))
        return store if hr >= 0 and store.value else None

    def fritz_windows(self):
        c, found = self.c, []

        def callback(hwnd, _):
            if self.user32.IsWindowVisible(hwnd):
                title, cls = c.create_unicode_buffer(256), c.create_unicode_buffer(128)
                self.user32.GetWindowTextW(hwnd, title, 256)
                self.user32.GetClassNameW(hwnd, cls, 128)
                if title.value.startswith("Fritz Autopilot") and cls.value.startswith("Chrome_WidgetWin"):
                    found.append(hwnd)
            return True
        proc = c.WINFUNCTYPE(self.wt.BOOL, self.wt.HWND, self.wt.LPARAM)(callback)
        self.user32.EnumWindows(proc, 0)
        return found

    def desktop_dir(self):
        buf = self.c.create_unicode_buffer(520)
        if self.shell32.SHGetFolderPathW(None, 0x10, None, 0, buf) == 0:   # CSIDL_DESKTOPDIRECTORY
            return Path(buf.value)
        return Path.home() / "Desktop"

    def set_link_app_id(self, lnk, app_id):
        """Zet het AppUserModelID in een bestaande snelkoppeling (.lnk)."""
        c = self.c
        pf = c.c_void_p()
        hr = self.ole32.CoCreateInstance(c.byref(self.guid("00021401-0000-0000-C000-000000000046")), None, 1,
                                         c.byref(self.guid("0000010B-0000-0000-C000-000000000046")), c.byref(pf))
        if hr < 0 or not pf.value:
            return False
        try:
            if self.method(pf, 5, c.c_long, c.c_wchar_p, c.c_ulong)(pf, str(lnk), 2) < 0:   # Load
                return False
            store = c.c_void_p()
            qi = self.method(pf, 0, c.c_long, c.POINTER(self.GUID), c.POINTER(c.c_void_p))
            if qi(pf, c.byref(self.IID_IPropertyStore), c.byref(store)) < 0 or not store.value:
                return False
            if not self.set_props(store, {5: app_id}):
                return False
            return self.method(pf, 6, c.c_long, c.c_wchar_p, c.c_long)(pf, None, 1) >= 0     # Save
        finally:
            self.method(pf, 2, c.c_ulong)(pf)


def ensure_shortcut():
    """Snelkoppeling 'Fritz Autopilot' op je bureaublad, met het Fritz-ID voor de taakbalk.

    Onthoudt voor welke map de snelkoppeling gemaakt is. Verplaats je de app naar een andere map,
    dan worden de bureaublad-snelkoppeling en een vastgezet Fritz-icoon op de taakbalk vanzelf
    bijgewerkt. (Gooi je de snelkoppeling zelf weg, dan blijft hij weg zolang de map hetzelfde is.)
    """
    if os.name != "nt" or IS_TEST:          # de testversie laat de snelkoppeling van live met rust
        return
    try:
        exe, here, ico = app_paths()
        made_for = SETTINGS.get("shortcut_for")
        moved = made_for is not None and made_for.lower() != str(here).lower()
        win = _Win()
        win.ole32.CoInitialize(None)
        lnk = win.desktop_dir() / "Fritz Autopilot.lnk"
        make_desktop = moved or made_for is None or (lnk.exists() and SETTINGS.get("shortcut_v") != 4)
        if made_for is not None and not moved and not lnk.exists():
            make_desktop = False                                   # bewust weggegooid
        if not make_desktop and not moved and made_for is not None:
            return

        def q(v):
            return str(v).replace("'", "''")
        ps = ("$w=New-Object -ComObject WScript.Shell;"
              "function Fix($p){$s=$w.CreateShortcut($p);"
              f"$s.TargetPath='{q(exe)}';$s.Arguments='\"{q(here)}\"';"
              f"$s.WorkingDirectory='{q(here.parent)}';$s.IconLocation='{q(ico)},0';"
              "$s.Description='Fritz Autopilot';$s.Save();Write-Output $p};"
              + (f"Fix '{q(lnk)}';" if make_desktop else "")
              + "$pin=Join-Path $env:APPDATA 'Microsoft\\Internet Explorer\\Quick Launch\\User Pinned\\TaskBar';"
              "if(Test-Path $pin){Get-ChildItem $pin -Filter *.lnk | ForEach-Object {"
              "$s=$w.CreateShortcut($_.FullName);"
              "if($_.Name -like '*Fritz*' -or $s.Arguments -like '*lol_autoaccept*'){Fix $_.FullName}}}")
        encoded = base64.b64encode(ps.encode("utf-16-le")).decode()
        out = subprocess.run(["powershell", "-NoProfile", "-EncodedCommand", encoded], capture_output=True,
                             text=True, timeout=30, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        fixed = [Path(x.strip()) for x in (out.stdout or "").splitlines() if x.strip().lower().endswith(".lnk")]
        for f in set(fixed) | ({lnk} if make_desktop and lnk.exists() else set()):
            win.set_link_app_id(f, APP_ID)                         # zelfde taakbalk-groep als het venster
        if lnk.exists():
            SETTINGS["shortcut_for"] = str(here)
            SETTINGS["shortcut_v"] = 4
            save_settings()
            pinned = sum(1 for f in fixed if f != lnk)
            if moved:
                extra = tr(" en je vastgezette taakbalk-icoon") if pinned else ""
                log(tr('Snelkoppeling op je bureaublad{p0} bijgewerkt naar {p1}.', p0=extra, p1=here.parent), cat="system", kind="success")
            elif make_desktop:
                log(tr("Snelkoppeling 'Fritz Autopilot' met bliksem-icoon op je bureaublad gezet."), cat="system", kind="success")
    except Exception:
        pass


def taskbar_watch(stop):
    """Geeft elk dashboard-venster het Fritz-ID + icoon, zodat het onder je vastgezette Fritz-icoon valt.

    Windows meldt direct wanneer Edge een venster aanmaakt (nog voordat het zichtbaar is); dan zet
    de app meteen het Fritz-ID, zodat er geen losse knop in de taakbalk verschijnt. Daarnaast een
    snelle controle als vangnet.
    """
    if os.name != "nt":
        return
    try:
        exe, here, ico = app_paths()
        win = _Win()
        win.ole32.CoInitialize(None)
        try:
            win.shell32.SetCurrentProcessExplicitAppUserModelID(win.c.c_wchar_p(APP_ID))
        except Exception:
            pass
        props = {5: APP_ID, 2: f'"{exe}" "{here}"', 3: f"{ico},0", 4: "Fritz Autopilot"}
    except Exception:
        return
    c, wt, user32 = win.c, win.wt, win.user32
    user32.GetAncestor.restype = wt.HWND
    user32.GetAncestor.argtypes = [wt.HWND, wt.UINT]
    user32.GetClassNameW.argtypes = [wt.HWND, wt.LPWSTR, c.c_int]
    user32.GetWindowTextW.argtypes = [wt.HWND, wt.LPWSTR, c.c_int]
    user32.GetWindowThreadProcessId.argtypes = [wt.HWND, c.POINTER(wt.DWORD)]
    user32.IsWindowVisible.argtypes = [wt.HWND]
    done = {}

    def browser_pid():
        b = UI.browser
        return b.pid if b is not None and b.poll() is None else 0

    def is_ours(hwnd):
        if user32.GetAncestor(hwnd, 2) != hwnd:                     # alleen hoofdvensters (GA_ROOT)
            return False
        cls = c.create_unicode_buffer(64)
        user32.GetClassNameW(hwnd, cls, 64)
        if cls.value != "Chrome_WidgetWin_1":
            return False
        pid = wt.DWORD()
        user32.GetWindowThreadProcessId(hwnd, c.byref(pid))
        if pid.value and pid.value == browser_pid():
            return True                                             # venster van ons eigen Edge-proces
        title = c.create_unicode_buffer(256)
        user32.GetWindowTextW(hwnd, title, 256)
        return title.value.startswith("Fritz Autopilot")

    def apply(hwnd, force=False):
        if not force and time.monotonic() - done.get(hwnd, 0) < 5:
            return
        store = win.window_store(hwnd)
        if store and win.set_props(store, props):
            done[hwnd] = time.monotonic()

    # 1) Direct reageren op nieuwe vensters (EVENT_OBJECT_CREATE / EVENT_OBJECT_SHOW)
    def hook_thread():
        try:
            win.ole32.CoInitialize(None)
            proto = c.WINFUNCTYPE(None, wt.HANDLE, wt.DWORD, wt.HWND, wt.LONG, wt.LONG, wt.DWORD, wt.DWORD)

            def on_event(hook, event, hwnd, id_object, id_child, thread, ms):
                try:
                    if id_object == 0 and hwnd and event in (0x8000, 0x8002) and is_ours(hwnd):
                        apply(hwnd, force=True)
                except Exception:
                    pass
            callback = proto(on_event)
            user32.SetWinEventHook.restype = wt.HANDLE
            # alleen meldingen van ons eigen Edge-proces (als dat bekend is), anders van alle processen
            hook = user32.SetWinEventHook(0x8000, 0x8002, None, callback, browser_pid(), 0, 0x0002)
            if not hook:
                return
            msg = wt.MSG()
            while not stop.is_set() and user32.GetMessageW(c.byref(msg), None, 0, 0) > 0:
                user32.TranslateMessage(c.byref(msg))
                user32.DispatchMessageW(c.byref(msg))
            user32.UnhookWinEvent(hook)
        except Exception:
            pass
    threading.Thread(target=hook_thread, daemon=True).start()

    # 2) Vangnet: elke 0,3 s kijken (bijv. als de melding van Windows gemist is)
    while not stop.is_set():
        try:
            found = []
            proc = c.WINFUNCTYPE(wt.BOOL, wt.HWND, wt.LPARAM)(
                lambda h, _: (found.append(h) if user32.IsWindowVisible(h) and is_ours(h) else None) or True)
            user32.EnumWindows(proc, 0)
            for hwnd in found:
                apply(hwnd)
        except Exception:
            pass
        stop.wait(0.3)


def other_instance():
    """Geeft (url, versie) van een app die al draait, of (None, None)."""
    url = f"http://127.0.0.1:{UI_PORT}/"
    try:
        with OPENER.open(url + "api/ping", timeout=2) as r:
            raw = r.read()
        if b"lol-autopilot" in raw:
            try:
                return url, json.loads(raw).get("version")
            except ValueError:
                return url, None
    except Exception:
        pass
    return None, None


def stop_old_instance(url):
    """Sluit een oudere versie af via zijn eigen dashboard (zelfde pc)."""
    try:
        with OPENER.open(url, timeout=3) as r:
            html = r.read().decode("utf-8", "replace")
        m = re.search(r'const TOKEN = "([0-9a-f]+)"', html)
        if not m:
            return False
        req = urllib.request.Request(url + "api/quit", data=b"", method="POST",
                                     headers={"X-Token": m.group(1)})
        with OPENER.open(req, timeout=3):
            pass
    except Exception:
        return False
    for _ in range(40):                 # wachten tot de poort vrij is
        time.sleep(0.25)
        if other_instance()[0] is None:
            return True
    return False


def message_box(text):
    if os.name == "nt":
        try:
            import ctypes
            ctypes.windll.user32.MessageBoxW(None, text, "Fritz Autopilot", 0x40)
            return
        except Exception:
            pass
    print(text)


def start_dashboard():
    # Geeft (url, al_actief)
    existing, version = other_instance()
    if existing and version == APP_VERSION:
        return existing, True
    if existing:
        print(f"Er draait nog een oudere versie ({version or 'oud'}); die sluit ik af...")
        if not stop_old_instance(existing):
            message_box("Er draait nog een oudere versie van Fritz Autopilot.\n\n"
                        "Sluit eerst het oude venster van de app (of klik 'Stop app' in het oude "
                        "dashboard) en start daarna opnieuw.")
            sys.exit(0)
    for port in (UI_PORT, 0):
        try:
            server = ThreadingHTTPServer(("127.0.0.1", port), DashboardHandler)
            break
        except OSError:
            if port == UI_PORT:
                existing, version = other_instance()
                if existing and version == APP_VERSION:
                    return existing, True
    else:
        return None, False
    server.daemon_threads = True
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return f"http://127.0.0.1:{server.server_address[1]}/", False


STAGE_W, STAGE_H = 1280, 720   # het dashboard is ontworpen op 1280x720 en schaalt mee met het venster
WIN_EXTRA_W, WIN_EXTRA_H = 16, 39   # rand + titelbalk van het app-venster


def _work_area():
    """(links, boven, breedte, hoogte) van het bureaublad zonder taakbalk, of None."""
    if os.name != "nt":
        return None
    try:
        import ctypes
        from ctypes import wintypes
        rect = wintypes.RECT()
        ctypes.windll.user32.SystemParametersInfoW(0x0030, 0, ctypes.byref(rect), 0)  # SPI_GETWORKAREA
        return rect.left, rect.top, rect.right - rect.left, rect.bottom - rect.top
    except Exception:
        return None


def _on_a_screen(x, y, w, h):
    """Valt het midden van het venster op een (nog aangesloten) beeldscherm?"""
    if os.name != "nt":
        return True
    try:
        import ctypes
        from ctypes import wintypes
        pt = wintypes.POINT(int(x + w / 2), int(y + 40))
        return bool(ctypes.windll.user32.MonitorFromPoint(pt, 0))   # 0 = MONITOR_DEFAULTTONULL
    except Exception:
        return True


def ideal_window(extra_w=WIN_EXTRA_W, extra_h=WIN_EXTRA_H):
    """De ideale startgrootte: de inhoud precies 16:9 (geen zwarte randen), zo groot dat het prettig
    leest (ongeveer 80% van je scherm) maar nooit kleiner dan 1280x720 als je scherm dat haalt."""
    area = _work_area()
    if not area:
        return STAGE_W + extra_w, STAGE_H + extra_h, None, None
    left, top, area_w, area_h = area
    fit = min((area_w - 20 - extra_w) / STAGE_W, (area_h - 16 - extra_h) / STAGE_H)   # past net op het scherm
    k = min(fit, max(1.0, min((area_w * 0.8 - extra_w) / STAGE_W, (area_h * 0.8 - extra_h) / STAGE_H)))
    width, height = int(STAGE_W * k) + extra_w, int(STAGE_H * k) + extra_h
    return width, height, left + (area_w - width) // 2, top + max(6, (area_h - height) // 3)


def dashboard_window_args(profile=None):
    """Startgrootte: zoals je Fritz de vorige keer afsloot; de eerste keer de ideale grootte."""
    win = SETTINGS.get("window") if isinstance(SETTINGS.get("window"), dict) else {}
    extra_w = win.get("ew") if isinstance(win.get("ew"), int) and 0 <= win["ew"] <= 60 else WIN_EXTRA_W
    extra_h = win.get("eh") if isinstance(win.get("eh"), int) and 0 <= win["eh"] <= 120 else WIN_EXTRA_H
    width, height, x, y = ideal_window(extra_w, extra_h)
    try:
        w, h = int(win["w"]), int(win["h"])
        if 480 <= w <= 10000 and 300 <= h <= 6000:
            width, height = w, h
            x, y = (int(win["x"]), int(win["y"])) if "x" in win and _on_a_screen(win["x"], win["y"], w, h) else (None, None)
            area = _work_area()
            if area and x is None:            # scherm weg: midden op het hoofdscherm
                width, height = min(width, area[2]), min(height, area[3])
                x, y = area[0] + (area[2] - width) // 2, area[1] + max(6, (area[3] - height) // 3)
    except (KeyError, TypeError, ValueError):
        pass
    args = [f"--window-size={width},{height}"]
    if x is not None:
        args.append(f"--window-position={x},{y}")
    if win.get("max"):
        args.append("--start-maximized")
    return args


def save_window(w, h, x, y, maxed, ew=None, eh=None):
    """Vensterafmeting en -plek van het app-venster onthouden (komt uit het dashboard zelf)."""
    try:
        cur = {"w": int(w), "h": int(h), "x": int(x), "y": int(y), "max": bool(maxed)}
    except (TypeError, ValueError):
        return
    if not (200 <= cur["w"] <= 10000 and 150 <= cur["h"] <= 6000 and abs(cur["x"]) < 20000 and abs(cur["y"]) < 20000):
        return
    old = SETTINGS.get("window") if isinstance(SETTINGS.get("window"), dict) else {}
    if cur["max"] and old:                    # gemaximaliseerd: de gewone afmeting van daarvoor bewaren
        cur.update(w=old.get("w", cur["w"]), h=old.get("h", cur["h"]), x=old.get("x", cur["x"]), y=old.get("y", cur["y"]))
    for k, v in (("ew", ew), ("eh", eh)):
        try:
            if v is not None and not maxed and 0 <= int(v) <= 120:   # gemaximaliseerd heeft geen rand
                cur[k] = int(v)
            elif k in old:
                cur[k] = old[k]
        except (TypeError, ValueError):
            pass
    if cur != old:
        SETTINGS["window"] = cur
        save_settings()


def reset_saved_window_size(profile):
    """Edge/Chrome onthoudt zelf ook een vensterplek, maar die gaat vaak mis (bijv. als Fritz het venster
    sluit). Die vergeten we elke keer, zodat de afmeting die Fritz onthield altijd geldt."""
    prefs = Path(profile) / "Default" / "Preferences"
    try:
        data = json.loads(prefs.read_text(encoding="utf-8"))
        browser = data.get("browser") or {}
        if "app_window_placement" in browser or "window_placement" in browser:
            browser.pop("app_window_placement", None)
            browser.pop("window_placement", None)
            prefs.write_text(json.dumps(data), encoding="utf-8")
    except (OSError, ValueError, AttributeError):
        pass


def browser_profile_dir():
    return os.path.join(os.environ.get("LOCALAPPDATA") or str(Path.home()), "LoLAutopilot", "browser")


def open_dashboard(url):
    # Opent het dashboard als los app-venster (Edge/Chrome), anders in de browser.
    # '?app=1' markeert dit als HET app-venster: alleen dit venster sluit de app af.
    url = url.split("?")[0] + "?app=1"
    if os.name == "nt":
        candidates = []
        try:
            import winreg
            for exe in ("msedge.exe", "chrome.exe"):
                for hive in (winreg.HKEY_LOCAL_MACHINE, winreg.HKEY_CURRENT_USER):
                    try:
                        key = winreg.OpenKey(hive, rf"SOFTWARE\Microsoft\Windows\CurrentVersion\App Paths\{exe}")
                        candidates.append(winreg.QueryValue(key, None))
                    except OSError:
                        pass
        except ImportError:
            pass
        candidates += [
            os.path.expandvars(r"%ProgramFiles(x86)%\Microsoft\Edge\Application\msedge.exe"),
            os.path.expandvars(r"%ProgramFiles%\Microsoft\Edge\Application\msedge.exe"),
            os.path.expandvars(r"%ProgramFiles%\Google\Chrome\Application\chrome.exe"),
            os.path.expandvars(r"%LocalAppData%\Google\Chrome\Application\chrome.exe"),
        ]
        profile = browser_profile_dir()
        reset_saved_window_size(profile)
        for exe in candidates:
            if exe and os.path.exists(exe):
                try:
                    # eigen profiel = eigen venster/proces, zodat de app ziet wanneer je het sluit
                    return subprocess.Popen([exe, f"--app={url}", *dashboard_window_args(profile),
                                             f"--user-data-dir={profile}", "--no-first-run",
                                             "--disk-cache-size=104857600",   # browsercache max 100 MB
                                             "--no-default-browser-check"])
                except OSError:
                    continue
    try:
        webbrowser.open(url)
    except Exception:
        pass
    return None


def close_dashboard_windows():
    """Sluit het dashboard-venster en alle bijbehorende achtergrondprocessen."""
    if os.name != "nt":
        if UI.browser is not None and UI.browser.poll() is None:
            UI.browser.terminate()
        return
    flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    try:
        if UI.browser is not None and UI.browser.poll() is None:
            subprocess.run(["taskkill", "/F", "/T", "/PID", str(UI.browser.pid)],
                           capture_output=True, creationflags=flags, timeout=10)
    except (OSError, subprocess.SubprocessError):
        pass
    # Ook processen die Edge/Chrome met ons eigen profiel op de achtergrond heeft laten draaien.
    # Alleen processen met het Fritz Autopilot-profiel; je gewone browser blijft open.
    profile = browser_profile_dir().replace("'", "''")
    ps = ("Get-CimInstance Win32_Process -Filter \"name='msedge.exe' or name='chrome.exe'\" | "
          f"Where-Object {{ $_.CommandLine -like '*{profile}*' }} | "
          "ForEach-Object { Stop-Process -Id $_.ProcessId -Force -ErrorAction SilentlyContinue }")
    try:
        subprocess.run(["powershell", "-NoProfile", "-Command", ps],
                       capture_output=True, creationflags=flags, timeout=20)
    except (OSError, subprocess.SubprocessError):
        pass


def watch_dashboard(proc):
    """Stopt de app als het dashboard-venster gesloten wordt."""
    def watch_process():
        started = time.time()
        proc.wait()
        if time.time() - started > 4:        # echt venster dat gesloten is
            UI.stop_event.set()

    def watch_beacon():
        while not UI.stop_event.is_set():
            time.sleep(1)
            closed = UI.closed_at
            # gesloten gemeld en geen nieuwe verversing binnen 4 s (dus geen herlaadactie)
            if closed and time.time() - closed > 4 and UI.last_poll < closed + 0.5:
                UI.stop_event.set()

    if proc is not None:
        threading.Thread(target=watch_process, daemon=True).start()
    threading.Thread(target=watch_beacon, daemon=True).start()


# ---- Hoofdlus ----------------------------------------------------------------

def run_bot(install_dirs, stop):
    threading.Thread(target=prune_cache, kwargs={"force": True}, daemon=True).start()
    creds = None
    last_status = None
    accepted_count = 0
    last_live_update = 0.0
    last_week_check = 0.0
    last_lobby_check = 0.0
    champ_select = ChampSelectBot()
    UI.bot = champ_select
    if AUTO_RUNES_ENABLED:
        load_role_rates()
        warm_up_opgg()
        threading.Thread(target=load_opgg_role_rates, daemon=True).start()

    prev_phase = None
    rc_notified = False

    def status_once(msg, kind="info"):
        nonlocal last_status
        if msg != last_status:
            log(msg, cat="system", kind=kind)
            last_status = msg

    while not stop.is_set():
        if creds is None:
            creds, error = connect(install_dirs)
            UI.creds = creds
            if creds is None:
                msg = (tr("Client gevonden, maar verbinden lukt niet -> {p0}", p0=error) if error
                       else tr("League-client niet gevonden, ik wacht tot je hem opstart..."))
                UI.set(connected=False, conn_msg=msg, port=None)
                status_once(msg, "error" if error else "warn")
                stop.wait(RECONNECT_INTERVAL)
                continue
            UI.set(connected=True, port=creds["port"])
            try:
                load_static(creds)            # championnamen voor de icoontjes in het logboek
            except ConnectionError:
                pass
            status_once(tr('Verbonden met de League-client (poort {p0}).', p0=creds['port']), "hl")
            GAMEBOOK.refresh_at.append(time.time() + 2)

        try:
            status, phase = lcu_request(creds, "GET", "/lol-gameflow/v1/gameflow-phase")
            if status == 401:
                creds = None      # client herstart met nieuw wachtwoord
                continue
            UI.set_phase(phase if isinstance(phase, str) else None)
            if prev_phase in ("InProgress", "Reconnect", "WaitingForStats") and phase != prev_phase \
                    and phase not in ("InProgress", "Reconnect"):
                GAMEBOOK.game_ended()
                POSTGAME.game_ended()
            if phase in ("InProgress", "Reconnect"):
                POSTGAME.game_started(creds)
            prev_phase = phase
            if phase not in ("ChampSelect", "InProgress", "Reconnect", "GameStart"):
                GAMEBOOK.maybe_refresh(creds)
                POSTGAME.tick(creds)

            # ---- Champ select ----
            if phase == "ChampSelect":
                if not champ_select.active:
                    set_opp_pick(0, None)                      # nieuwe champ select: weer automatisch
                    champ_select.reset()
                    champ_select.active = True
                try:
                    if time.monotonic() - last_live_update > 0.5:
                        last_live_update = time.monotonic()
                        st_cs, sess = lcu_request(creds, "GET", "/lol-champ-select/v1/session")
                        if st_cs == 200 and isinstance(sess, dict):
                            view = build_cs_view(creds, sess)
                            UI.set(cs=view)
                            cs_extras(champ_select, creds, sess, view)
                            champ_select.handle_swaps(creds, sess)
                    champ_select.tick(creds)
                except ConnectionError:
                    raise
                except Exception:
                    if not champ_select.error_logged:
                        champ_select.error_logged = True
                        log(tr('Onverwachte fout in champ select (de app draait door):\n')
                            + traceback.format_exc(), cat="system", kind="error")
                stop.wait(CHAMP_SELECT_POLL)
                continue
            if champ_select.active:
                champ_select.reset()

            # ---- Live scorebord tijdens de game ----
            if phase in ("InProgress", "Reconnect") and time.monotonic() - last_live_update > 2:
                last_live_update = time.monotonic()
                try:
                    load_static(creds)
                except ConnectionError:
                    raise
                except Exception:
                    pass
                game = fetch_live_game(creds)
                if game:
                    try:
                        track_live_gold(game)
                    except Exception:
                        pass
                    try:
                        game["panel"] = ingame_panel(creds, game)
                    except Exception:
                        game["panel"] = None
                    UI.set(live=game)

            if time.monotonic() - last_week_check > 60:
                last_week_check = time.monotonic()
                try:
                    week_check()
                except Exception:
                    pass

            # ---- Queue-tijd voor het dashboard ----
            if phase == "Matchmaking":
                st, search = lcu_request(creds, "GET", "/lol-matchmaking/v1/search")
                if st == 200 and isinstance(search, dict):
                    UI.set(queue={"time": search.get("timeInQueue") or 0,
                                  "est": search.get("estimatedQueueTime") or 0})
            elif phase == "ReadyCheck":
                st, rc = lcu_request(creds, "GET", "/lol-matchmaking/v1/ready-check")
                if st == 200 and isinstance(rc, dict):
                    UI.set(queue={"time": 0, "est": 0, "rc": {"timer": rc.get("timer") or 0,
                                                               "response": rc.get("playerResponse") or ""}})
            else:
                UI.set(queue=None)
            # ---- Lobby (voor de queue-knop op het overzicht) ----
            if phase in ("Lobby", "Matchmaking") and time.monotonic() - last_lobby_check > 1.5:
                last_lobby_check = time.monotonic()
                st, lob = lcu_request(creds, "GET", "/lol-lobby/v2/lobby")
                UI.set(lobby=lobby_view(lob) if st == 200 and isinstance(lob, dict) else None)
            elif phase not in ("Lobby", "Matchmaking"):
                UI.set(lobby=None)

            # ---- Ready-check ----
            if phase != "ReadyCheck":
                rc_notified = False
            elif not AUTO_ACCEPT_ENABLED and not rc_notified:
                rc_notified = True
                notify("accept", tr("Match gevonden!"), tr("Auto-accept staat uit: accepteer zelf."), 0xF0B232)
            if phase == "ReadyCheck" and AUTO_ACCEPT_ENABLED:
                st, data = lcu_request(creds, "GET", "/lol-matchmaking/v1/ready-check")
                if (st == 200 and isinstance(data, dict)
                        and data.get("state") == "InProgress"
                        and data.get("playerResponse") == "None"):
                    log(tr('Match gevonden! Accepteren...'), cat="accept", kind="hl")
                    stop.wait(ACCEPT_DELAY)
                    s2, _ = lcu_request(creds, "POST", "/lol-matchmaking/v1/ready-check/accept")
                    if s2 in OK:
                        accepted_count += 1
                        UI.set(accepted=accepted_count)
                        log(tr('Geaccepteerd ✔  (totaal deze sessie: {p0})', p0=accepted_count), cat="accept", kind="success")
                        notify("accept", tr("Match gevonden!"),
                               tr("Fritz heeft de match geaccepteerd."), 0x0AC8B9)
                    else:
                        log(tr('Accepteren mislukt (status {p0}), ik probeer het zo opnieuw.', p0=s2), cat="accept", kind="error")
                stop.wait(0.3)
                continue

        except ConnectionError as e:
            status_once(tr('Verbinding met de client verbroken ({p0}).', p0=e), "error")
            creds = None
            UI.creds = None
            UI.set(connected=False, conn_msg="Verbinding verbroken, ik probeer opnieuw te verbinden...")
            champ_select.reset()
            stop.wait(RECONNECT_INTERVAL)
            continue

        stop.wait(POLL_INTERVAL)


def main():
    flags = {a for a in sys.argv[1:] if a.startswith("--")}
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    install_dirs = list(DEFAULT_INSTALL_DIRS)
    if args:
        install_dirs.insert(0, args[0])

    print("=" * 60)
    print("  Fritz Autopilot  -  Accept · Ban · Pick · Runes")
    print("=" * 60)
    load_build_cache()                       # builds van de laatste 6 uur: meteen beschikbaar

    if "--console" not in flags:
        url, already_running = start_dashboard()
        if already_running:
            print("De app draait al; ik open het dashboard opnieuw.")
            open_dashboard(url)
            return
        if url:
            print(f"  Dashboard: {url}")
            print("  Sluit dit venster (of klik 'Stop app') om de app te stoppen.")
            print("=" * 60)
            if "--no-browser" not in flags:
                UI.browser = open_dashboard(url)
                watch_dashboard(UI.browser)
            threading.Thread(target=ensure_shortcut, daemon=True).start()
            threading.Thread(target=taskbar_watch, args=(UI.stop_event,), daemon=True).start()
        else:
            print("  Dashboard kon niet starten; de app draait alleen in dit venster.")

    try:
        run_bot(install_dirs, UI.stop_event)
    except KeyboardInterrupt:
        print()
    log(tr('Gestopt. Tot de volgende game!'), cat="system", kind="info")
    time.sleep(1.0)   # het dashboard nog even laten zien dat de app stopt
    close_dashboard_windows()
    os._exit(0)       # alles stoppen, ook achtergrond-threads


# ---------------------------------------------------------------------------
# Vertalingen (Nederlands -> andere talen). Sleutel = de Nederlandse tekst.
# ---------------------------------------------------------------------------
UI_TEMPLATES = ["Al {p0} in de queue · verwacht {p1}", "Al {p0} in de queue", "Banlijst hangt af van je rol. Hovert bij {p0} s, bant bij {p1} s en slaat over wat een teamgenoot bant of wil spelen.", "Picklijst hangt af van je rol. Hovert na {p0} s en lockt bij minder dan {p1} s.", "client-poort {p0}", "{p0} (hovert)", "{p0}% gewonnen", "leren: {p0} · vanaf {p1} games", "{p0} games", "{p0} game", "nog {p0} games", "nog {p0} game", "Standaard voor {p0}; een profiel kan dit per champion aanpassen", "{p0} · {p1}", "Standaard voor {p0}; per champion aan te passen bij Champions"]
I18N.update(json.loads(r'''{
"en":{"Rol-statistieken geladen ({p0}, patch {p1}, {p2} champions).":"Role statistics loaded ({p0}, patch {p1}, {p2} champions).","beide teams zijn gemengd":"both teams are mixed","Gestopt. Tot de volgende game!":"Stopped. See you next game!","Kon rol-statistieken niet laden -> ik schat rollen op basis van het champion-type.":"Couldn't load role statistics -> I'll estimate roles from the champion type.","Actuele rol-statistieken van OP.GG geladen ({p0}, {p1} champions).":"Current role statistics loaded from OP.GG ({p0}, {p1} champions).","OP.GG-rolstatistieken niet beschikbaar -> ik gebruik de oudere lijst.":"OP.GG role statistics unavailable -> using the older list.","je team heeft al {p0:g} AD-champions":"your team already has {p0:g} AD champions","de tegenstanders hebben {p0} tanks (AP met Liandry's werkt goed tegen veel HP)":"the enemies have {p0} tanks (AP with Liandry's works well against lots of HP)","je team heeft al {p0:g} AP-champions":"your team already has {p0:g} AP champions","de tegenstanders hebben {p0} squishy champions":"the enemies have {p0} squishy champions","de tegenstanders hebben {p0} frontline-champions":"the enemies have {p0} frontline champions","Runes: de client zette '{p0}' terug als actieve pagina -> ik zet AutoRunes opnieuw.":"Runes: the client set '{p0}' back as the active page -> setting AutoRunes again.","{p0} ({p1:.0%} kans {p2})":"{p0} ({p1:.0%} chance {p2})","onbekend":"unknown","zelf samengesteld rond {p0}":"built around {p0}","Runes: alle runepagina's zijn bezet -> ik maak van je pagina '{p0}' de AutoRunes-pagina.":"Runes: all rune pages are taken -> turning your page '{p0}' into the AutoRunes page.","Runes: actieve pagina wisselen gaf status {p0}.":"Runes: switching the active page returned status {p0}.","je team heeft al {p0:g} AP-champions en de tegenstanders veel frontline":"your team already has {p0:g} AP champions and the enemies have lots of frontline","Locken nog niet gelukt (status {p0}), ik blijf het proberen...":"Lock-in hasn't worked yet (status {p0}), I'll keep trying..."," met nog {p0:.1f} s over":" with {p0:.1f} s left","gelocked":"locked","gebanned":"banned","Je hebt zelf een {p0} gehoverd -> ik blijf eraf deze champ select.":"You hovered a {p0} yourself -> I'll stay out of it this champ select."," (nog {p0:.0f} s)":" ({p0:.0f} s left)",", nog {p0:.0f} s":", {p0:.0f} s left","{p0} gehoverd ({p1}{p2}).":"{p0} hovered ({p1}{p2}).","Runes: ik zoek bij OP.GG de beste runes voor {p0} {p1}{p2}...":"Runes: looking up the best runes on OP.GG for {p0} {p1}{p2}...","Runes: de client blijft '{p0}' terugzetten; ik laat het zo.":"Runes: the client keeps setting '{p0}' back; I'll leave it.","Runes: staan uit voor {p0} {p1} (Instellingen) -> je runes blijven zoals ze zijn.":"Runes: turned off for {p0} {p1} (Settings) -> your runes stay as they are.","Geen runepagina ingesteld voor deze champion als {p0} -> je runes blijven zoals ze zijn.":"No rune page set for this champion as {p0} -> your runes stay as they are.","Tegenstanders (geschatte rollen): {p0}":"Enemies (estimated roles): {p0}","Runes: geen online runes gevonden en geen ingebouwde pagina voor deze champion -> je runes blijven zoals ze zijn.":"Runes: no online runes found and no built-in page for this champion -> your runes stay as they are.","Runes: voorkeur {p0} -> {p1}.":"Runes: preference {p0} -> {p1}.","{p0} ({p1} van {p2} gewonnen)":"{p0} ({p1} of {p2} won)","Runes niet ingesteld: {p0}. Pas de runes bovenaan het script aan.":"Runes not set: {p0}. Adjust the runes at the top of the script.","Runes ingesteld ✔  {p0}":"Runes set ✔  {p0}","Runes: poging {p0} mislukt: {p1}":"Runes: attempt {p0} failed: {p1}","Summoners: je hebt zelf spells gekozen -> die laat ik staan.":"Summoners: you picked your own spells -> I'll leave them.","{p0} staat nu {p1}.":"{p0} is now {p1}.","Verbonden met de League-client (poort {p0}).":"Connected to the League client (port {p0}).","Geen ban-actie voor jou gevonden in deze champ select.":"No ban action found for you in this champ select.","Ban-beurt gestart (het ban-vakje stond al op champion-id {p0}).":"Ban turn started (the ban slot was already set to champion id {p0}).","Jouw ban-beurt{p0}! Ik hover {p1} bij {p2:g} s en ban bij {p3:g} s.":"Your ban turn{p0}! I'll hover {p1} at {p2:g} s and ban at {p3:g} s.","Jouw pick-beurt{p0}! Ik lock {p1} zodra er minder dan {p2:g} seconden over zijn.":"Your pick turn{p0}! I'll lock {p1} once less than {p2:g} seconds are left.","Runes: OP.GG reageert te traag -> ik gebruik de ingebouwde runes.":"Runes: OP.GG is responding too slowly -> using the built-in runes.","Udyr: {p0} -> {p1}-runes.":"Udyr: {p0} -> {p1} runes.","; deze keuze: {p0} van {p1}":"; this choice: {p0} of {p1}","Jouw tegenstander: {p0} -> runes: {p1} voor {p2}.":"Your opponent: {p0} -> runes: {p1} for {p2}.","Jouw tegenstander: {p0} -> type: {p1} -> {p2}-runes voor {p3}.":"Your opponent: {p0} -> type: {p1} -> {p2} runes for {p3}.","Runes: ik geef het op voor deze game.":"Runes: giving up for this game.","Champ select gestart (queue {p0}), geen Ranked Solo/Duo -> auto-ban/pick doet niets.":"Champ select started (queue {p0}), not Ranked Solo/Duo -> auto-ban/pick does nothing."," en je vastgezette taakbalk-icoon":" and your pinned taskbar icon","Snelkoppeling op je bureaublad{p0} bijgewerkt naar {p1}.":"Desktop shortcut{p0} updated to {p1}.","Client gevonden, maar verbinden lukt niet -> {p0}":"Client found, but connecting fails -> {p0}","League-client niet gevonden, ik wacht tot je hem opstart...":"League client not found, waiting for you to start it...","Verbinding met de client verbroken ({p0}).":"Connection to the client lost ({p0}).","{p0} {p1} (door de client, toen de timer afliep).":"{p0} {p1} (by the client, when the timer ran out).","Je hebt zelf je {p0} gelocked.":"You locked your {p0} yourself."," -> geen enkele voorkeur beschikbaar, de app doet niets. Kies zelf!":" -> none of your preferences are available, the app does nothing. Pick yourself!"," -> geen ban beschikbaar, de app bant niets.":" -> no ban available, the app bans nothing.","Hoveren van {p0} ({p1}) lukt nog niet (status {p2}), ik probeer het opnieuw.":"Hovering {p0} ({p1}) hasn't worked yet (status {p2}), trying again.","Runes: OP.GG lukte niet ({p0}) -> ik gebruik de ingebouwde runes.":"Runes: OP.GG failed ({p0}) -> using the built-in runes.","Runes: met {p0} win je vaker als {p1} {p2}{p3} -> die gebruik ik.":"Runes: you win more often with {p0} as {p1} {p2}{p3} -> using that.","Tip: als {p0} {p1} won je het vaakst met {p2}{p3}. Zet 'Leren' in Instellingen op automatisch om die zelf te laten kiezen.":"Tip: as {p0} {p1} you won most often with {p2}{p3}. Set 'Learning' to automatic in Settings to let Fritz pick it.","Pick-order: wisselverzoek van {p0} geaccepteerd ✔":"Pick order: swap request from {p0} accepted ✔","Pick-order: wisselverzoek accepteren mislukt (status {p0}).":"Pick order: accepting the swap request failed (status {p0}).","Rol-wissel: verzoek van {p0} -> ik wijs het over {p1:g} s af (klik zelf op accepteren als je wilt ruilen).":"Role swap: request from {p0} -> I'll decline it in {p1:g} s (click accept yourself if you want to swap).","Summoners instellen lukt nog niet (status {p0}), ik probeer het opnieuw.":"Setting summoners hasn't worked yet (status {p0}), trying again.","Champ select Ranked Solo/Duo, jouw rol: {p0} -> ":"Champ select Ranked Solo/Duo, your role: {p0} -> ","Je rol is gewisseld naar {p0} -> ":"Your role changed to {p0} -> ","Snelkoppeling 'Fritz Autopilot' met bliksem-icoon op je bureaublad gezet.":"Shortcut 'Fritz Autopilot' with lightning icon placed on your desktop.","Match gevonden! Accepteren...":"Match found! Accepting...","Rol-wissel: {p0} wil ruilen, dan krijg jij {p1} -> geaccepteerd ✔":"Role swap: {p0} wants to swap, you'd get {p1} -> accepted ✔","Rol-wissel accepteren mislukt (status {p0}).":"Accepting the role swap failed (status {p0}).","Rol-wissel van {p0} afgewezen.":"Role swap from {p0} declined.","Rol-wissel afwijzen mislukt (status {p0}).":"Declining the role swap failed (status {p0}).","Build: geen items gevonden bij OP.GG -> geen item set.":"Build: no items found on OP.GG -> no item set.","Build: item set lukte niet ({p0}).":"Build: item set failed ({p0}).","Geaccepteerd ✔  (totaal deze sessie: {p0})":"Accepted ✔  (total this session: {p0})","Accepteren mislukt (status {p0}), ik probeer het zo opnieuw.":"Accepting failed (status {p0}), I'll try again shortly.","Build: item set '{p0}' staat in de winkel ✔{p1}":"Build: item set '{p0}' is in the shop ✔{p1}","Build: item set zetten lukte niet ({p0}).":"Build: setting the item set failed ({p0}).","Instellingen teruggezet naar de standaard.":"Settings reset to default.","Onverwachte fout in champ select (de app draait door):\n":"Unexpected error in champ select (the app keeps running):\n","alleen tank":"tank only","alleen damage":"damage only","App wordt gestopt via het dashboard.":"App is being stopped via the dashboard.","ranged AP-mage":"ranged AP mage","onbekend type":"unknown type","artillery-mage":"artillery mage","samengesteld":"custom-built","jouw eigen games":"your own games","ingebouwd":"built-in","ingebouwde pagina die bij je voorkeur past":"built-in page that matches your preference","je voorkeur kon niet worden toegepast":"your preference couldn't be applied","al gekozen door iemand anders":"already picked by someone else","niet kiesbaar (niet in bezit?)":"not pickable (not owned?)","al gebanned":"already banned","wordt al door een teamgenoot gebanned":"is already being banned by a teammate","wil een teamgenoot spelen":"a teammate wants to play it","is al gekozen":"is already picked","staat in je eigen picklijst":"is in your own pick list","niet te bannen":"can't be banned","aan":"on","uit":"off","oude cache":"old cache","Verbinding verbroken, ik probeer opnieuw te verbinden...":"Connection lost, trying to reconnect...","Overzicht":"Overview","Statistieken":"Statistics","Instellingen":"Settings","Taal":"Language","Verbonden met League":"Connected to League","Wachten op League-client":"Waiting for League client","Verbinden...":"Connecting...","Wachten op client":"Waiting for client","Verbonden":"Connected","Opstarten...":"Starting up...","Vandaag":"Today","LP vandaag":"LP today","Sessie":"Session","Maak een lobby aan, de app staat paraat.":"Create a lobby, the app is standing by.","In de lobby":"In the lobby","Start de queue, ik hou de wacht.":"Start the queue, I'm keeping watch.","In de queue":"In queue","Op zoek naar een match...":"Looking for a match...","Match gevonden!":"Match found!","Laadscherm":"Loading screen","Succes daar op de Rift!":"Good luck out there on the Rift!","Veel plezier. Ik wacht hier op de volgende.":"Have fun. I'll be waiting here for the next one.","Na de game":"After the game","Statistieken laden...":"Loading statistics...","Klaar voor de volgende? Start de queue.":"Ready for the next one? Start the queue.","Klik op reconnect in de client.":"Click reconnect in the client.","Wordt automatisch geaccepteerd...":"Accepting automatically...","Auto-accept staat uit, klik zelf op accepteren!":"Auto-accept is off, click accept yourself!","Ik hou ban, pick en runes in de gaten.":"I'm keeping an eye on bans, picks and runes.","Al {p0} in de queue · verwacht {p1}":"{p0} in queue · estimated {p1}","Al {p0} in de queue":"{p0} in queue","Accepteert de match-popup automatisch, zodat je weg kunt tijdens de queue.":"Automatically accepts the match pop-up, so you can step away during queue.","Banlijst hangt af van je rol. Hovert bij {p0} s, bant bij {p1} s en slaat over wat een teamgenoot bant of wil spelen.":"Ban list depends on your role. Hovers at {p0} s, bans at {p1} s and skips what a teammate bans or wants to play.","Picklijst hangt af van je rol. Hovert na {p0} s en lockt bij minder dan {p1} s.":"Pick list depends on your role. Hovers after {p0} s and locks with less than {p1} s left.","Schat je tegenstander in jouw rol en zet runes die passen bij je champion, rol en tegenstander.":"Estimates your lane opponent and sets runes that fit your champion, role and opponent.","Nog geen tegenstander bekend.":"No opponent known yet.","Logboek":"Log","Nieuwe meldingen ↓":"New messages ↓","Nog niets gebeurd.":"Nothing happened yet.","client-poort {p0}":"client port {p0}","Wissel":"Swap","Systeem":"System","App gestopt":"App stopped","Start de app opnieuw om verder te gaan.":"Restart the app to continue.","App wordt afgesloten...":"App is closing...","Alles wordt gestopt, dit venster sluit vanzelf.":"Everything is stopping, this window will close by itself.","Zeker? Klik nog eens":"Sure? Click again","Nog geen champ select":"No champ select yet","Zodra je champ select ingaat, zie je hier beide teams.":"Once you enter champ select, you'll see both teams here.","Jouw team":"Your team","Tegenstanders":"Enemies","Bannen & kiezen":"Banning & picking","Voorkeuze":"Pick intent","Laatste voorbereiding":"Final preparation","Game start":"Game starting","Champ select (afgelopen)":"Champ select (ended)","{p0} (hovert)":"{p0} (hovering)","nog niet gekozen":"not picked yet","kiest nog":"still picking","nog niet gekozen ·":"not picked yet ·","kiest nog ·":"still picking ·","bant nu":"banning now","kiest nu":"picking now","jij":"you","Speeltijd":"Game time","een speeldag loopt van 06:00 tot 06:00":"a play day runs from 06:00 to 06:00","{p0}% gewonnen":"{p0}% won","Ranked vandaag":"Ranked today","sinds 06:00":"since 06:00","Rang":"Rank","Nog geen gegevens. Zodra Fritz met League verbonden is, verschijnt hier je sessie.":"No data yet. Once Fritz is connected to League, your session will appear here.","Champions vandaag":"Champions today","Winst":"Win","Verlies":"Loss","Vandaag nog geen games gespeeld.":"No games played today yet.","Wat werkt voor jou":"What works for you","leren: {p0} · vanaf {p1} games":"learning: {p0} · from {p1} games","alleen tips":"tips only","automatisch gebruiken":"use automatically","nog {p0} games":"{p0} more games","nog {p0} game":"{p0} more game","BESTE":"BEST","Nog geen games met runes bekend. Na elke game leert Fritz welke rune pages voor jou het beste werken.":"No games with runes known yet. After every game Fritz learns which rune pages work best for you.","Laatste games":"Recent games","Rol":"Role","Tegen":"Against","Nog geen games.":"No games yet.","Algemeen":"General","Opgeslagen ✔":"Saved ✔","Per rol":"Per role","Pick-volgorde":"Pick order","De eerste beschikbare wordt gekozen · sleep om te ordenen":"The first available one is picked · drag to reorder","De eerste beschikbare wordt gebanned · sleep om te ordenen":"The first available one is banned · drag to reorder","Champion toevoegen...":"Add champion...","Toevoegen":"Add","Verwijderen":"Remove","Leeg: Fritz pickt in deze rol niets.":"Empty: Fritz picks nothing in this role.","Leeg: Fritz bant in deze rol niets.":"Empty: Fritz bans nothing in this role.","Standaard voor {p0}; een profiel kan dit per champion aanpassen":"Default for {p0}; a profile can change this per champion","(altijd in de jungle)":"(always in the jungle)","Champion-profielen":"Champion profiles","Voorkeuren per champion. Een profiel voor één rol gaat voor 'alle rollen'.":"Preferences per champion. A profile for one role takes priority over 'all roles'.","Stijl":"Style","Alle rollen":"All roles","Automatisch":"Automatic","Fritz-pagina's":"Fritz pages","Niet aanpassen":"Don't change","Geen voorkeur":"No preference","Alleen tank":"Tank only","Alleen damage":"Damage only","Standaard":"Default","Profiel verwijderen":"Remove profile","Nog geen profielen: Fritz gebruikt overal de standaard.":"No profiles yet: Fritz uses the defaults everywhere.","Profiel toevoegen":"Add profile","Runes 'Automatisch': OP.GG, behalve voor champions met eigen Fritz-pagina's (Sion, Udyr). Een vaste keystone of tank/damage-voorkeur wint altijd: past de pagina niet, dan kiest Fritz een eigen pagina die wel past.":"Runes 'Automatic': OP.GG, except for champions with their own Fritz pages (Sion, Udyr). A fixed keystone or tank/damage preference always wins: if the page doesn't fit, Fritz picks its own page that does.","Overig":"Other","Build van OP.GG als item set in de winkel zetten":"Put the OP.GG build in the shop as an item set","(per profiel uit te zetten)":"(can be turned off per profile)","Leren van mijn eigen games:":"Learn from my own games:","Uit":"Off","Alleen tips in het logboek":"Tips in the log only","Automatisch de beste pagina gebruiken":"Automatically use the best page","pas na minstens 4 games met een pagina":"only after at least 4 games with a page","Standaard herstellen":"Restore defaults","zet pick/ban-lijsten, spells en profielen terug naar de standaard van het script":"resets pick/ban lists, spells and profiles to the script's defaults","Zeker weten?":"Are you sure?","Instellingen laden lukte niet.":"Loading settings failed.","Laden...":"Loading...","Runes laden...":"Loading runes...","De runebomen zijn nog niet beschikbaar. Start League (of zorg voor internet) en open dit tabblad opnieuw.":"The rune trees aren't available yet. Start League (or make sure you have internet) and open this tab again.","Deze pagina's gebruikt Fritz bij runebron 'Fritz-pagina's', en bij 'Automatisch' voor Sion, Udyr en voor elke champion/rol waarvoor je hier zelf iets hebt gemaakt of aangepast. Je voorkeuren uit de profielen (vaste keystone, tank/damage) gaan altijd voor.":"Fritz uses these pages with rune source 'Fritz pages', and with 'Automatic' for Sion, Udyr and every champion/role you created or changed something for here. Your profile preferences (fixed keystone, tank/damage) always take priority.","eigen":"own","aangepast":"changed","Nieuwe set":"New set","Kies links een set.":"Choose a set on the left.","Aangepast (standaard van Fritz staat nog bewaard)":"Changed (Fritz's default is still saved)","Standaard van Fritz":"Fritz default","Jouw eigen set":"Your own set","Hele set terug naar standaard":"Reset whole set to default","Set verwijderen":"Delete set","Fritz kiest de variant op basis van het type van je lane-tegenstander. Een stipje = wijkt af van Standaard.":"Fritz picks the variant based on your lane opponent's type. A dot = differs from Default.","Primair":"Primary","Secundair":"Secondary","Deze pagina voor alle types gebruiken":"Use this page for all types","Deze variant terug naar standaard":"Reset this variant to default","Variant gelijk aan Standaard maken":"Make variant equal to Default","wachten tot alle tegenstanders gelocked zijn ({p0}/{p1} bekend)...":"waiting until all opponents have locked in ({p0}/{p1} known)...","Tegenstander {p0}":"Opponent {p0}","Poke-mage":"Poke mage","Artillery-mage":"Artillery mage","OP.GG-winrate {p0:.1%}":"OP.GG win rate {p0:.1%}","jij {p0}W {p1}L":"you {p0}W {p1}L","{p0} tips in het Live-tabblad":"{p0} tips in the Live tab","Matchup {p0} tegen {p1}: {p2}.":"Matchup {p0} vs {p1}: {p2}.","jij: {p0}W {p1}L als {p2}":"you: {p0}W {p1}L as {p2}","sterk tegen {p0} ({p1:.0%})":"strong against {p0} ({p1:.0%})","je team mist AP-schade":"your team lacks AP damage","je team mist AD-schade":"your team lacks AD damage","veel ervaring ({p0}k punten)":"lots of experience ({p0}k points)","past goed als {p0}":"fits well as {p0}","uit je eigen pool":"from your own pool","Suggesties voor {p0}: {p1}. Klik er een aan in het Live-tabblad om hem te hoveren; locken doe je zelf.":"Suggestions for {p0}: {p1}. Click one in the Live tab to hover it; you lock in yourself.","{p0} gehoverd op jouw verzoek. Locken doe je zelf.":"{p0} hovered at your request. You lock in yourself.","Hoveren van {p0} lukte niet (status {p1}).":"Hovering {p0} failed (status {p1}).","Promotie naar {p0}!":"Promoted to {p0}!","Gedegradeerd naar {p0}.":"Demoted to {p0}.","Jij":"You","Teamgenoot {p0}":"Teammate {p0}","laden...":"loading...","Geen tips gevonden voor deze matchup.":"No tips found for this matchup.","Winrate van jouw champion tegen deze tegenstander (OP.GG)":"Win rate of your champion against this opponent (OP.GG)","Jij vs {p0}":"You vs {p0}","Jij als {p0}":"You as {p0}","Suggesties voor {p0}":"Suggestions for {p0}","klik om te hoveren, locken doe je zelf":"click to hover, you lock in yourself","jouw gemiddelde op {p0}":"your average on {p0}","jouw gemiddelde als {p0}":"your average as {p0}","jouw gemiddelde":"your average","Schade/min":"Damage/min","Sluiten":"Close","Streepje = {p0} ({p1} games)":"Line = {p0} ({p1} games)","Nog geen eerdere games om mee te vergelijken.":"No earlier games to compare with yet.","7 dagen":"7 days","30 dagen":"30 days","Alles":"All","Fritz houdt vanaf nu je LP bij. Na een paar ranked games verschijnt hier je grafiek.":"Fritz now keeps track of your LP. After a few ranked games your graph appears here.","Promotie":"Promotion","Degradatie":"Demotion","nu":"now","LP-verloop":"LP history","Laatste game":"Last game","Dashboard laten meekleuren met de splash art van je gekozen champion":"Tint the dashboard with the splash art of your chosen champion","Discord weigert de webhook (HTTP {p0}). Klopt de link nog?":"Discord rejects the webhook (HTTP {p0}). Is the link still correct?","Geen verbinding met Discord ({p0}).":"No connection to Discord ({p0}).","Tussen haakjes: verschil met je gemiddelde ({p0} games).":"In brackets: difference from your average ({p0} games).","Dit is geen Discord-webhooklink. Die begint met https://discord.com/api/webhooks/":"This is not a Discord webhook link. It starts with https://discord.com/api/webhooks/","Stel eerst een webhook-link in.":"Set a webhook link first.","Test van Fritz Autopilot":"Test from Fritz Autopilot","Het werkt! Hier komen je meldingen binnen.":"It works! Your notifications will arrive here.","Fritz heeft de match geaccepteerd. Champ select begint zo: kom maar terug naar je pc.":"Fritz accepted the match. Champ select starts soon: time to get back to your PC.","Auto-accept staat uit: accepteer zelf, je hebt maar een paar seconden.":"Auto-accept is off: accept yourself, you only have a few seconds.","Kies zelf je champion":"Pick your champion yourself","Geen van je picks voor {p0} is beschikbaar, dus Fritz pickt niets.":"None of your picks for {p0} are available, so Fritz won't pick anything.","Suggesties:":"Suggestions:","Lettertype":"Font","Klassiek":"Classic","Strak":"Clean","Rond":"Rounded","Lijkt het meest op de League-client":"Closest to the League client","Klassieke koppen, moderne tekst":"Classic headings, modern text","Strak en heel goed leesbaar":"Clean and very readable","Smalle HUD-letters zoals op streams":"Narrow HUD letters like on streams","Futuristisch, met een tech-randje":"Futuristic, with a tech edge","Windows-lettertype, werkt ook zonder internet":"Windows font, works without internet too","Zacht en vriendelijk":"Soft and friendly","Versturen...":"Sending...","Gelukt! Kijk in je Discord-kanaal.":"Done! Check your Discord channel.","Laatste melding mislukt:":"Last notification failed:","Meldingen op Discord":"Discord notifications","handig als je tijdens de queue weg bent: je krijgt een melding op je telefoon":"handy when you're away during the queue: you get a notification on your phone","Webhook ingesteld":"Webhook set","plak een nieuwe link om te vervangen":"paste a new link to replace it","Opslaan":"Save","Match gevonden (geaccepteerd, of accepteer zelf)":"Match found (accepted, or accept yourself)","Je moet zelf kiezen (geen van je picks beschikbaar)":"You need to pick yourself (none of your picks available)","Rapportkaart na elke game":"Report card after every game","Zo maak je een webhook: Discord → jouw server → Serverinstellingen → Integraties → Webhooks → Nieuwe webhook → kies een kanaal → Webhook-URL kopiëren. Plak die link hierboven. Zet op je telefoon de meldingen van dat kanaal op 'Alle berichten'.":"How to make a webhook: Discord → your server → Server Settings → Integrations → Webhooks → New Webhook → choose a channel → Copy Webhook URL. Paste that link above. On your phone, set that channel's notifications to 'All Messages'.","Discord-meldingen":"Discord notifications","Meldingen gaan naar je telefoon.":"Notifications go to your phone.","Meldingen staan uit.":"Notifications are off.","Nog geen webhook ingesteld.":"No webhook set yet.","Zelf kiezen":"Pick yourself","Rapport":"Report","Instellen":"Set up","Nog geen melding verstuurd.":"No notification sent yet.","Laatste melding om {p0} ✔":"Last notification at {p0} ✔","Meldingen aan":"Notifications on","Meldingen gaan naar Discord.":"Notifications go to Discord.","handig als je tijdens de queue even weg bent":"handy when you step away during the queue","Fritz heeft de match geaccepteerd.":"Fritz accepted the match.","Auto-accept staat uit: accepteer zelf.":"Auto-accept is off: accept yourself.","Geen van je picks voor {p0} is beschikbaar.":"None of your picks for {p0} are available.","▲▼ = verschil met je gemiddelde ({p0} games)":"▲▼ = difference from your average ({p0} games)","Champion van de dag":"Champion of the day","klik op een champion voor de banner":"click a champion to show it in the banner","klik op een game voor details":"click a game for details","In de banner zetten":"Show in the banner","{p0} op rij gewonnen":"{p0} wins in a row","{p0} op rij verloren":"{p0} losses in a row","Voor deze game heeft Fritz geen extra statistieken.":"Fritz has no extra stats for this game.","Duur":"Duration","Winrate":"Win rate","Andere artwork":"Other artwork","Placements ({p0} games te gaan)":"Placements ({p0} games left)","je team heeft bijna geen frontline ({p0})":"your team has almost no frontline ({p0})","je team heeft al genoeg frontline ({p0})":"your team already has enough frontline ({p0})","je lane-tegenstander is een assassin: als tank overleef je beter":"your lane opponent is an assassin: you survive better as a tank","vast ingesteld":"set to always","je team weinig frontline heeft, of je lane-tegenstander een assassin is":"your team has little frontline, or your lane opponent is an assassin","de tegenstanders veel frontline hebben":"the enemies have a lot of frontline","je team al veel AP heeft, of de tegenstanders veel squishy champions hebben":"your team already has a lot of AP, or the enemies have many squishy champions","je team al veel AD heeft, of de tegenstanders veel tanks hebben":"your team already has a lot of AD, or the enemies have many tanks","nooit vanzelf (alleen als standaard of vast)":"never on its own (only as default or fixed)","en als niets anders past":"and when nothing else fits","Kies links een champion of voeg er een toe.":"Pick a champion on the left or add one.","Annuleren":"Cancel","Klaar":"Done","Altijd":"Always","Fritz kiest dit als":"Fritz picks this when","van Fritz":"from Fritz","Runes bewerken":"Edit runes","Als standaard":"Make default","Kopie maken":"Duplicate","Verbergen":"Hide","Nieuwe playstyle":"New playstyle","Naam, bijv. AP of Tank":"Name, e.g. AP or Tank","Fritz begint met een kopie van je standaard-pagina; die pas je daarna aan.":"Fritz starts with a copy of your default page; adjust it afterwards.","Playstyle toevoegen":"Add playstyle","Deze rol gebruikt nu de instellingen voor 'alle rollen'. Pas je hier iets aan, dan geldt dat alleen voor deze rol.":"This role currently uses the settings for 'all roles'. If you change something here, it only applies to this role.","Hoe kiest Fritz je runes?":"How does Fritz pick your runes?","Slim per game":"Smart per game","Fritz kiest per game de playstyle die het best past bij je matchup en beide teams.":"Each game, Fritz picks the playstyle that best fits your matchup and both teams.","Altijd dezelfde":"Always the same","Altijd dezelfde playstyle, bijvoorbeeld als je altijd tank wilt spelen.":"Always the same playstyle, for example if you always want to play tank.","De runes die nu het best scoren voor deze matchup (internet nodig).":"The runes that currently perform best for this matchup (needs internet).","Fritz laat je runes met rust.":"Fritz leaves your runes alone.","Vaste keystone":"Fixed keystone","Voorkeur":"Preference","Elke playstyle heeft een eigen rune page. De bovenste is de standaard.":"Each playstyle has its own rune page. The top one is the default.","Voeg een tweede playstyle toe (bijv. AP of Tank) om Fritz per game te laten kiezen.":"Add a second playstyle (e.g. AP or Tank) to let Fritz choose each game.","Nog geen eigen playstyles: Fritz gebruikt OP.GG. Voeg er een toe om je eigen rune page te gebruiken.":"No playstyles of your own yet: Fritz uses OP.GG. Add one to use your own rune page.","Verborgen":"Hidden","Runes van":"Runes for","Spells en build":"Spells and build","Standaard van de rol":"Role default","Build van OP.GG als item set":"OP.GG build as item set","Runes, playstyles, spell en build per champion en rol":"Runes, playstyles, spell and build per champion and role","Per champion instellen":"Set up per champion","Bijvoorbeeld: Sion mid met een Tank- en een AP-pagina, en Fritz laten kiezen welke past bij de matchup. Of altijd tank.":"For example: Sion mid with a Tank and an AP page, and let Fritz choose which fits the matchup. Or always tank.","(per champion uit te zetten)":"(can be turned off per champion)","Standaard voor {p0}; per champion aan te passen bij Champions":"Default for {p0}; change per champion under Champions","Jouw lane: {p0} vs {p1}":"Your lane: {p0} vs {p1}","{p0} als {p1} (OP.GG)":"{p0} as {p1} (OP.GG)","Andere lanes ({p0})":"Other lanes ({p0})","Jouw ervaring: {p0} games":"Your experience: {p0} games","Synergie met je team":"Synergy with your team","OP.GG-gegevens laden...":"Loading OP.GG data...","Nog te weinig gegevens voor een schatting.":"Not enough data for an estimate yet.","Winkans":"Win chance","schatting van Fritz":"Fritz's estimate","zekerheid: {p0}":"confidence: {p0}","laag":"low","redelijk":"fair","hoog":"high","voordeel":"favoured","gelijk":"even","lastig":"tough","Hoe zeker Fritz is dat deze tegenstander in deze lane speelt":"How sure Fritz is that this opponent plays this lane","gank hier":"gank here","Alle lanes":"All lanes","OP.GG-winrate van je teamgenoot tegen zijn lane-tegenstander":"OP.GG win rate of your teammate against their lane opponent","{p0}: tegenstander nog niet bekend.":"{p0}: opponent not known yet.","{p0} staat sterk tegen {p1}: een gank hier zet de lane op voorsprong.":"{p0} is strong against {p1}: a gank here puts the lane ahead.","{p0} heeft het lastig tegen {p1}: kom vroeg helpen voordat de lane wegloopt.":"{p0} has a tough time against {p1}: help early before the lane gets away.","Gelijke lane tegen {p0}: gank als ze ver naar voren staan.":"Even lane against {p0}: gank when they push up too far.","Nog geen OP.GG-gegevens voor {p0} tegen {p1}.":"No OP.GG data yet for {p0} against {p1}.","Jij + {p0} winnen samen {p1}":"You + {p0} win {p1} together","eerst hier":"start here","Jij bent sterker dan {p0}: invaden en counterjungle kan lonen.":"You are stronger than {p0}: invading and counter-jungling can pay off.","{p0} wint het 1-tegen-1: ward je buffs en vermijd vroege gevechten in je jungle.":"{p0} wins the 1v1: ward your buffs and avoid early fights in your jungle.","Jungle-duel tegen {p0} is gelijk: speel mee met je laners.":"The jungle duel against {p0} is even: play around your laners.","Gank-plan":"Gank plan","waar je ganks het meest opleveren":"where your ganks pay off most","Wachten op meer picks...":"Waiting for more picks...","wie komt er ganken?":"who's coming to gank?","Vijandelijke jungler":"Enemy jungler","Geen tips gevonden.":"No tips found.","De vijandelijke jungler is nog niet bekend.":"The enemy jungler isn't known yet.","(na je deadline)":"(after your deadline)","2+ vision score per minuut":"2+ vision score per minute","4 kills achter elkaar":"4 kills in a row","5 kills achter elkaar":"5 kills in a row","5 wins op rij":"5 wins in a row","9+ CS per minuut":"9+ CS per minute","Ban-advies":"Ban advice","Beide teams zijn het sterkst in het {p0} van de game.":"Both teams are strongest in the {p0} of the game.","Beste champion":"Best champion","Daarmee kan {p0} instappen of wegkomen: blijf uit de buurt als die klaar staat.":"That lets {p0} engage or escape: stay out of range while it is up.","De goudgrafiek komt eraan zodra de client de tijdlijn heeft...":"The gold graph appears as soon as the client has the timeline...","De vijand doet vooral AD-schade ({p0}%): armor loont, bijvoorbeeld Plated Steelcaps.":"The enemy deals mostly AD damage ({p0}%): armor pays off, for example Plated Steelcaps.","De vijand doet vooral magic damage ({p0}%): magic resist loont, bijvoorbeeld Mercury's Treads.":"The enemy deals mostly magic damage ({p0}%): magic resist pays off, for example Mercury's Treads.","Die geeft {p0}: ga niet alleen vechten als die klaar staat.":"It applies {p0}: avoid fighting alone while it is up.","Doel gehaald!":"Goal reached!","Eerste item":"First item","Farmmachine":"Farming machine","Fritz maakt je rapportkaart...":"Fritz is making your report card...","Fritz schat je winkans op {p0}%.":"Fritz estimates your win chance at {p0}%.","Geen rank-doel":"No rank goal","Goud":"Gold","Goudverschil":"Gold difference","Hoogtepunt":"Highlight","In je gewonnen games met {p0} sterf je gemiddeld {p1:.1f}x, in verloren games {p2:.1f}x: minder sterven is hier de sleutel.":"In your won games on {p0} you die {p1:.1f} times on average, in lost games {p2:.1f} times: dying less is the key here.","Item-advies":"Item advice","Je LP gaat de laatste twee weken niet omhoog.":"Your LP hasn't gone up in the last two weeks.","Je kunt hem kopen!":"You can buy it!","Je rapportkaart, de goudgrafiek en je badges staan hieronder.":"Your report card, the gold graph and your badges are below.","Je wint vooral als je farmt: {p0:.1f} CS/min in je wins tegen {p1:.1f} in je losses.":"You mostly win when you farm: {p0:.1f} CS/min in your wins versus {p1:.1f} in your losses.","Jij met {p0}: daarna kun je harder traden.":"You with {p0}: after that you can trade harder.","Jij tegen {p0}":"You vs {p0}","Jouw doel":"Your goal","Jouw lessen":"Your lessons","Jouw team is het sterkst {p0}, de vijand {p1}.":"Your team is strongest {p0}, the enemy {p1}.","Jouw week in League":"Your week in League","KDA van 10 of meer":"KDA of 10 or more","Lane per fase":"Lane by phase","Met dit tempo: {p0}":"At this pace: {p0}","Met {p0} win je {p1} van de {p2} games tegen een {p3} (normaal {p4}%).":"On {p0} you win {p1} of {p2} games against a {p3} (normally {p4}%).","Na een paar dagen spelen rekent Fritz je tempo uit.":"After a few days of playing, Fritz works out your pace.","Nog {p0} goud":"{p0} gold to go","Onverwachte fout in champ select (de app draait door):\\n":"Unexpected error in champ select (the app keeps running):\\n","Op dreef":"On fire","Perfecte game":"Perfect game","Samen met {p0}":"Playing with {p0}","Speel een ranked game, dan weet Fritz waar je staat.":"Play a ranked game so Fritz knows where you stand.","Stel een doel in, bijvoorbeeld Platinum IV voor 1 januari. Fritz houdt bij hoe snel je erheen gaat.":"Set a goal, for example Platinum IV by January 1. Fritz tracks how fast you are getting there.","Tegen {p0}":"Against {p0}","Tips aan het begin van elke game":"Tips at the start of every game","Tips voor deze game":"Tips for this game","Twee assassins in het andere team: speel veilig en denk aan Zhonya's of Guardian Angel.":"Two assassins on the other team: play safe and consider Zhonya's or Guardian Angel.","Uiterlijk op":"No later than","Vanaf level 6 heeft {p0} {p1} (R, {p2} s cooldown).":"From level 6, {p0} has {p1} (R, {p2} s cooldown).","Variant per type lane-tegenstander (optioneel). Een stipje = wijkt af van Standaard.":"Variant per lane opponent type (optional). A dot = differs from Default.","Veel crowd control bij de vijand: Mercury's Treads of Cleanse helpen je om niet vast te staan.":"Lots of crowd control on the enemy team: Mercury's Treads or Cleanse keep you from getting locked down.","Veel frontline bij de vijand: {p0} helpt je door hun tanks heen.":"Lots of frontline on the enemy team: {p0} helps you get through their tanks.","Volgende item":"Next item","Weekoverzicht op zondagavond":"Weekly summary on Sunday evening","Ziener":"Seer","begin":"early part","boven = jouw team voor":"above = your team ahead","doel":"goal","geen dash":"no dash","gewonnen na 5k goud achter":"won after being 5k gold behind","gewonnen zonder te sterven":"won without dying","goud":"gold","in het midden van de game":"in the mid game","jij wint {p0} van de {p1} games ertegen":"you win {p0} of {p1} games against it","laat":"late","laat in de game":"late in the game","midden":"mid","vroeg":"early","vroeg in de game":"early in the game","nog {p0} LP":"{p0} LP to go","op basis van je eigen games":"based on your own games","rank en CS/min":"rank and CS/min","schade, frontline, crowd control en wanneer elk team sterk is":"damage, frontline, crowd control and when each team is strong","sterk: {p0}":"strong: {p0}","tegen hun teamsamenstelling":"against their team comp","uit je eigen games":"from your own games","verdiend in je games":"earned in your games","voor jouw {p0}":"for your {p0}","voor {p0}":"by {p0}","{p0} LP per dag":"{p0} LP per day","{p0} champions met healing: koop op tijd anti-heal ({p1}).":"{p0} champions with healing: buy anti-heal in time ({p1}).","{p0} heeft geen dash: makkelijk te ganken.":"{p0} has no dash: easy to gank.","{p0} heeft {p1}: gank samen.":"{p0} has {p1}: gank together.","{p0} kan wegkomen met {p1} ({p2}): gank als die op cooldown is.":"{p0} can escape with {p1} ({p2}): gank when it is on cooldown.","{p0} van {p1} core items":"{p0} of {p1} core items","{p0} wint maar {p1}% tegen deze champion (OP.GG)":"{p0} wins only {p1}% against this champion (OP.GG)","{p0} wordt een stuk sterker met {p1}.":"{p0} gets a lot stronger with {p1}.","Officiële video's + mijn eigen artwork":"Official videos + my own artwork","Alleen mijn eigen artwork (map eigen_art)":"Only my own artwork (eigen_art folder)","{p0} eigen bestanden":"{p0} own files","nog geen eigen bestanden: dan blijven de officiële video's te zien":"no own files yet: the official videos stay visible until then","1 eigen bestand":"1 own file","'s avonds":"in the evening","'s middags":"in the afternoon","'s nachts":"at night","'s ochtends":"in the morning","Alle games":"All games","Avond":"Evening","Beste bondgenoten":"Best allies","CS verschil op 10 minuten":"CS difference at 10 minutes","Dag van de week":"Day of the week","Dagdeel":"Time of day","De Carry":"The Carry","De Objective-jager":"The Objective Hunter","De Overlever":"The Survivor","De Strateeg":"The Strategist","De Teamfighter":"The Teamfighter","De schade en de kills komen bij jou vandaan. Jouw team speelt om jou heen.":"The damage and the kills come from you. Your team plays around you.","Fritz analyseert de rest op de achtergrond":"Fritz is analysing the rest in the background","Fritz haalt je games één voor één op en vergelijkt je met de andere 9 spelers. Na 3 games zie je hier je profiel.":"Fritz fetches your games one by one and compares you with the other 9 players. After 3 games your profile appears here.","Game in je sessie":"Game in your session","Het Bolwerk":"The Bulwark","Je gaat zelden dood en bouwt rustig een voorsprong op. Geduld is jouw wapen.":"You rarely die and calmly build a lead. Patience is your weapon.","Je speelstijl wordt berekend":"Calculating your playstyle","Jij vangt de klappen op en zet de tegenstanders vast. Zonder jou valt je team om.":"You soak up the hits and lock the enemies down. Without you, your team falls apart.","Jij vs. je lobby":"You vs. your lobby","Jij ziet de map: vision, roams en het juiste gevecht op het juiste moment.":"You see the map: vision, roams and the right fight at the right time.","Jouw speelstijl":"Your playstyle","Kwam je vaker tegen":"Met more than once","Lastigste tegenstanders":"Toughest opponents","Lengte (minuten)":"Length (minutes)","Met en tegen wie":"With and against whom","Middag":"Afternoon","Na een stuk of tien games vindt Fritz de eerste patronen in je spel.":"After about ten games Fritz finds the first patterns in your play.","Nacht":"Night","Nog even spelen":"Keep playing","Nog geen games":"No games yet","Ochtend":"Morning","Overleven":"Survival","Persoonlijke records":"Personal records","Schade":"Damage","Speel een paar games op Summoner's Rift, dan laat Fritz hier zien wat voor speler je bent.":"Play a few games on Summoner's Rift and Fritz will show you what kind of player you are.","Torens, draken en barons: jij speelt om de map, niet om kills.":"Towers, dragons and barons: you play for the map, not for kills.","Vaste teamgenoten":"Regular teammates","Waar gevochten wordt, ben jij erbij. Bijna elke kill van je team heeft jouw naam erop.":"Wherever there's a fight, you're in it. Almost every kill of your team has your name on it.","Wanneer win je?":"When do you win?","Wist je dat…?":"Did you know…?","blauw":"blue","de meeste schade van de hele lobby":"the most damage in the whole lobby","de opvallendste dingen uit jouw games":"the most striking things from your games","en dan win je {p0}% van je games":"and then you win {p0}% of your games","en {p0}% als de tegenstander hem pakt":"and {p0}% when the enemy takes it","games gewonnen waarin je team op 15 min 2k+ goud achter stond":"games won where your team was 2k+ gold behind at 15 min","games verloren terwijl je team op 15 min 2k+ goud voor stond":"games lost while your team was 2k+ gold ahead at 15 min","geanalyseerd":"analysed","gemiddeld over {p0} games · een gelijk deel is 20%":"average over {p0} games · an equal share is 20%","gemiddeld tegen je lane-tegenstander":"on average against your lane opponent","goud tegen je lane-tegenstander op 15 min":"gold against your lane opponent at 15 min","je beste champion · {p0} games":"your best champion · {p0} games","je gemiddelde plek tussen de 10 spelers (1 = beste)":"your average place among the 10 players (1 = best)","je langste winreeks in deze games":"your longest win streak in these games","veel gespeeld ({p0} games), maar het kost je LP":"played a lot ({p0} games), but it costs you LP","jij doet mee aan {p0} van de 10 kills van je team":"you're involved in {p0} of every 10 kills of your team","lane gewonnen":"lane won","lane verloren":"lane lost","legendarisch":"legendary","maar {p0}% {p1} · {p2} games":"but {p0}% {p1} · {p2} games","met een vleugje":"with a touch of","na 2 verlies":"after 2 losses","normaal":"normally","rood":"red","tegen {p0}% in je eerste twee games · {p1} sessies":"vs {p0}% in your first two games · {p1} sessions","tegen {p0}% normaal · tijd voor een pauze?":"vs {p0}% normally · time for a break?","tegen {p0}% {p1} · {p2} games":"vs {p0}% {p1} · {p2} games","uur":"hours","van de schade van je team komt van jou":"of your team's damage comes from you","van de {p0} games · daarvan won je er {p1}":"of the {p0} games · you won {p1} of those","van je lanes win je (goud op 15 min)":"of your lanes you win (gold at 15 min)","van je verliespartijen eindigt in een surrender":"of your losses end in a surrender","voorsprongen weggegeven":"leads thrown away","wij eerst":"us first","winrate aan de blauwe kant":"win rate on the blue side","winrate als je 3 keer of minder doodgaat":"win rate when you die 3 times or less","winrate als jij bij first blood betrokken bent":"win rate when you're involved in first blood","winrate als jouw team de eerste toren pakt":"win rate when your team takes the first tower","winrate als ze in je team zitten of tegen je spelen":"win rate when they're on your team or play against you","winrate direct na twee verliespartijen op rij":"win rate right after two losses in a row","winrate in lange games (32+ minuten)":"win rate in long games (32+ minutes)","winrate op {p0}":"win rate on {p0}","winrate vanaf je 4e game op rij":"win rate from your 4th game in a row","winrate {p0}":"win rate {p0}","winrate · het getal eronder is het aantal games":"win rate · the number below is the number of games","wins op rij":"wins in a row","zij eerst":"them first","zo dichtbij een penta…":"so close to a penta…","{p0} keer · normaal {p1}%":"{p0} times · normally {p1}%","{p0} van de {p1}":"{p0} of {p1}","Nog niemand met wie je vaker samen speelde.":"Nobody you've played with more than once yet.","Nog te weinig games (minstens 3 met dezelfde champion).":"Not enough games yet (at least 3 with the same champion).","Meeste kills":"Most kills","Beste KDA":"Best KDA","Meeste schade":"Most damage","Beste CS/min":"Best CS/min","Meeste vision":"Most vision","Langste game":"Longest game","van je lanes gewonnen (goud op 15 min)":"of your lanes won (gold at 15 min)","Zodra Fritz 3 complete games van je heeft kunnen ophalen, zie je hier wat voor speler je bent.":"As soon as Fritz has fetched 3 complete games of yours, you'll see what kind of player you are here.","Banlijst":"Ban list","Persoonlijk":"Personal","Aanvulling als er te weinig persoonlijke bans zijn · sleep om te ordenen":"Backup when there aren't enough personal bans · drag to reorder","Nog geen duidelijke lastige tegenstanders voor deze rol. Fritz heeft minstens 10 geanalyseerde games nodig en 3 games tegen dezelfde champion; tot die tijd gebruikt hij je banlijst hieronder.":"No clear tough opponents for this role yet. Fritz needs at least 10 analysed games and 3 games against the same champion; until then it uses your ban list below.","Fritz bant de eerste die beschikbaar is · uit je eigen games, wordt vanzelf bijgewerkt":"Fritz bans the first one available · from your own games, updated automatically","Suggesties":"Suggestions","Accepteren":"Accept","Bekijk Live":"View Live","Dat kan nu niet ({p0}).":"That's not possible right now ({p0}).","Dat lukte niet ({p0}).":"That didn't work ({p0}).","Dat lukte niet.":"That didn't work.","De client laat je nog niet zoeken (ben jij de leider en heeft iedereen een rol?).":"The client won't let you search yet (are you the leader and does everyone have a role?).","Dit seizoen: {p0}":"This season: {p0}","Eerste rol":"First role","Fritz staat paraat":"Fritz is standing by","Geaccepteerd, wachten op de rest...":"Accepted, waiting for the others...","Geen verbinding met de client.":"No connection to the client.","Inklappen":"Collapse","Je zit in een lobby met anderen: kies de queue zelf in de client.":"You're in a lobby with others: pick the queue yourself in the client.","Jouw rol: {p0}":"Your role: {p0}","Kiest runes per matchup, zodra je tegenstander bekend is.":"Picks runes per matchup as soon as your opponent is known.","Lege banlijst":"Empty ban list","Lege picklijst":"Empty pick list","Leren":"Learn","Lobby maken lukte niet (status {p0}).":"Creating the lobby failed (status {p0}).","Naar Ranked Solo/Duo":"Switch to Ranked Solo/Duo","Niet verbonden met League.":"Not connected to League.","Nog geen games vandaag":"No games today yet","OP.GG-build als item set in de winkel":"OP.GG build as item set in the shop","Queue gestart vanuit Fritz: Ranked Solo/Duo als {p0} / {p1}.":"Queue started from Fritz: Ranked Solo/Duo as {p0} / {p1}.","Ranked Solo/Duo zoeken":"Find Ranked Solo/Duo","Rapportkaart bekijken":"View report card","Reeks":"Streak","Start een game: Fritz houdt hier je W-L, LP, reeks en speeltijd bij.":"Start a game: Fritz tracks your W-L, LP, streak and play time here.","Stop met zoeken":"Stop searching","Tweede rol":"Second role","Uitklappen":"Expand","Weigeren":"Decline","Zoeken starten":"Start searching","Zoeken starten lukte niet (status {p0}).":"Starting the search failed (status {p0}).","hovert na {p0} s · lockt bij < {p1} s":"hovers after {p0} s · locks at < {p1} s","je zit in een lobby met anderen":"you're in a lobby with others","lobby, rollen en zoeken in één klik":"lobby, roles and search in one click","matches geaccepteerd":"matches accepted","seconden":"seconds","verwacht {p0}":"estimated {p0}","wat Fritz doet als {p0}":"what Fritz does as {p0}","winkans":"win chance","zoeken":"searching","Elke playstyle heeft een eigen rune page. Die met het label Standaard gebruikt Fritz als niets anders past.":"Each playstyle has its own rune page. Fritz uses the one labelled Default when nothing else fits.","Runes niet ingesteld: {p0}. Controleer deze rune page in Instellingen > Champions.":"Runes not set: {p0}. Check this rune page under Settings > Champions.","Hieronder zie je je rapportkaart en het goudverloop van de game.":"Below you'll find your report card and the gold difference over the game.","jouw team: {p0:g} AD, {p1:g} AP, {p2} frontline · tegenstanders: {p3} tank, {p4} squishy, {p5} frontline":"your team: {p0:g} AD, {p1:g} AP, {p2} frontline · enemies: {p3} tank, {p4} squishy, {p5} frontline","lane-tegenstander: {p0}":"lane opponent: {p0}","geen duidelijke reden in beide teams, dus je standaard-playstyle":"no clear reason in either team, so your default playstyle","je hebt 'Altijd dezelfde' ingesteld":"you set 'Always the same'","dit is je enige playstyle":"this is your only playstyle","Playstyle {p0} voor {p1}: {p2}.":"Playstyle {p0} for {p1}: {p2}.","Bekeken: {p0}. Keuze uit: {p1}.":"Looked at: {p0}. Chose from: {p1}.","In de jungle staat Smite altijd op D of F.":"In the jungle, Smite is always on D or F.","eigen keuze voor deze champion":"your own choice for this champion","standaard van de rol":"role default","Runes, playstyles, spells en build per champion en rol":"Runes, playstyles, spells and build per champion and role","Alle instellingen voor deze champion verwijderen (alle rollen). Fritz gebruikt dan weer de standaard: OP.GG-runes en de spells van de rol.":"Remove all settings for this champion (all roles). Fritz then goes back to the defaults: OP.GG runes and the role's spells.","Champion verwijderen":"Remove champion","Klik nog eens om te verwijderen":"Click again to remove","Slim · {p0} playstyles":"Smart · {p0} playstyles","Eigen runes":"Own runes","Vaste pagina":"Fixed page","Runes niet aanpassen":"Runes untouched","OP.GG-runes":"OP.GG runes","Eigen instellingen wissen (blijft in je picklijst)":"Clear own settings (stays in your pick list)","Uit je picklijst":"From your pick list","Overige champions":"Other champions","In je picklijst voor deze rol":"In your pick list for this role","Pick #{p0} in je picklijst voor {p1}":"Pick #{p0} in your pick list for {p1}","Fritz gebruikt nu de OP.GG-runes. Maak hieronder een playstyle of kies 'Slim per game' voor je eigen runes.":"Fritz uses the OP.GG runes for now. Create a playstyle below or pick 'Smart per game' for your own runes.","In je picklijst voor {p0}":"In your pick list for {p0}","Runes en playstyles aanpassen (eigen instellingen)":"Edit runes and playstyles (own settings)","Runes en playstyles instellen (nu OP.GG)":"Set up runes and playstyles (OP.GG for now)","De eerste beschikbare wordt gekozen · sleep om te ordenen · ✦ voor runes en playstyles":"The first available one is picked · drag to reorder · ✦ for runes and playstyles","Je instellingen worden niet bewaard.":"Your settings are not being saved.","Fritz draait vanuit een tijdelijke map (waarschijnlijk rechtstreeks uit de zip). Pak de zip eerst helemaal uit (rechtsklik > Alles uitpakken) naar een vaste map, bijvoorbeeld C:\\AutoAccept, en start Fritz daar.":"Fritz is running from a temporary folder (probably straight from the zip). First extract the whole zip (right-click > Extract All) to a regular folder, for example C:\\AutoAccept, and start Fritz from there.","Fritz kan je instellingen niet opslaan.":"Fritz can't save your settings.","Geen schrijfrechten in deze map. Zet de Fritz-map op een plek waar je zelf bestanden mag aanpassen, bijvoorbeeld C:\\AutoAccept, en start Fritz daar.":"No write access in this folder. Move the Fritz folder to a place where you can change files yourself, for example C:\\AutoAccept, and start Fritz from there.","Vanaf level 6 kan {p0} met de ult (R) overal op de map opduiken. Kijk vaak naar de minimap: is {p0} uit beeld, push dan niet te ver door.":"From level 6 {p0} can show up anywhere on the map with the ult (R). Check your minimap often: if {p0} is missing, don't push too far.","Vanaf level 6 raakt de ult (R) van {p0} je overal op de map. Met weinig health ben je nooit helemaal veilig: ga op tijd terug naar de base.":"From level 6 the ult (R) of {p0} hits you anywhere on the map. On low health you're never fully safe: recall in time.","Na gebruik duurt het {p0} seconden voor {p1} de ult weer heeft: dat is jouw moment.":"After it's used, {p1} needs {p0} seconds to get the ult back: that's your window.","Zodra {p0} {p1} heeft, doet {p0} merkbaar meer schade: trade daarna voorzichtiger.":"Once {p0} has {p1}, {p0} deals noticeably more damage: trade more carefully after that.","nog te weinig bekend over beide teams, dus je #1":"too little known about both teams yet, so your #1","geen gegevens":"no data","tegenstander {p0}":"opponent {p0}","{p0} teamgenoten bekend":"{p0} teammates known","niemand anders past duidelijk beter":"nobody else is clearly a better fit","past beter bij deze teams":"fits these teams better","Je koos zelf {p0} als lane-tegenstander -> playstyle en runes opnieuw.":"You picked {p0} as your lane opponent -> choosing playstyle and runes again.","Lane-tegenstander weer automatisch -> playstyle en runes opnieuw.":"Lane opponent back to automatic -> choosing playstyle and runes again.","Vanaf level 6 kan {p0} met de ult (R) op je afspringen en je {p1}. Sta niet alleen te ver naar voren en hou je Flash klaar als die ult er is.":"From level 6 {p0} can jump on you with the ult (R) and {p1} you. Don't stand too far forward alone and keep Flash ready while that ult is up.","{p0} kan wegkomen met de {p1} (een dash): gank als die net gebruikt is.":"{p0} can escape with the {p1} (a dash): gank right after it's been used.","{p0} kan iemand {p1}: gank samen, dan zit je doelwit vast.":"{p0} can {p1} someone: gank together so your target is locked down.","ze hebben al {p0} items met {p1} gekocht":"they already bought {p0} items with {p1}","Slim picken: {p0} in plaats van {p1}: {p2}.":"Smart pick: {p0} instead of {p1}: {p2}.","een andere plek":"another spot","Pick-order: {p0} wil ruilen, dan pick jij als {p1} -> geaccepteerd ✔":"Pick order: {p0} wants to swap, then you pick {p1} -> accepted ✔","Pick-order: {p0} wil ruilen, dan pick jij als {p1} (nu #{p2}). Voor {p3} accepteer je alleen {p4}.":"Pick order: {p0} wants to swap, then you pick {p1} (now #{p2}). For {p3} you only accept {p4}.","Rol-wissel: {p0} wil ruilen, dan ga jij van {p1} naar {p2}. Dat staat niet in je wissel-regels.":"Role swap: {p0} wants to swap, then you go from {p1} to {p2}. That's not in your swap rules.","Vanaf level 6 kan {p0} met de ult (R) meerdere mensen tegelijk {p1}. Ga in teamfights niet dicht bij elkaar staan.":"From level 6 {p0} can {p1} several people at once with the ult (R). Don't stand close together in teamfights.","Jouw eerste sterke moment is {p0}.":"Your first power spike is {p0}.","{p0} en {p1} healen veel":"{p0} and {p1} heal a lot","{p0}% van hun schade is magic damage":"{p0}% of their damage is magic damage","twee assassins die op jou jagen":"two assassins hunting you","veel crowd control bij de tegenstanders":"lots of crowd control on the enemy team","je team heeft vooral AD, {p0} brengt AP":"your team is mostly AD, {p0} brings AP","goede combinatie met {p0} ({p1:.0%})":"good combo with {p0} ({p1:.0%})","Slim picken: {p0} blijft de beste keuze ({p1}).":"Smart pick: {p0} is still the best choice ({p1}).","Wissel accepteren mislukt (status {p0}).":"Accepting the swap failed (status {p0}).","Wisselverzoek afgewezen.":"Swap request declined.","Wissel afwijzen mislukt (status {p0}).":"Declining the swap failed (status {p0}).","Vanaf level 6 kan {p0} met de ult (R) onaantastbaar op je afspringen voor een flinke burst. Sta niet alleen en hou een shield, Zhonya's of Flash klaar.":"From level 6 {p0} can jump on you untargetable with the ult (R) for a big burst. Don't stand alone and keep a shield, Zhonya's or Flash ready.","Vijandelijke jungler {p0}: {p1}":"Enemy jungler {p0}: {p1}","{p0}% van hun schade is AD":"{p0}% of their damage is AD","ze hebben veel frontline ({p0})":"they have a lot of frontline ({p0})","ze hebben veel frontline":"they have a lot of frontline","jij won {p0} van {p1} keer tegen {p2}":"you won {p0} of {p1} games against {p2}","je team heeft vooral AP, {p0} brengt AD":"your team is mostly AP, {p0} brings AD","Slim picken: {p0} ({p1}).":"Smart pick: {p0} ({p1}).","Ik wijs het over {p0:g} s af (klik zelf op accepteren als je toch wilt ruilen).":"I'll decline it in {p0:g} s (click accept yourself if you do want to swap).","Dat laat ik aan jou over.":"I'll leave that up to you.","Vanaf level 6 kan {p0} met de ult (R) een tijd niet doodgaan. Gebruik je zwaarste spells pas als dat voorbij is, of loop even weg.":"From level 6 {p0} can't die for a while with the ult (R). Save your big spells until it's over, or walk away for a moment.","lastig tegen {p0} ({p1:.0%})":"tough against {p0} ({p1:.0%})","geen enkele plek":"no spot at all","Vanaf level 6 doet de ult (R) van {p0} meer schade naarmate je minder health hebt. Met weinig levens: uit de buurt blijven.":"From level 6 the ult (R) of {p0} deals more damage the less health you have. On low health: stay out of range.","Vanaf level 6 kan {p0} met de ult (R) onzichtbaar worden. Een Control Ward of Oracle Lens helpt je om {p0} te zien.":"From level 6 {p0} can turn invisible with the ult (R). A Control Ward or Oracle Lens helps you see {p0}.","Vanaf level 6 is {p0} veel moeilijker te pakken: de ult (R) geeft extra dashes. Ga pas all-in als die ult op cooldown is.":"From level 6 {p0} is much harder to catch: the ult (R) gives extra dashes. Only go all-in when that ult is on cooldown.","Vanaf level 6 kan {p0} je met de ult (R) {p1}. Ga niet alleen vechten als die ult klaar staat.":"From level 6 {p0} can {p1} you with the ult (R). Don't fight alone while that ult is up.","Vanaf level 6 doet {p0} met de ult (R) in één keer veel schade in een gebied. Sta in teamfights niet op een kluitje.":"From level 6 {p0} deals a lot of damage in an area at once with the ult (R). Don't bunch up in teamfights.","Vanaf level 6 healt {p0} veel met de ult (R). Koop op tijd anti-heal en maak het gevecht snel af.":"From level 6 {p0} heals a lot with the ult (R). Buy anti-heal in time and finish fights quickly.","Vanaf level 6 kan {p0} met de ult (R) even niet geraakt worden. Bewaar je belangrijkste spell tot {p0} weer zichtbaar is.":"From level 6 {p0} can't be hit for a moment with the ult (R). Save your key spell until {p0} is targetable again.","Vanaf level 6 wordt {p0} sterker door de ult (R). Speel voorzichtiger zodra {p0} level 6 is.":"From level 6 {p0} gets stronger with the ult (R). Play more carefully once {p0} hits level 6.","Jij hebt deze champion als lane-tegenstander gekozen. Klik om Fritz weer zelf te laten schatten.":"You picked this champion as your lane opponent. Click to let Fritz estimate it again.","Is dit jouw lane-tegenstander? Klik, dan zet Fritz je runes, playstyle en matchup op deze champion.":"Is this your lane opponent? Click and Fritz sets your runes, playstyle and matchup against this champion.","Jouw tegenstander":"Your opponent","Mijn tegenstander":"My opponent","Geen Solo/Duo-rang dit seizoen":"No Solo/Duo rank this season","Nog niet bekend wie jouw lane-tegenstander is. Wijs hem aan met 'Mijn tegenstander' bij de tegenstanders.":"Your lane opponent isn't known yet. Point them out with 'My opponent' on the enemy team.","Naam verborgen (streamer mode): Fritz zoekt niets op.":"Name hidden (streamer mode): Fritz doesn't look anything up.","OP.GG-profiel laden...":"Loading OP.GG profile...","Hij is aan het winnen: meerdere games op rij gewonnen":"On a win streak: several games won in a row","Op {p0}: {p1} games · {p2}% gewonnen · KDA {p3}":"On {p0}: {p1} games · {p2}% won · KDA {p3}","Speelt {p0} zelden.":"Rarely plays {p0}.","Geen OP.GG-profiel gevonden.":"No OP.GG profile found.","Zijn items":"Their items","door jou gekozen":"picked by you","geschat door Fritz":"estimated by Fritz","Aanbevolen build":"Recommended build","Build ophalen bij OP.GG...":"Getting the build from OP.GG...","nog {p0} goud":"{p0} gold to go","nu te koop!":"buy it now!","Daarna, afgestemd op hun team":"Next, tuned to their team","Daarna (situationeel)":"Next (situational)","veel gekozen als 4e-6e item":"often bought as 4th-6th item","Laarzen: {p0}.":"Boots: {p0}.","Klik: alles aan of uit":"Click: all on or off","Van {p0} naar {p1}":"From {p0} to {p1}","Wat Fritz meteen accepteert als een teamgenoot wil ruilen":"What Fritz accepts right away when a teammate wants to swap","Rij: de rol die je hebt · kolom: de pick-plek die je dan krijgt":"Row: the role you have · column: the pick spot you'd get","Andere verzoeken:":"Other requests:","aan mij laten":"leave to me","na 6 s afwijzen":"decline after 6 s","Rij: de rol die je hebt · kolom: de rol die je dan krijgt":"Row: the role you have · column: the role you'd get","Slim":"Smart","Vaste volgorde":"Fixed order","Fritz kiest uit deze lijst wie het best past bij je team en de tegenstanders die al bekend zijn. Weet hij nog te weinig (bijvoorbeeld bij first pick), dan pakt hij je #1.":"Fritz picks whoever from this list fits your team and the known opponents best. If too little is known yet (for example on first pick), he takes your #1.","Fritz pakt altijd de eerste die beschikbaar is, wat de rest ook kiest.":"Fritz always takes the first one available, whatever the others pick.","Sleep om te ordenen · ✦ voor runes en playstyles":"Drag to reorder · ✦ for runes and playstyles","Wissels in champ select":"Swaps in champ select","Pick-order":"Pick order","Rol-wissels":"Role swaps","OP.GG-core, aangevuld op wat het andere team doet":"OP.GG core, adjusted to what the other team does","winreeks":"win streak","penetratie":"penetration","overleven":"survive","tegen CC":"vs CC","optie":"option","in de lucht gooien":"knock up","stunnen":"stun","vastzetten":"root","charmen":"charm","laten vluchten":"fear","tauntten":"taunt","uitschakelen":"suppress","in slaap brengen":"put to sleep","wegduwen":"knock back","naar zich toe trekken":"pull in","veranderen in een beestje":"polymorph","Fritz kiest uit je picklijst wie het best past bij je team en de tegenstanders":"Fritz picks whoever from your pick list fits your team and the opponents best","Altijd de eerste uit je picklijst die beschikbaar is":"Always the first one from your pick list that's available","Verwijderen (ook uit je picklijst)":"Remove (also from your pick list)","Je picklijst":"Your pick list","Nog geen champions. Voeg er hieronder een toe: hij komt dan ook in je picklijst.":"No champions yet. Add one below: it's added to your pick list too.","+ ook in je picklijst voor {p0}":"+ also add to your pick list for {p0}","Deze champion uit je picklijst (alle rollen) en al zijn instellingen verwijderen.":"Remove this champion from your pick list (all roles) along with all its settings.","Vanaf level 6 kan {p0} met de ult (R) van ver een gevecht in komen om een teamgenoot te helpen. Is {p0} uit beeld, reken dan op een extra tegenstander bij een gank of dive.":"From level 6 {p0} can join a fight from far away with the ult (R) to help a teammate. If {p0} is missing, expect an extra opponent in a gank or dive.","Zodra {p0} {p1} heeft, is {p0} een stuk lastiger neer te krijgen: trade liever daarvoor.":"Once {p0} has {p1}, {p0} is a lot harder to take down: trade before that.","{p0} kan via de passive wegspringen: zorg dat je CC klaar hebt voor je instapt.":"{p0} can hop away with the passive: have your CC ready before you go in.","{p0} kan wegkomen met de {p1} (dash): gank vlak nadat die gebruikt is.":"{p0} can escape with the {p1} (dash): gank right after it's been used.","{p0} heeft buiten de ult (R) geen dash: gank voor level 6, of als Flash weg is.":"{p0} has no dash apart from the ult (R): gank before level 6, or when Flash is down.","{p0} heeft geen dash, alleen Flash: gank als Flash op cooldown is, dan komt {p0} niet meer weg.":"{p0} has no dash, only Flash: gank when Flash is on cooldown and {p0} can't get away.","Vanaf level 6 kan {p0} met de ult (R) onaantastbaar verspringen: wat je op dat moment gooit, mist. Bewaar je belangrijkste spell tot de ult voorbij is.":"From level 6 {p0} can blink while untargetable with the ult (R): whatever you throw at that moment misses. Save your key spell until the ult is over.","Vanaf level 6 kan {p0} met de ult (R) snel een gevecht in of uit springen. Ga pas all-in als die ult op cooldown is.":"From level 6 {p0} can quickly jump in or out of a fight with the ult (R). Only go all-in when that ult is on cooldown.","Jullie schalen beter. Zij moeten het vroeg winnen: geef geen vroege drakes of plates weg in 50/50-gevechten, trade liever cross-map. Met twee items per persoon draait het in jullie voordeel.":"Your team scales better. They have to win early: don't give away early drakes or plates in 50/50 fights, trade cross-map instead. Once everyone has two items it swings your way.","Jullie hebben de betere engage ({p0} tegen {p1} hard CC, frontline {p2} tegen {p3}): gevechten rond objectives liggen jullie beter dan losse skirmishes.":"You have the better engage ({p0} vs {p1} hard CC, frontline {p2} vs {p3}): fights around objectives suit you better than loose skirmishes.","{p0} zoeken jullie carries ({p1}): houd die dicht bij {p2} en plan Zhonya's of Guardian Angel in als het moet.":"{p0} will hunt your carries ({p1}): keep them close to {p2} and plan Zhonya's or Guardian Angel if needed.","Jullie schade is voor {p0}% AD{p1}. Zij kunnen met armor veel tegenhouden: Black Cleaver of Lord Dominik's worden voor jullie AD-spelers belangrijker.":"Your damage is {p0}% AD{p1}. They can stop a lot with armor: Black Cleaver or Lord Dominik's become more important for your AD players.","{p0} healen veel: zorg dat jullie team minstens twee anti-heal items heeft.":"{p0} heal a lot: make sure your team has at least two anti-heal items.","Winconditie":"Win condition","{p0} is vroeg sterker dan {p1}: neem de eerste levels geen lange trades en speel voor je eerste item.":"{p0} is stronger early than {p1}: avoid long trades in the first levels and play for your first item.","Later in de game ben jij sterker dan {p0}: een gelijke lane is voor jou al winst.":"Later in the game you're stronger than {p0}: an even lane is already a win for you.","{p0} heeft {p1}: houd daar rekening mee voor je instapt.":"{p0} has {p1}: keep that in mind before you commit.","De eerste grote spike van {p0} is {p1}.":"The first big spike of {p0} is {p1}.","Jouw lane: {p0} tegen {p1}":"Your lane: {p0} vs {p1}","Jullie botlane staat sterker: de eerste drake is goed te spelen.":"Your bot lane is stronger: the first drake is very playable.","Jullie toplane staat sterker: voidgrubs zijn goed te spelen.":"Your top lane is stronger: voidgrubs are very playable.","Jullie zijn sterker in de eerste 20 minuten. Zet dat om in torens, drakes en grubs; laat de game niet slepen, want later zijn zij sterker.":"You're stronger in the first 20 minutes. Turn that into towers, drakes and grubs; don't let the game drag on, they're stronger later.","Zij hebben de engage ({p0} tegen {p1} hard CC): bepaal je positie vóór een objective, vecht niet in smalle jungle-gangen en speel breed.":"They have the engage ({p0} vs {p1} hard CC): set up before an objective, don't fight in narrow jungle paths and play wide.","Jullie schade is voor {p0}% magic damage: magic resist is voor hen de logische koop. Void Staff en magic penetration worden voor jullie belangrijk.":"Your damage is {p0}% magic damage: magic resist is the obvious buy for them. Void Staff and magic penetration become important for you.","{p0} wint {p1} tegen {p2}{p3}: jij hebt het voordeel. Speel op trades rond je cooldowns en pak plates.":"{p0} wins {p1} against {p2}{p3}: you have the edge. Trade around your cooldowns and take plates.","Jij bent vroeg sterker dan {p0}: de eerste levels zijn jouw kans om druk te zetten.":"You're stronger early than {p0}: the first levels are your chance to apply pressure.","dash op {p0}":"a dash on {p0}","{p0} op {p1}":"{p0} on {p1}","{p0} staat {p1} tegen {p2}":"{p0} is at {p1} against {p2}","geen dash bij {p0}, alleen Flash":"no dash on {p0}, only Flash","{p0} heeft {p1} om je gank af te maken":"{p0} has {p1} to finish your gank","Jullie botlane heeft het lastig: speel de eerste drake alleen met prio, anders grubs of de topkant.":"Your bot lane has it tough: only play the first drake with prio, otherwise grubs or top side.","{p0} is vroeg sterker dan {p1}: ward je buffs en ga geen vroege 1-tegen-1 aan.":"{p0} is stronger early than {p1}: ward your buffs and avoid early 1v1s.","Op papier zijn zij in elke fase iets sterker. Jullie winnen deze via vision, picks en betere objective-trades, niet via eerlijke 5v5's.":"On paper they're slightly stronger in every phase. You win this through vision, picks and better objective trades, not even 5v5s.","{p0} wint maar {p1} tegen {p2}{p3}: een lastige lane. Speel op farm en waves, en speel je jungler pas in als hij in de buurt is.":"{p0} only wins {p1} against {p2}{p3}: a tough lane. Play for farm and waves, and only play for your jungler when he's nearby.","Gelijke matchup ({p0}{p1}): wave-management en jungle-hulp maken het verschil.":"Even matchup ({p0}{p1}): wave management and jungle help make the difference.","Jij bent vroeg sterker dan {p0}: invaden en counterjungle kunnen lonen, zeker met prio in je lanes.":"You're stronger early than {p0}: invading and counter-jungling can pay off, especially with lane prio.","Hun jungler {p0} is vroeg sterk: het eerste gank-moment ligt meestal rond 3:00 (na een full clear). Zorg dan voor een ward en een wave die niet naar hun toren duwt.":"Their jungler {p0} is strong early: the first gank window is usually around 3:00 (after a full clear). Have a ward up and a wave that isn't pushing into their tower.","Hun jungler {p0} is pas later op zijn sterkst en farmt liever: in het begin kun je meer risico nemen, maar houd de river in de gaten.":"Their jungler {p0} peaks later and prefers to farm: you can take more risks early, but keep an eye on the river.","Op papier zijn jullie in elke fase iets sterker: speel je eigen spel en vermijd onnodige risico's.":"On paper you're slightly stronger in every phase: play your own game and avoid unnecessary risks.","Beide teams pieken rond het midden van de game: de tweede en derde item-spikes en het eerste gevecht om soul of Baron beslissen.":"Both teams peak around mid game: the second and third item spikes and the first fight for soul or Baron decide it.","de frontline":"the frontline"," en alleen {p0} brengt magic damage":" and only {p0} brings magic damage","Objectives zoals op het scorebord: jullie – zij":"Objectives as on the scoreboard: you – them","Gameplan maken uit de draft...":"Building the game plan from the draft...","gem. {p0}":"avg. {p0}","Gameplan":"Game plan","Tegenstander":"Opponent","CS-verschil per lane, zoals op het scorebord":"CS difference per lane, as on the scoreboard","voor":"ahead","achter":"behind","{p0} tegen {p1}: {p2} winrate (OP.GG)":"{p0} vs {p1}: {p2} win rate (OP.GG)","Nog geen gameplan: Fritz weet nog niet welke rol jij speelt of welke champions er meedoen.":"No game plan yet: Fritz doesn't know your role or the champions in this game yet.","Dit is een bot: geen profiel om op te zoeken.":"This is a bot: no profile to look up.","al in je inventory: {p0}":"already in your inventory: {p0}","Op {p0}: {p1} van zijn laatste {p2} games, {p3} gewonnen":"On {p0}: {p1} of their last {p2} games, {p3} won","Speelde {p0} niet in zijn laatste {p1} games.":"Didn't play {p0} in their last {p1} games.","Laatste {p0} games: {p1} gewonnen":"Last {p0} games: {p1} won","Rechtstreeks uit je League-client":"Straight from your League client","zie je in het laadscherm":"shown on the loading screen","De game laadt":"The game is loading","het volledige Live-scherm verschijnt zodra de game begint":"the full Live screen appears as soon as the game starts","{p0} CS tegen {p1} CS":"{p0} CS vs {p1} CS","Itemwaarde {p0} tegen {p1} goud":"Item value {p0} vs {p1} gold","Verschil in itemwaarde tussen beide teams":"Difference in item value between both teams","goudverschil per lane (waarde van de items)":"gold difference per lane (item value)","Verschil in itemwaarde en level met jou":"Difference in item value and level with you","Beste prestatie van de game":"Best performance of the game","Plek {p0} van 10 · prestatiescore {p1}":"Place {p0} of 10 · performance score {p1}","Schade aan champions":"Damage to champions","Goud verdiend":"Gold earned","Schade aan torens":"Damage to turrets","Schade aan objectives":"Damage to objectives","Schade opgevangen":"Damage taken","Monsters gedood":"Monsters killed","Wards geplaatst":"Wards placed","Wards opgeruimd":"Wards cleared","CC op tegenstanders (s)":"CC on enemies (s)","Schade tegengehouden":"Damage mitigated","Prestatiescore: schade, KDA, kill participation, goud, vision en objectives tegenover de rest van de game":"Performance score: damage, KDA, kill participation, gold, vision and objectives compared to the rest of the game","van de game":"of the game","van 10":"of 10","Beste speler van de game":"Best player of the game","Beste speler van je team":"Best player on your team","Prestatiescore {p0} van 10":"Performance score {p0} of 10","Hoogtepunten":"Highlights","Goudverloop":"Gold graph","onderdelen gewonnen":"categories won","de beste van de game":"best in the game","de beste van je team":"best on your team","van de schade van je team":"of your team's damage","van het goud van je team":"of your team's gold","Deze keer geen uitschieters: niemand van je team zat in de top op een onderdeel waar jij de beste was.":"No standouts this time: you weren't the best on your team in any category.","Tijdens de game geeft League de CS alleen in stappen van 10 door. De exacte CS zie je na de game.":"During the game League only reports CS in steps of 10. You'll see the exact CS after the game.","Deze keer was je op geen enkel onderdeel de beste van je team.":"This time you weren't the best on your team in any category.","League gaf geen eindscherm-gegevens voor deze game.":"League didn't provide end-of-game data for this game.","League heeft (nog) geen eindscherm-gegevens voor deze game. Komen ze alsnog, dan verschijnt je rapportkaart vanzelf.":"League has no end-of-game data for this game (yet). If it arrives, your report card appears automatically.","Remake: voor deze game maakt Fritz geen rapportkaart.":"Remake: Fritz doesn't make a report card for this game.","Voor deze game heeft League geen goudverloop gegeven, en Fritz kon het tijdens de game niet bijhouden.":"League didn't provide a gold timeline for this game, and Fritz couldn't track it during the game.","boven = jouw team voor · bijgehouden tijdens de game (waarde van de items)":"above = your team ahead · tracked during the game (item value)","Summoners als {p0}: {p1} (D) + {p2} (F)":"Summoners as {p0}: {p1} (D) + {p2} (F)","Klik om een andere spell te kiezen":"Click to choose a different spell","Deze champions hebben eigen spells (Instellingen > Champions). Daar verandert dit niets aan.":"These champions have their own spells (Settings > Champions). This doesn't change them.","eigen: {p0}":"own: {p0}","{p0}-toets als {p1}":"{p0} key as {p1}","Staat nu op de andere toets: Fritz wisselt ze om":"Currently on the other key: Fritz swaps them","Geldt voor alle champions in deze rol, behalve die met eigen spells.":"Applies to all champions in this role, except those with their own spells."}
}'''))


if __name__ == "__main__":
    try:
        main()
    except SystemExit:
        raise
    except Exception:
        err = traceback.format_exc()
        try:
            DIAG_DIR.mkdir(parents=True, exist_ok=True)
            (DIAG_DIR / "autopilot_fout.txt").write_text(err, encoding="utf-8")
        except OSError:
            pass
        if sys.stdout is None or "pythonw" in sys.executable.lower():
            message_box("Fritz Autopilot is gestopt door een fout.\n\n" + err[-900:] +
                        "\n\nDe volledige foutmelding staat in autopilot_fout.txt.")
        else:
            print(err)
            try:
                input("\nEr ging iets mis. Druk op Enter om dit venster te sluiten...")
            except Exception:
                pass
