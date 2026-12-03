<p align="center">
  <img src=".github/assets/banner.jpg" alt="Fritz Autopilot" width="100%">
</p>

<p align="center">
  <b>Automatische champ select voor de League-client.</b><br>
  Match accepteren, bannen, picken, runes en een live dashboard: geregeld voordat jij erbij bent.
</p>

---

## Functies

| Functie | Wat Fritz doet |
|---|---|
| **Auto-accept** | Accepteert je match zodra die gevonden is. |
| **Bans en picks** | Bant en pickt per rol volgens je eigen lijsten, op het juiste moment. |
| **Runes, spells, items** | Zet rune page, summoner spells en item set klaar voor je champion. |
| **Live dashboard** | Toont je game, statistieken en LP-verloop. |
| **Discord** | Optionele meldingen in je eigen kanaal. |

Fritz gebruikt alleen wat de League-client zelf aanbiedt. Geen geheugen, niets in de game.

<p align="center">
  <img src=".github/assets/champions.jpg" alt="Akali, Xayah, Miss Fortune en Ahri" width="100%">
</p>

## Installatie

1. Installeer [Python 3.10+](https://www.python.org/downloads/) met **Add python.exe to PATH** aangevinkt.
2. Clone deze repository, bijvoorbeeld met [GitHub Desktop](https://desktop.github.com/).
3. Start **`Fritz starten.bat`**. Het dashboard opent op `http://127.0.0.1:8765`.

Instellingen, games en LP staan lokaal in `gegevens/` en worden niet gedeeld. Na de eerste start staat er een uitgebreide LEESMIJ in de map, met uitleg over instellen, updaten en overzetten naar een andere pc.

## Ontwikkeling

| Omgeving | Branch | Map | Dashboard |
|---|---|---|---|
| **Live** | `main` | `C:\AutoAccept\AutoAccept-live` | poort 8765 |
| **Test** | `test-<naam>` | `C:\AutoAccept\AutoAccept-test` | poort 8766, label **TEST** |

Een map met *test* in de naam draait automatisch als testversie, naast live.

**Release:** wijzigen en testen op je testbranch → pull request naar `main` → merge → **Pull origin** in je live-map en Fritz herstarten.

---

<sub>Fritz Autopilot was created under Riot Games' "Legal Jibber Jabber" policy using assets owned by Riot Games. Riot Games does not endorse or sponsor this project.</sub>
