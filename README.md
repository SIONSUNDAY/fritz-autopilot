<div align="center">

<img src="assets/fritz.png" alt="Fritz Autopilot" width="160">

# Fritz Autopilot

**Je hulpje naast de League-client: accepteren, bannen, picken en alles klaarzetten — terwijl jij je drinken pakt.**

<br>

<img src="https://ddragon.leagueoflegends.com/cdn/img/champion/loading/Sion_0.jpg" alt="Sion" width="150">
<img src="https://ddragon.leagueoflegends.com/cdn/img/champion/loading/Udyr_0.jpg" alt="Udyr" width="150">
<img src="https://ddragon.leagueoflegends.com/cdn/img/champion/loading/Volibear_0.jpg" alt="Volibear" width="150">
<img src="https://ddragon.leagueoflegends.com/cdn/img/champion/loading/Rammus_0.jpg" alt="Rammus" width="150">

</div>

---

## ⚡ Wat doet Fritz?

| | |
|---|---|
| ✅ **Match accepteren** | Fritz klikt op *Accept* zodra je game gevonden is. |
| 🚫 **Bannen en picken** | Volgens jouw eigen lijsten per rol, op het juiste moment in champ select. |
| 📜 **Runes, spells en items** | Rune page, summoner spells en een item set staan klaar voor je champion. |
| 📊 **Live dashboard** | Zie tijdens je game hoe het ervoor staat, plus je statistieken en LP-verloop. |
| 🔔 **Discord-meldingen** | Optioneel een bericht in je eigen Discord-kanaal. |

Fritz leest alleen wat de League-client zelf aanbiedt: niets in het geheugen, niets in de game zelf.

## 🚀 Installeren

1. Installeer [Python](https://www.python.org/downloads/) (3.10 of nieuwer) en vink **Add python.exe to PATH** aan.
2. Haal deze repository binnen, bijvoorbeeld met [GitHub Desktop](https://desktop.github.com/).
3. Dubbelklik op **`Fritz starten.bat`**. Het dashboard opent vanzelf (of ga naar http://127.0.0.1:8765).

Meer uitleg staat in [`LEESMIJ - Fritz installeren en overzetten.txt`](LEESMIJ%20-%20Fritz%20installeren%20en%20overzetten.txt).

> Je eigen instellingen, games en LP staan in de map `gegevens` op je eigen pc. Die gaat **niet** mee naar GitHub.

## 🧪 Live en test

| Branch | Map op je pc | Dashboard |
|---|---|---|
| `main` — **live** | `C:\AutoAccept\AutoAccept-live` | http://127.0.0.1:8765 |
| `test-...` — **test** (één per persoon) | `C:\AutoAccept\AutoAccept-test` | http://127.0.0.1:8766 · met **TEST** in beeld |

Een kopie in een map met *test* in de naam draait vanzelf als testversie, zodat hij de live-versie niet in de weg zit.

**Zo gaat een wijziging live**

1. Wijzigen en testen op je eigen testbranch.
2. Tevreden? Open een **pull request** van je testbranch naar `main` en merge hem.
3. Iedereen klikt in GitHub Desktop bij zijn live-map op **Pull origin** en start Fritz opnieuw.

---

<sub>Fritz Autopilot was created under Riot Games' "Legal Jibber Jabber" policy using assets owned by Riot Games. Riot Games does not endorse or sponsor this project.</sub>
