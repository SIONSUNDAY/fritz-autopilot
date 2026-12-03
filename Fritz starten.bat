@echo off
rem Start Fritz Autopilot zonder zwart venster. Sluit je het dashboard, dan stopt de app vanzelf.
where pyw >nul 2>nul
if %errorlevel%==0 (
    start "" pyw "%~dp0lol_autoaccept.py" %*
    exit /b
)
where pythonw >nul 2>nul
if %errorlevel%==0 (
    start "" pythonw "%~dp0lol_autoaccept.py" %*
    exit /b
)
rem Geen pyw/pythonw gevonden: dan met gewone Python (met venster)
start "Fritz Autopilot" /min python "%~dp0lol_autoaccept.py" %*
