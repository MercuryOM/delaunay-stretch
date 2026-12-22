@echo off
setlocal
cd /d "%~dp0" || exit /b 1
where py >nul 2>nul
if errorlevel 1 (
  python -I -B replay.py
) else (
  py -3 -I -B replay.py
)
set "checkresult=%errorlevel%"
if not "%checkresult%"=="0" echo No successful verification. Check the messages above and the included README.
pause
exit /b %checkresult%
