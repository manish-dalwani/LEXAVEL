#!/usr/bin/env bash
set -Eeuo pipefail

ROOT=$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
VENV="$ROOT/.lexavel-venv"
VENV_MARKER="$VENV/.created-by-lexavel-installer"
BIN_DIR="$HOME/.local/bin"
STATE_DIR="$HOME/.local/share/lexavel"
STATE_FILE="$STATE_DIR/install-path"
REQUIREMENTS="$ROOT/requirements.txt"

fail() {
    printf 'LEXAVEL installer: %s\n' "$*" >&2
    exit 1
}

usage() {
    cat <<'EOF'
Usage: bash install.sh [--status]

Install or repair LEXAVEL in a project checkout. The application uses a local
virtual environment and user-level launchers; system Python packages are not
modified.
EOF
}

show_status() {
    if [[ ! -x "$VENV/bin/python" ]]; then
        printf 'LEXAVEL is not installed in this checkout. Run: bash "%s/install.sh"\n' "$ROOT"
        return 1
    fi
    printf 'LEXAVEL source: '
    if command -v git >/dev/null 2>&1 && git -C "$ROOT" rev-parse --short HEAD >/dev/null 2>&1; then
        git -C "$ROOT" rev-parse --short HEAD
    else
        printf '%s\n' 'local checkout (no Git version metadata)'
    fi
    "$VENV/bin/python" --version
    printf '\nDependency status:\n'
    "$VENV/bin/python" -m pip check || return 1
    "$VENV/bin/python" - <<'PY'
from importlib.metadata import PackageNotFoundError, version
try:
    print(f"openpyxl {version('openpyxl')}")
except PackageNotFoundError:
    print("openpyxl is missing (Excel export will not work)")
    raise SystemExit(1)
PY
    printf '\nLauncher status:\n'
    for command_name in LEXAVEL lexavel; do
        if [[ -L "$BIN_DIR/$command_name" ]]; then
            printf '  %s -> %s\n' "$command_name" "$(readlink "$BIN_DIR/$command_name")"
        else
            printf '  %s: missing\n' "$command_name"
        fi
    done
}

if [[ ${1-} == "--status" || ${1-} == "--check" ]]; then
    [[ $# == 1 ]] || { usage >&2; exit 2; }
    show_status
    exit $?
elif [[ $# -gt 0 ]]; then
    usage >&2
    exit 2
fi

if [[ ! -f "$ROOT/main.py" || ! -f "$ROOT/lexavel_branding.py" ||
      ! -f "$ROOT/lexavel_logo1.png" || ! -f "$ROOT/lexavel_small.ico" ]]; then
    fail "Run this script from a complete LEXAVEL source checkout; required application files are missing."
fi
[[ -f "$REQUIREMENTS" ]] || fail "Dependency manifest is missing: $REQUIREMENTS"

python_candidates=()
if [[ -n ${PYTHON-} ]]; then
    python_candidates+=("$PYTHON")
else
    python_candidates+=(python3 python3.13 python3.12 python3.11 python3.10)
fi
PYTHON_BIN=""
for candidate in "${python_candidates[@]}"; do
    if ! command -v "$candidate" >/dev/null 2>&1; then
        continue
    fi
    if "$candidate" -c 'import sys; raise SystemExit(0 if sys.version_info >= (3, 10) else 1)' \
            >/dev/null 2>&1; then
        PYTHON_BIN=$(command -v "$candidate")
        break
    fi
done
if [[ -z "$PYTHON_BIN" ]]; then
    cat >&2 <<'EOF'
LEXAVEL needs Python 3.10 or newer, but no compatible interpreter was found.
On Kali, Ubuntu, or Parrot, install Python and the Tk/venv system components,
then rerun this script:
  sudo apt update
  sudo apt install python3 python3-venv python3-tk
This installer does not use sudo pip or modify system Python packages.
EOF
    exit 1
fi

printf 'Using Python: '
"$PYTHON_BIN" --version
if ! "$PYTHON_BIN" -c 'import tkinter' >/dev/null 2>&1; then
    cat >&2 <<'EOF'
Python was found, but its Tkinter GUI module is unavailable.
Install the matching operating-system package, then rerun this script:
  sudo apt install python3-tk
EOF
    exit 1
fi

if [[ -e "$VENV" && ! -f "$VENV_MARKER" ]]; then
    fail "Refusing to modify the existing $VENV because it was not created by this installer. Rename it or remove it yourself, then retry."
fi
if [[ ! -e "$VENV" ]]; then
    printf 'Creating isolated environment: %s\n' "$VENV"
    if ! "$PYTHON_BIN" -m venv "$VENV"; then
        cat >&2 <<'EOF'
Could not create the virtual environment. On Debian-based systems, the venv
module is provided by python3-venv. Install that OS package and retry.
EOF
        exit 1
    fi
    : > "$VENV_MARKER"
fi
[[ -x "$VENV/bin/python" ]] || fail "The virtual environment is incomplete: $VENV"

printf 'Checking and installing only missing or incompatible Python packages...\n'
if ! "$VENV/bin/python" -m pip install --disable-pip-version-check -r "$REQUIREMENTS"; then
    cat >&2 <<'EOF'
Dependency installation failed. Check your network connection and that your
user can write to the project directory. The system Python was not modified.
EOF
    exit 1
fi
if ! "$VENV/bin/python" -m pip check; then
    fail "Dependency verification failed. Review the package error above and rerun the installer after resolving it."
fi
if ! "$VENV/bin/python" -c 'import openpyxl; print("Verified openpyxl", openpyxl.__version__)'; then
    fail "The installed dependencies could not be imported successfully."
fi

chmod +x "$ROOT/lexavel-launcher"
mkdir -p "$BIN_DIR" "$STATE_DIR"
for command_name in LEXAVEL lexavel; do
    target="$BIN_DIR/$command_name"
    if [[ -e "$target" || -L "$target" ]]; then
        existing_target=$(readlink -f -- "$target" 2>/dev/null || true)
        if [[ "$existing_target" != "$ROOT/lexavel-launcher" &&
              "$(readlink -- "$target" 2>/dev/null || true)" != "$ROOT/lexavel-launcher" ]]; then
            fail "Refusing to replace an unrelated existing command: $target"
        fi
    fi
    ln -sfn "$ROOT/lexavel-launcher" "$target"
done
printf '%s\n' "$ROOT" > "$STATE_FILE"

add_path_block() {
    local file="$1"
    local begin='# >>> LEXAVEL user command path >>>'
    if [[ ! -f "$file" ]] || ! grep -Fq "$begin" "$file"; then
        cat >> "$file" <<'EOF'

# >>> LEXAVEL user command path >>>
case ":$PATH:" in
  *":$HOME/.local/bin:"*) ;;
  *) export PATH="$HOME/.local/bin:$PATH" ;;
esac
# <<< LEXAVEL user command path <<<
EOF
    fi
}

add_path_block "$HOME/.profile"
if [[ -f "$HOME/.bashrc" ]]; then add_path_block "$HOME/.bashrc"; fi
if [[ -f "$HOME/.zshrc" ]]; then add_path_block "$HOME/.zshrc"; fi

printf '\nLEXAVEL installation and dependency verification completed.\n'
if [[ ":$PATH:" != *":$BIN_DIR:"* ]]; then
    printf 'Open a new terminal to load PATH, or run now: export PATH="$BIN_DIR:$PATH"\n'
fi
printf 'Launch from any directory with either command: LEXAVEL or lexavel\n'
printf 'Check installation later with: bash "%s/install.sh" --status\n' "$ROOT"
