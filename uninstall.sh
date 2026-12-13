#!/usr/bin/env bash
set -Eeuo pipefail

ROOT=$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
VENV="$ROOT/.lexavel-venv"
VENV_MARKER="$VENV/.created-by-lexavel-installer"
BIN_DIR="$HOME/.local/bin"
STATE_FILE="$HOME/.local/share/lexavel/install-path"

remove_path_block() {
    local file="$1"
    local temp_file
    [[ -f "$file" ]] || return 0
    grep -Fq '# >>> LEXAVEL user command path >>>' "$file" || return 0
    temp_file=$(mktemp "${file}.lexavel.XXXXXX")
    awk '
      /# >>> LEXAVEL user command path >>>/ { skip = 1; next }
      /# <<< LEXAVEL user command path <<</ { skip = 0; next }
      !skip { print }
    ' "$file" > "$temp_file"
    cat "$temp_file" > "$file"
    rm -f -- "$temp_file"
}

for command_name in LEXAVEL lexavel; do
    target="$BIN_DIR/$command_name"
    if [[ -L "$target" ]]; then
        link_value=$(readlink -- "$target" || true)
        resolved=$(readlink -f -- "$target" 2>/dev/null || true)
        if [[ "$link_value" == "$ROOT/lexavel-launcher" ||
              "$resolved" == "$ROOT/lexavel-launcher" ]]; then
            rm -f -- "$target"
            printf 'Removed launcher: %s\n' "$target"
        fi
    fi
done

if [[ -f "$VENV_MARKER" ]]; then
    case "$VENV" in
        "$ROOT"/.lexavel-venv) rm -rf -- "$VENV" ;;
        *) printf 'Refusing unexpected virtual environment path: %s\n' "$VENV" >&2; exit 1 ;;
    esac
    printf 'Removed LEXAVEL virtual environment.\n'
else
    printf 'No installer-owned LEXAVEL virtual environment found; left it untouched.\n'
fi

if [[ -f "$STATE_FILE" && "$(cat "$STATE_FILE")" == "$ROOT" ]]; then
    rm -f -- "$STATE_FILE"
    rmdir "$HOME/.local/share/lexavel" 2>/dev/null || true
fi

remove_path_block "$HOME/.profile"
[[ ! -f "$HOME/.bashrc" ]] || remove_path_block "$HOME/.bashrc"
[[ ! -f "$HOME/.zshrc" ]] || remove_path_block "$HOME/.zshrc"
printf '%s\n' 'LEXAVEL launchers and installer-owned environment removed.'
printf '%s\n' 'Project source, settings, wordlists, and exported files were left untouched.'
