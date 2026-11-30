#!/usr/bin/env bash
# Regenerates the Hydra parity baselines (README.md).
#
#   crates/openusd-imaging/fixtures/hydra/generate.sh BIN_DIR WORK_DIR
#
# BIN_DIR is build.sh's output. For each scene of corpus.txt, writes its
# edit script (edits/), the C++ dumps in both modes (WORK_DIR/<scene>/),
# then the baselines from them (baselines/), through the test's own
# normalization. Scenes run in parallel (JOBS, default 8).
set -euo pipefail

bin="$(cd "${1:?usage: generate.sh BIN_DIR WORK_DIR}" && pwd)"
work="${2:?usage: generate.sh BIN_DIR WORK_DIR}"
here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$here/../../../.." && pwd)"
mkdir -p "$work" "$here/edits"
work="$(cd "$work" && pwd)"
export BIN="$bin" WORK="$work" HERE="$here" REPO="$repo" PREFIX="$(cat "$bin/env")"

one() {
    local name="$1" file="$2" scene
    case "$file" in
        scenes/*) scene="$HERE/$file" ;;
        *) scene="$REPO/vendor/$file" ;;
    esac
    "$PREFIX/bin/python" "$HERE/edits.py" "$scene" > "$HERE/edits/$name.txt"
    mkdir -p "$WORK/$name"
    for mode in none read; do
        "$BIN/hydradump" "$mode" "$scene" "$HERE/edits/$name.txt" > "$WORK/$name/cpp.$mode.txt" 2> /dev/null
    done
}
export -f one

grep -v '^\s*\(#\|$\)' "$here/corpus.txt" | tr ' ' '\n' | xargs -d '\n' -n 2 -P "${JOBS:-8}" bash -c 'one "$0" "$1"'

# From the workspace, whose `.cargo/config.toml` the test reads.
cd "$repo"
HYDRA_PARITY_BLESS="$work" cargo test --release -p openusd-imaging --test hydra_parity
