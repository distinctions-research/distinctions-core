#!/usr/bin/env bash
# Usage from the repository root: bash tools/compare.sh QuantumWalk
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
case "${1:-}" in
    BaranyKalai|Renewal|Literature|QuantumWalk|distinctions-research/Planar/Lean) project=$1 ;;
    *) echo "Select a project listed in README.md" >&2; exit 2 ;;
esac
cd "$root/$project"
command -v bwrap >/dev/null || { echo "Install bubblewrap for the Comparator sandbox." >&2; exit 1; }
lean --version
# Request only the Mathlib modules this project imports and their dependencies.
mapfile -t modules < <(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib[.]/ {print $3}' ./*.lean | sort -u)
if [[ "$project" == "BaranyKalai" ]]; then
    # TuzaSetPair imports all of Mathlib.
    lake exe cache get Mathlib
elif (( ${#modules[@]} )); then
    lake exe cache get "${modules[@]}"
fi
lake build
lake comparator --config comparator.json --paranoid
