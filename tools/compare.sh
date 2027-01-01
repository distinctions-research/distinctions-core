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
if [[ "$project" == "BaranyKalai" ]]; then
    # Standalone Comparator mounts only the selected project, with writes
    # confined to .lake. Palomar itself mounts the entire checkout.
    stage=$(mktemp -d "$root/.compare-XXXXXXXX")
    trap 'rm -rf -- "$stage"' EXIT
    dep=../distinctions-research/distinctions-lean
    cp ./*.lean comparator.json lakefile.toml lake-manifest.json lean-toolchain "$stage/"
    mkdir -p "$stage/.lake/core"
    cp -R "$dep"/{Distinctions,Distinctions.lean,lakefile.toml,lake-manifest.json,lean-toolchain} "$stage/.lake/core/"
    cd "$stage"
    for file in lakefile.toml lake-manifest.json; do
        grep -Fq "\"$dep\"" "$file"
        sed -i 's|"\.\./distinctions-research/distinctions-lean"|".lake/core"|' "$file"
    done
fi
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
