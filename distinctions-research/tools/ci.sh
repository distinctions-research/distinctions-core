#!/usr/bin/env bash
# Run one verification job from the repository root.
set -euo pipefail
project=${1:?Supply a project directory}
case "$project" in
  Lean) roots=(Distinctions) ;;
  distinctions-lean) roots=(Distinctions) ;;
  Certified) roots=(Extensions) ;;
  Planar/Lean)
    roots=()
    for f in Planar/Lean/*.lean; do
      if [[ $f != Planar/Lean/Checks.lean ]]; then roots+=("$(basename "$f" .lean)"); fi
    done ;;
  *) echo "Unknown project $project" >&2; exit 1 ;;
esac
root=$PWD
cd "$project"
lean --version | grep -F "version $(sed 's/.*:v//' lean-toolchain),"
if [[ $project != Lean ]]; then
  # Retrieve only the transitive closure of the Mathlib modules in use.
  mapfile -t deps < <(grep -rh '^import Mathlib\.' --include='*.lean' --exclude-dir=.lake . |
                      awk '{print $2}' | sort -u)
  (( ${#deps[@]} > 0 ))
  lake exe cache get "${deps[@]}"
fi
if [[ $project == distinctions-lean ]]; then
  python3 -B -m unittest test_check
  python3 -B check.py
  lake env lean --run "$root/tools/LeanProofs.lean" |
    python3 -B "$root/tools/index_lean.py" --kernel --check
else
  lake --wfail build
  if [[ $project == Planar/Lean ]]; then lake env lean Checks.lean; fi
fi
lake env lean --run "$root/tools/Footprint.lean" "${roots[@]}" |
  python3 -B "$root/tools/theorems.py" --compare "$project"
