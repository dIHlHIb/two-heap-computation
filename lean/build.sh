#!/bin/sh
# Checks the whole development with Lean 4.19.0 (no other library). Takes two to three minutes.
# Usage: sh build.sh        (LEAN=/path/to/lean sh build.sh to choose the program)
set -e
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
mkdir -p build/TwoHeap
LEAN_PATH="$PWD/build"
export LEAN_PATH
if grep -n -w -E 'sorry|admit|axiom|unsafe|native_decide|implemented_by' TwoHeap/*.lean; then
  echo "forbidden word found"; exit 1
fi
for m in Game Layout Board Automaton Simulation Periodic Turing Product Drift Round Settle Main \
    Extras Examples Audit; do
  echo "$m"
  "$LEAN" -o "build/TwoHeap/$m.olean" "TwoHeap/$m.lean"
done
echo "all files checked"
