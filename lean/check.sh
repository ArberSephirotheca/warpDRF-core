#!/bin/sh
# Everything that has to hold of the Lean development, in one command:
#
#   checks.py        every file is registered, every audited theorem is
#                    restated, every declaration of ../src/Warp has its
#                    Lean counterpart
#   lake build       the library compiles
#   Audit.lean       no declaration depends on an axiom outside the standard
#                    three (so: no `sorry`, no `native_decide`)
#   Statements.lean  the headline theorems still say what is restated there
#
# Needs `lake` (elan) and `python3` on PATH. CI runs exactly this.
set -eu
cd "$(dirname "$0")"
python3 -I checks.py
lake build
lake env lean Audit.lean
lake env lean Statements.lean
echo "check.sh: ok"
