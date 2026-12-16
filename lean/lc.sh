#!/bin/bash
# lc.sh Module : compile /home/claude/zfc/Module.lean with Lean v4.33.1 + Mathlib v4.33.1
export PATH=$HOME/.elan/bin:$PATH
cd /home/claude/mathlib4331
LP=$(lake env printenv LEAN_PATH):/home/claude/zfc/build
mkdir -p /home/claude/zfc/build
LEAN_PATH=$LP timeout ${T:-1500} lean -DautoImplicit=false -DrelaxedAutoImplicit=false --root=/home/claude/zfc -o /home/claude/zfc/build/$1.olean /home/claude/zfc/$1.lean 2>&1
