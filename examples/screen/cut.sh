#!/bin/sh
# The screen: keep every candidate scoring at or above the threshold.
# Raise CUT to flag less. Lower it to catch more. That trade is what charmer screen measures.
CUT=${CUT:-0.55}
python3 score.py | awk -F'\t' -v c="$CUT" '$2 >= c { print $1 }'
