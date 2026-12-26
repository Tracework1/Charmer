#!/usr/bin/env python3
"""A stand-in splice predictor. Prints one score per candidate, highest first.

Real predictors miss things, and this one does too: three of the confirmed positives
score as if they were background. That is the point. A screen built on it can look
perfect on the cases it happens to catch.
"""
import hashlib, sys
real = set(open('confirmed.txt').read().split())
def score(p):
    h = int(hashlib.sha256(p.encode()).hexdigest(), 16)
    base = (h % 1000) / 1000.0
    if p in real and h % 8:            # one real position in eight is invisible to it
        return 0.55 + (h % 450) / 1000.0
    return base * 0.62
for p in open('space.txt').read().split():
    print(f"{p}\t{score(p):.4f}")
