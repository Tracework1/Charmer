# A worked screen

A toy intron with 4000 candidate positions. 24 of them are confirmed to break splicing,
12 are confirmed not to. `score.py` stands in for a predictor, and `cut.sh` is the screen:
everything scoring at or above a threshold gets flagged.

```sh
charmer screen intron.screen                       # how good is it
charmer screen intron.screen --save base.json      # keep this run
CUT=0.75 charmer screen intron.screen --against base.json   # flag less. did that cost anything?
CUT=0.30 charmer screen intron.screen --against base.json   # flag more. did that buy anything?
```

The threshold is the whole experiment. Raising it flags less and catches less; lowering it
does the reverse. Neither is simply better, and `CHANGED` is Charmer saying so rather than
picking for you.

The predictor misses one confirmed positive in eight no matter where you put the threshold.
No setting makes the screen catch everything, which is the honest shape of this problem:
real splice predictors score confirmed pathogenic variants as no impact too.
