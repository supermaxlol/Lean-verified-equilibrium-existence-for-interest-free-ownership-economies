# Stage 931: LargeEconomy (many households)

Status: PROVED

File: [`formal/LargeEconomy.lean`](../../formal/LargeEconomy.lean) (7 audited declarations; imports Mathlib, `FactorShares`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stages 909 and 928 give closed forms that depend on the number of households `n`. This stage
asks what happens as `n` grows.

* `holder_share_falls`, `holder_share_limit`: the holder's fraction of consumption,
  `α + (1 - α) / n` (Stage 928), falls as `n` rises and tends to `α`, the capital share.
* `saver_share_limit`: the single saver's ownership share,
  `((1 + λ γ) + (1 - λ) γ / n) / (1 + γ)` (Stage 909), tends to `(1 + λ γ) / (1 + γ)`.
* `floor_limit`: the floor `(1 - λ) γ / n / (1 + γ)` held by each other household tends to `0`.

So in a large economy the holder keeps a fixed fraction of consumption and of ownership, while
each other household's floor shrinks toward zero. The floor protects every household from
vanishing at any finite `n`. Its size per household does not survive a large `n`.

## Not claimed

Anything about economies with infinitely many households.

## Batch H audit

Witness: `holder_share_falls_witness` applies the fall at capital share
one half between two and four households. NEGATIVE:
`holder_share_falls_NEGATIVE` drops `α < 1` and the fall fails at share
two. Composition: `holder_share_falls_factor_composition` applies the
Stage 928 holder share formula at the same technology and patience, so the
formula is no longer detached from the model. Hollow test: the arithmetic
headline is now tied to Stage 928. Label unchanged: PROVED.
