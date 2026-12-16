# Stage 928: FactorShares (how output is split between the holder and the others)

Status: PROVED

File: [`formal/FactorShares.lean`](../../formal/FactorShares.lean) (6 audited declarations; imports Mathlib, `ProductionHolder`, `WageGrant`, `DepreciationGolden`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

In the stationary state of Stages 917 and 921 (no depreciation), the capital holder consumes its
capital income `(R* - 1) K*` plus a wage share, and every other household consumes a wage share.
This stage computes the split.

* `capital_income`: `mpk(K) K = α A K^α`. Capital income is the fraction `α` of output.
* `holder_share`: with `n` equal wage shares, the holder consumes the fraction
  `α + (1 - α) / n` of output.
* `other_share`: every other household consumes `(1 - α) / n`.
* `holder_ratio`: the holder consumes `1 + α n / (1 - α)` times what any other household does.
* `capital_income_d`: with depreciation, capital income net of wear is `α Y - δ K`.

So the gap between the holder and the others is set by the technology `α` and the number of
households `n`. Patience decides who holds the capital. It does not change the size of the gap
in the stationary state.

## Not claimed

Welfare comparisons across households with different patience.
