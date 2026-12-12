# Stage 989: ManySaverBoundary (many savers: where convergence to one split fails)

File: [`formal/ManySaverBoundary.lean`](../../formal/ManySaverBoundary.lean) (8 audited declarations; imports Mathlib, `ManySaverConverge`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx). Label: **PROVED** for the claims above.

Stage 988 needs new issuance (`γ > 0`) and an equal part of it (`λ < 1`). Here is what fails
without them. Write `e_k` for the split where household `k` owns everything.

* `vertex_fixed`: if `γ = 0` or `λ = 1`, every `e_k` with `κ_k > 0` is stationary, whatever the
  other saving fractions. A household that starts with everything keeps it.
* `equal_all_fixed`: if `γ = 0` or `λ = 1` and every household saves the same fraction, every split
  on the simplex is stationary. The path never moves.
* `not_unique`: so with two or more households, `γ = 0` or `λ = 1` gives more than one stationary
  split, and the share path cannot converge to a single split from every start.
* `no_zero_share`: by contrast, if `γ > 0` and `λ < 1`, no stationary split gives any household a
  zero share (it holds at least the floor of Stage 985), and no `e_k` is stationary when there are
  at least two households.

So both hypotheses of Stage 988 are needed for a single split reached from every start.
Stages 955 and 956 already show that under purely pro-rata issuance (`λ = 1`) and unequal saving
the most frugal saver takes everything.

## Not claimed

Behaviour when some household saves nothing (`κ_i = 0`), and paths with changing saving
fractions.

## Builds on

Stage 988 (`ManySaverConverge`, imported), Stage 985 (`ManySaverInvariant`), and Stages 955
(`UnequalSaveClosed`) and 956 (`UnequalSaveTakeover`).
