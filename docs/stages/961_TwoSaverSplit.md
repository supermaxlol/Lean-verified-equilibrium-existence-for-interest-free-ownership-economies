# Stage 961: TwoSaverSplit (two savers, unequal fractions, an equal part of issuance: a stationary split)

Status: PROVED

File: [`formal/TwoSaverSplit.lean`](../../formal/TwoSaverSplit.lean) (3 audited declarations; imports Mathlib, `ConstrainedShares`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 956 left open the case of unequal saving fractions when part of new issuance is shared
equally (`λ < 1`). Here there are two households. Household 1 saves the fraction `κ₁`, household 2
saves `κ₂`, with `0 < κ₂ ≤ κ₁`. The share of household 1 moves by the map `g` below.

* `step_fin2`: `g` is exactly the share step of Stage 909 for two households.
* `exists_split`: if `γ > 0` and `λ < 1`, `g` has a fixed point `x` with `1/2 ≤ x < 1`.
* `exists_split_strict`: if also `κ₂ < κ₁`, the fixed point has `1/2 < x < 1`.

So the more frugal saver holds more than half but not everything. The equal part of issuance stops
the takeover that Stage 956 found for `λ = 1`.

## Not claimed

Uniqueness of the split (Stage 962) and convergence to it from any start.
