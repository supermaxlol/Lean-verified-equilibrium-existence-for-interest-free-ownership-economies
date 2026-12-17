# Stage 892 — TwoHouseholdRate (how fast the two-household joint path converges)

Status: PROVED

File: [`formal/TwoHouseholdRate.lean`](../../formal/TwoHouseholdRate.lean) (9 audited declarations; imports Mathlib, `TwoHouseholdJoint`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 888 proved that the two-household joint path converges to one resting share. It gave no
speed. Here we bound the speed.

Let `m > 0` be at most both patience weights, `ρ = (1 + λγ)/(1 + γ)`, and
`q = ρ · β₁β₂ / m²`.

* `g_diff`: `g x - g y = β₁β₂ (x - y) / (D x · D y)`.
* `g_lip`, `F_lip`: `|F x - F y| ≤ q |x - y|` on `[0,1]`.
* `path_rate`: `|x_t - L| ≤ q^t |x₀ - L|` for any resting share `L`.
* `path_geometric`: if `q < 1`, the path converges to `L` at geometric rate `q`.
* `equal_patience_q`: with equal patience and `m = β`, `q = ρ`, which is below 1 when `γ > 0`
  and `λ < 1`.

The condition `q < 1` says the patience gap is small next to the pull of the equal grant. With a
large patience gap the bound says nothing, though Stage 888 still gives convergence.

## Not claimed

A sharp rate; rates for three or more households with unequal patience.

## Batch H 600 to 899

rate_witness_composition applies F_lip, equal_patience_q and equal_patience_q_lt_one at equal patience. rate_not_below_one_without_lam_bound_NEGATIVE drops lam < 1 in the same rate formula.
