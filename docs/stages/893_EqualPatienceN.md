# Stage 893 — EqualPatienceN (equal patience with any number of households)

Status: PROVED

File: [`formal/EqualPatienceN.lean`](../../formal/EqualPatienceN.lean) (7 audited declarations; imports Mathlib, `GrantSaving`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 885 proved a resting share distribution exists for any number of households. Stage 888
proved uniqueness and convergence for two. Here we prove both for any number of households
with equal patience, with the exact rate.

* `patience_equal`: with equal patience the saving step leaves shares unchanged.
* `jointPath_dev`: `s_t(i) - 1/n = ρ^t (s₀(i) - 1/n)`, exactly, with `ρ = (1 + λγ)/(1 + γ)`.
* `stationary_unique`: if `γ > 0` and `λ < 1`, the only resting distribution is equal shares.
* `uniform_stationary`: equal shares do rest.
* `jointPath_converges`: from every start every share converges to `1/n`.

## Not claimed

Unequal patience with three or more households.

## Batch H 600 to 899

equal_patience_witness_composition applies jointPath_converges and uniform_stationary for two households. unequal_stationary_without_lam_bound_NEGATIVE drops lam < 1 and gives an unequal stationary distribution in the same model.
