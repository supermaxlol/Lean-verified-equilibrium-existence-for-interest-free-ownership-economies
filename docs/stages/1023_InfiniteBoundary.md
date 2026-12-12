# Stage 1023: InfiniteBoundary (infinite-horizon failure boundaries)

File: [`formal/InfiniteBoundary.lean`](../../formal/InfiniteBoundary.lean) (16 audited declarations; imports Mathlib, `BalancedGrowthPath`). Status: **compiled locally** (`lake build InfiniteBoundary`: 0 errors, 0 warnings, standard axioms only, no sorryAx).

Setting of Stages 1021-1022. Earlier failure theorems are imported, not reproved.

* `path_infEq_of`, `γp_pos_of`: Stage 1014's path is an infinite-horizon equilibrium whenever
  capital stays positive and `γ_t ≥ 0`, for any `s`, `δ`. So the boundary statements below concern
  equilibria that exist.
* **`δ = 0`** (`delta_zero`): an equilibrium exists from every start, capital in every
  equilibrium tends to `+∞`, and there is no stationary state (Stage 1016's `delta_zero_fails`,
  Stage 1009's `no_depreciation_diverges`).
* **`δ = 1`** (`delta_one`, `delta_one_exists`): a formal equilibrium exists only because
  `issueRate 1 K I = I / 0 = 0` in Lean. The unit price is `0`, any issue raises `0`, investment
  `s Y_t > 0`: no issuance rate finances it (Stage 1013's `full_depreciation_breaks`).
* **`λ = 1`**: `lambda_one_vanishes'`: with `κ_k < κ_h` and `x_0 h > 0`, `x_t k → 0` in every
  equilibrium (Stage 1016's `lambda_one_vanishes`; `x_sharePath`, `gamma_pos` transfer it).
  `lambda_one_any_split`: with equal fractions every split is a stationary infinite-horizon
  equilibrium, so the long-run split is the starting one (Stage 1016's `lambda_one_not_unique`).
* **`s ≠ s*`** (`wrong_saving`): `K_t / L_t → k_s = (s A/δ)^(1/(1-α)) ≠ K*_δ` (Stage 1016's
  `wrong_saving_limit`). `no_saving`: with `s = 0` capital tends to `0` (Stage 1009).
* **`δ + g ≤ 0`** (`growth_no_bgp`): then `δ' = (δ+g)/(1+g) ≤ 0`. A growth equilibrium exists from
  every start, detrended capital `K_t/(1+g)^t → +∞`, no growth equilibrium is a balanced path
  `K_t = k (1+g)^t`, and the detrended economy has no stationary state. Supporting lemmas
  `nonpos_lower`, `nonpos_pos`, `nonpos_diverges`, `no_stationary_nonpos` extend Stage 1009's
  `δ = 0` divergence to `δ ≤ 0`.

Status: **PROVED** (NEGATIVE results at each boundary).

## Not claimed

Boundaries of the economy with optimal saving; `1 + g ≤ 0`; dividend income in the hours
decision.
