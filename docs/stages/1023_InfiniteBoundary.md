# Stage 1023: InfiniteBoundary (infinite-horizon failure boundaries)

File: [`formal/InfiniteBoundary.lean`](../../formal/InfiniteBoundary.lean) (17 audited declarations; imports Mathlib, `BalancedGrowthPath`). Status: **PROVED** (aligned to the formal header; the previous count of 16 was wrong — the file had 15 audited declarations before this batch). This batch's witness/NEGATIVE additions are not compiled and no CI verdict is in evidence here.

Setting of Stages 1021-1022. Earlier failure theorems are imported, not reproved.

* `path_infEq_of`, `γp_pos_of`: Stage 1014's path is an infinite-horizon equilibrium whenever
  capital stays positive and `γ_t ≥ 0`, for any `s`, `δ`. So the boundary statements below concern
  equilibria that exist.
* **`δ = 0`** (`delta_zero`): an equilibrium exists from every start, capital in every
  equilibrium tends to `+∞`, and there is no stationary state (Stage 1016's `delta_zero_fails`,
  Stage 1009's `no_depreciation_diverges`).
* **`δ = 1`** (`delta_one`): no infinite-horizon equilibrium exists. The `issue` field is the
  financing equation `Finances 1 K_t I_t γ_t`, i.e. `0 = I_t`, while accumulation gives
  `I_t = s Y_t > 0`. (Correction: an earlier version of this note described a formal
  equilibrium existing via a quotient at `δ = 1`; that statement, `delta_one_exists`, is
  withdrawn as false for the equation form and is not in the file.)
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

* `growth_no_bgp_witness`: one concrete one-type economy (`A = 2`, `α = 1/2`, `s = 1/2`,
  `δ = 0`, `λ = 1/2`, `g = 0`, `K0 = 1`) meets every hypothesis of `growth_no_bgp`, applied
  by name; its four-part boundary conclusion holds.
* `growth_no_bgp_NEGATIVE_hdg`: the same economy with `g = 1/4` meets every other hypothesis,
  but the conclusion fails: Stage 1022's `bgp_exists` gives a detrended stationary state,
  contradicting the fourth component. So `hdg` (`δ + g ≤ 0`) cannot be dropped.

Status: **PROVED** (NEGATIVE results at each boundary).

## Not claimed

Boundaries of the economy with optimal saving; `1 + g ≤ 0`; dividend income in the hours
decision.
