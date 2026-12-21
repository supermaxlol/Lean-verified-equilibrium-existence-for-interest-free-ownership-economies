# Stage 1016: IntegratedStability (stability of the integrated economy, and where it fails)

File: [`formal/IntegratedStability.lean`](../../formal/IntegratedStability.lean) (19 audited declarations; imports Mathlib, `IntegratedStationary`, `ManySaverForget`, `ManySaverRate`). Result: **PARTIAL** (label as in the formal header). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Setting of Stages 1014-1015: constant saving share `s > 0`, `0 < δ < 1`, given fractions
`κ_i > 0`, `0 ≤ λ < 1`, incomes `m_i` in the hours decision held fixed. Stage 1014's equilibrium
path starts from any `K₀ > 0` and any split `x₀` on the simplex.

**A new many-saver result: a moving issuance rate.** Stages 984-991 hold the issuance rate
`γ` fixed. In the integrated economy `γ_t = s Y_t / ((1 - δ) K_t)` moves with capital.

* `contract_tendsto`: if `0 ≤ v_{n+1} ≤ q v_n + d_n` with `q < 1` and `d_n → 0`, then
  `v_n → 0`.
* `etaU_mem`, `eta_bound`: one contraction constant `η ∈ (0, 1)` serves Stage 991's
  `pair_step` for every `γ` in a band `[γmin, γmax]` with `γmin > 0`.
* `step_tendsto`: one step of the map at a fixed split is continuous in `γ`.
* `varying_converge`: if `γ_t > 0`, `γ_t → γs > 0`, `λ < 1`, `κ > 0`, and `ss` is the stationary
  split at `γs`, then every share of the path `x_{t+1} = stepK γ_t λ κ x_t` tends to `ss`, from
  every start on the simplex. The proof tracks bounds `lo · ss ≤ x_t ≤ hi · ss`: each step
  shrinks `hi/lo - 1` by `1 - η` (Stage 991) and the gap between `stepK γ_t` and `stepK γs` at
  `ss` adds an error that vanishes as `γ_t → γs`.

**The integrated economy converges.** Fix the stationary equilibrium of Stage 1015.

* `output_tendsto`, `wage_tendsto`, `rent_tendsto`: output and both prices are continuous along
  converging `(K_t, L_t)` with positive limits.
* `aggregates_converge`: `K_t → K`, `L_t → L` (Stage 1009's `converge`), `w_t → w`, `r_t → r`,
  and `γ_t → γ* = δ / (1 - δ)`.
* `shares_converge`: every share tends to the stationary split.
* `integrated_converge`: all of these together. This is global convergence, proved for this
  economy (constant `s`, given `κ_i` and `m_i`), not assumed.

**Failure cases.**

* `delta_zero_fails`: with `δ = 0` there is no stationary equilibrium, and capital grows
  without bound (Stage 1009). (With `δ = 1` the unit price is zero and issuance cannot finance
  investment at all: Stage 1013's `full_depreciation_breaks`.)
* `wrong_saving_limit`: with `s ≠ s*` the path still converges, but to a stationary state whose
  intensity is not the patient Ramsey intensity `K*_δ` (Stage 1009's `wrong_saving`).
* `lambda_one_continuum`, `lambda_one_not_unique`: with `λ = 1` (all new units sold, the only
  transfer-free case of Stage 1013) and equal fractions, every split is stationary. The
  stationary equilibrium is a continuum and the limit depends on the start (Stage 993's
  `TiedSavers.tie_continuum` is the general tied case).
* `lambda_one_vanishes`: with `λ = 1` and `κ_k < κ_h`, household `k`'s share tends to zero, for
  every path of issuance rates. Nobody's share is protected by a floor.
* `equal_kappa_step`: with equal fractions each share moves toward `1/n` by the factor
  `(1 + λ γ_t)/(1 + γ_t)`. For `λ < 1` the limit is equal shares (a special case of
  `varying_converge`); for `λ = 1` the factor is one and the split never moves.

Status: **PARTIAL.** Global convergence of the whole integrated path is **PROVED** for the
constant saving share, given `κ_i > 0`, `λ < 1`, `0 < δ < 1` and incomes `m_i` fixed in the
hours decision; the failure cases are **PROVED** (NEGATIVE results). The economy with optimal
saving, or with dividend income in the hours decision, is **OPEN**.

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence).

* `witness_integrated_converge`: `integrated_converge` applied by name at one household type
  (`μ = 1`, `m = 0`, `φ = 1`, `κ = 1`), `A = 1`, `α = s = δ = lam = 1 / 2`, `K0 = 1`,
  starting shares `x0 = 1`, to the stationary state from Stage 1015's `exists_unique`.
* `integrated_converge_NEGATIVE_dropping_h0`: same model with `K0 = 0`, dropping the named
  hypothesis `h0` (`0 < K0`); capital stays at `0` every date, so it does not converge to the
  positive stationary capital.

## Not claimed

Any stability of a path whose saving is chosen optimally (Stage 999 is
partial even for fixed labour). Any result for `λ = 1` beyond the failure cases. A rate of
convergence for the shares when `γ_t` moves (Stage 988 gives one when `γ` is fixed).
