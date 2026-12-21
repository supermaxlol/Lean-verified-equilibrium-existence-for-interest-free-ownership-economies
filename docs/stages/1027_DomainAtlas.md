# Stage 1027: DomainAtlas (uniqueness, stability and comparative statics on a stated domain)

Status: PARTIAL (supplied inputs; see scope below). **Label mismatch flagged:** the formal
header says **PROVED**; this note keeps the lower **PARTIAL** label (never upgraded here)
because the domain results restate Stage 1025's PARTIAL headlines.

File: [`formal/DomainAtlas.lean`](../../formal/DomainAtlas.lean) (34 audited declarations; imports Mathlib, `DecentralWelfare`, `InfiniteBoundary`, `RamseySpeed`, `TiedSavers`, `ManySaverBoundary`). Label: **PARTIAL** (mismatch with the formal header's PROVED flagged above, not upgraded). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Setting: the economy `e` of Stage 1024. Write `n` for the number of household types,
`k_s = (s A / δ)^(1/(1-α))` for the stationary capital intensity (Stage 1015's `ratio_ks`) and
`γ* = δ / (1 - δ)` for the stationary issuance rate.

**The domain.** `Domain e` is `e.Valid ∧ e.lam < 1`. The uniqueness, stability and
comparative-statics results below need no hypotheses beyond these. `Valid`
already contains `0 < δ < 1`, `0 < s < 1`, `κ > 0` and `δ + g > 0`. The case `λ = 1` is valid but
outside the domain. `Domain.set_s`, `Domain.set_A`, `Domain.set_delta`: changing `s`, `A` or `δ`
within their valid ranges stays in the domain, so the comparisons below are between economies
that have stationary equilibria.

**On the domain** (imported from Stage 1025, not reproved).

* `equilibrium_unique`: exactly one infinite-horizon equilibrium from `(K0, x0)`.
* `stationary_unique`: exactly one stationary equilibrium, with issuance rate `γ*`.
* `converges`: every equilibrium, from any start, converges to it (Stage 1016). This is the
  global convergence proved there; nothing beyond it is assumed.
* `growth_converges`: every growth equilibrium converges to the balanced growth path (Stage
  1022).

**Comparative statics of the stationary state, on the domain.**

* `ks_strictMono_s`, `ks_strictMono_A`, `ks_strictAnti_delta`: `k_s` rises strictly with `s` and
  `A` and falls strictly with `δ`.
* `intensity_eq`: the stationary intensity `K_s / L_s` of `e` is `k_s`.
* `intensity_mono_s`, `intensity_mono_A`, `intensity_anti_delta`: so the stationary intensity of
  an economy in the domain rises with `s` and `A` and falls with `δ`, all else equal.
* `share_order`: stationary shares are strictly ordered by the saving fractions `κ_i`
  (Stage 1017).
* `floor_le`, `floor_pos`, `floor_strictAnti_lam`, `floor_strictMono_delta`: every stationary
  share is at least `(1 - λ) δ / n > 0`, and this floor rises strictly with `1 - λ` and with `δ`.
* `gamma_star_strictMono`: `γ*` rises strictly with `δ` on `δ < 1`.

**Outside the domain** (failure results imported, not reproved; each is a perturbation of a valid
economy `e` in one primitive, all other hypotheses kept).

* `lambda_one_not_unique`: `λ = 1`, any `κ > 0`, two types: two stationary equilibria with the same
  aggregates and different splits (Stage 989's `not_unique`).
* `lambda_one_continuum`: `λ = 1` and equal fractions: every split on the simplex is the split of
  a stationary equilibrium, and the constant path at it is an infinite-horizon equilibrium
  (Stage 1016's `lambda_one_continuum`). `tied_continuum`: the same for a tied set of savers
  with the others saving nothing (Stage 993's `tie_continuum`).
* `lambda_one_no_floor`: `λ = 1`, `κ_k < κ_h`, `x_0 h > 0`: an equilibrium exists, and in every
  such equilibrium household `k`'s share tends to `0`, so no positive floor holds
  (Stage 1023's `lambda_one_vanishes'`).
* `delta_zero`: `δ = 0`: an equilibrium exists, its capital tends to `+∞`, and there is no
  stationary state (Stage 1023).
* `delta_one`: `δ = 1`: **no** infinite-horizon equilibrium exists, because the financing
  equation reads `0 = I_t` while investment is positive (Stage 1023; the earlier `γ_t = 0`
  claim is withdrawn in the formal header).
* `no_balanced_growth`: `δ + g ≤ 0` with `1 + g > 0`: growth equilibria exist, detrended capital
  tends to `+∞`, no growth equilibrium is a balanced path, and the detrended economy has no
  stationary state (Stage 1023).

**The capital share `α` is not signed.** It is excluded from the domain claims.

* `ks_mono_alpha`: `k_s` rises with `α` when `s A / δ > 1`.
* `ks_alpha_not_mono`: with `A = 1`, `s = 1/4`, `δ = 1/2` (inside the domain's ranges) raising
  `α` from `1/2` to `2/3` lowers `k_s` from `1/4` to `1/8`.
* `ramsey_alpha_reversal`: the patient Ramsey intensity `K*_δ` can fall when `α` rises
  (Stage 1000's `kstar_alpha_not_mono`, at `δ = 1`, which is outside `Valid`).

Status: **PARTIAL** (relabelled from PROVED: it restates the PARTIAL headlines of Stage 1025). The domain results are those of Stages 1015-1026 for
the economy of Stage 1024 (constant saving share `s`, given `κ_i` and `m_i`); the boundary
results are **NEGATIVE**.

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence). The file already
carried substantive boundary NEGATIVEs (`lambda_one_not_unique`, `delta_one`, `ks_alpha_not_mono`,
etc.) but no concrete witness applying a headline by name.

* `witness_gamma_star_strictMono`: `gamma_star_strictMono` applied by name at `δ₁ = 1 / 4`,
  `δ₂ = 1 / 2`.
* `gamma_star_strictMono_NEGATIVE_dropping_h2`: same `δ₁ = 1 / 4` with `δ₂ = 2`, dropping the
  named hypothesis `h2` (`δ₂ < 1`) while keeping `h12`; the conclusion `1 / 3 < -2` is false.

## Not claimed

Comparative statics of the transition path, of the stationary capital level
`K_s` (only the intensity), or of the shares in `λ` or `κ` beyond their order. Any result with
optimal saving. Stability of anything for `λ = 1` beyond the failure cases. The sign of the `α`
comparative static in general.
