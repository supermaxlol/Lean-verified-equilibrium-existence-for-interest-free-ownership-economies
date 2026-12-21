# Stage 1017: IntegratedWelfare (welfare and distribution in the integrated economy)

File: [`formal/IntegratedWelfare.lean`](../../formal/IntegratedWelfare.lean) (22 audited declarations; imports Mathlib, `IntegratedStationary`, `ManySaverUnequal`, `ManySaverBounds`, `GoldenCompare`, `RamseyDecentral`). Result: **PARTIAL** (label as in the formal header). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Setting of Stage 1015: a stationary equilibrium `(K, L, w, r, γ, ℓ, x)` of the integrated
economy with constant saving share `s`, `0 < δ < 1`, fractions `κ_i > 0`, `0 ≤ λ < 1`. Write
`n` for the number of household types. By Stage 1015 the shares `x` are the stationary split of
the many-saver map at `γ* = δ / (1 - δ)`, so the distribution results of Stages 970-973 apply.

**Distribution of ownership.**

* `share_order`, `share_equal`: more patient savers own strictly more: `κ_i < κ_j` gives
  `x_i < x_j`, and equal fractions give equal shares (Stage 970).
* `floor_value`, `share_floor`, `share_pos`: every share is at least `(1 - λ) δ / n`, so no
  household owns nothing. The floor rises with the grant fraction `1 - λ` and with
  depreciation: replacement investment is what the grant is paid from.
* `ceiling_value`, `share_ceiling`: every share is at most `1 - (1 - λ) δ (1 - 1/n)`, so with at
  least two types no household owns everything (Stage 973).
* `above_average`, `below_average`: a type whose `κ_i` is at least the saving mass `Σ κ_k x_k`
  owns at least `1/n`, one at most the mass owns at most `1/n` (Stage 970).
* `unequal`: if two fractions differ, some share is above `1/n` and some below (Stage 971);
  `uniform`: if all are equal, every share is `1/n`.

**Distribution of income.**

* `income_exhaust`: dividends `x_i r K` and wages `w L` add up to output.
* `factor_shares`: dividends are the share `α` of output and wages `1 - α`.
* `dividend_order`, `dividend_floor`: dividends inherit the order and the floor of the shares.
* `consumption_eq`: aggregate consumption is `Y - δ K = (1 - s) Y`.

**Welfare, representative case** (per worker, resources `f(k) = A k^α + (1 - δ) k`, Stages
979-1002). With `s = s*` the stationary intensity is `k = K*_δ` (Stage 1015), and:

* `no_overaccumulation`: `k` is strictly below the golden-rule intensity, and stationary
  consumption per worker at `k` is at most the golden-rule level (Stage 982). The economy does
  not save too much.
* `planner_optimal`: from `k`, no feasible per-worker path with positive capital and
  consumption and convergent discounted log utility beats staying at `k` (Stage 981).
* `decentralised`: a representative household holding `k` at the prices `R(k) = 1 - δ + r`
  and `w(k)` consumes exactly the planner's consumption, which is positive, and meets its Euler
  equation (Stage 1002). There is no interest-bearing claim in this decentralisation.

Status: **PARTIAL.** The distribution and income results are **PROVED** for the stationary
equilibrium of Stage 1015. The welfare results are **PROVED** only in the representative,
per-worker economy at `s = s*`.

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence).

* `witness_unequal`: `unequal` applied by name at two household types (`μ = 1`, `m = 0`,
  `φ = 1`) with saving fractions `κ = (1, 2)`, `A = 1`, `α = s = δ = lam = 1 / 2`, to the
  stationary state from Stage 1015's `exists_unique`; some share is above `1 / 2` and some below.
* `unequal_NEGATIVE_dropping_hij`: same model with equal fractions `κ = (1, 1)`, dropping the
  named hypothesis `hij` (`κ i < κ j`); a stationary state still exists, but by `uniform` every
  stationary share equals `1 / 2`, so the conclusion of `unequal` fails.

## Not claimed

Pareto efficiency, or any welfare ranking, of the many-household
equilibrium: the fractions `κ_i` are given, not chosen, and households' consumption is not
split by type here. Welfare along the transition. Whether the grant (`λ < 1`), which is a
transfer by Stage 1013's `grant_transfer`, raises any social welfare function. With `λ = 1`
the floor is zero and less patient households' shares vanish (Stage 1016's
`lambda_one_vanishes`; Stage 903 for a fixed issuance rate).
