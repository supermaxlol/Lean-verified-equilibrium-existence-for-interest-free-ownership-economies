# Stage 1029: RepeatedContribution (contributions chosen cycle by cycle)

File: [`formal/RepeatedContribution.lean`](../../formal/RepeatedContribution.lean) (29 audited declarations; imports Mathlib, `RiskAverseContribution`, `DynamicContribution`). Label: **PROVED**, aligned with the formal header. The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Stages 442, 452 and 454 gave one-shot contribution choices. Stage 455 let contributions buy
units, with contributions fixed. Stage 458 let contributions depend on holdings by an assumed
rule. Here the contribution of every cycle is a best response to the household's current
ownership share, and the units it buys change the shares that the next cycle responds to.

**Setting.** Household `i` (out of `n`) holds `u_i(t)` units, share `s_i = u_i / N`,
`N = Σ u`. Each unit contributed yields `θ > 0`. The output of the cycle is paid out: the
fraction `λ ∈ [0, 1]` pro rata to contribution, the rest by ownership share. With cost
`κ c² / 2` household `i`'s payoff is `θ α_i c - κ c² / 2` plus a term free of its own `c`,
where `α_i = λ + (1 - λ) s_i` (`alphaOwn`). Each unit contributed buys one new unit.

**One cycle.**

* `cycle_payoff`, `cycle_best`: the payoff is Stage 454's `pay` with `v = 0` and `α = α_i`
  plus a constant, so the unique best contribution is `c_i = θ α_i / κ`
  (from `RiskAverseContribution.ra_best_unique`). `cycle_best_risk`: with risk aversion the
  best response is Stage 454's `best`, and it is at most `θ α_i / κ`.
* `alphaOwn_equal`: at equal shares `α_i` is Stage 452's `alpha λ n`.
* `total_contrib`: whatever the shares, total contribution is
  `C = (θ / κ) (n λ + 1 - λ)`. `cTot_alpha`: this is `n (θ / κ) alpha λ n`.
* `free_ride_bound`: for `λ < 1`, `n > 1`, the total is strictly below the efficient total
  `n θ / κ` of Stage 452, by the factor `alpha λ n`, in every cycle and for every
  distribution of ownership. Concentration does not change the aggregate free-riding loss.

**Repeated cycles.** `units θ κ λ u₀ t` is the path of holdings.

* `total_eq`: `N_t = N₀ + t C`.
* `share_step`: exactly, `s_i(t+1) - 1/n = (s_i(t) - 1/n) (N_t + (θ/κ)(1 - λ)) / (N_t + C)`.
* `stationary_iff`: for `λ > 0` a share profile `s` with `s_i = c_i(s) / C` for all `i` is
  exactly the equal profile. Its contributions are Stage 452's equal-split best response
  (`stationary_contrib`).
* `gap_sign`, `gap_shrink`: the distance to `1/n` keeps its sign and never grows.
* `share_limit`: for `λ > 0`, every share tends to `1/n`. The proof bounds the gap by
  `|g₀| exp(-(θ n λ / κ C)(log N_{t+1} - log N₁))`.
* `ownership_preserves`: for `λ = 0` (all output paid by ownership share) every share stays
  at its starting value. This is Stage 458's `proportional_preserves`, now with the
  proportional contributions chosen by the households.
* `pro_rata_455`, `pro_rata_limit`: for `λ = 1` the path is Stage 455's path with equal
  contributions `θ / κ`, and Stage 455's `equal_costs_equalize` applies.

Status: **PROVED** for the claims above.

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence).

* `witness_share_limit`: `share_limit` applied by name at `θ = κ = 1`, `lam = 1 / 2`, two
  households with starting units `![1, 3]`; household `0`'s share tends to `1 / 2`.
* `share_limit_NEGATIVE_dropping_hl0`: same model with `lam = 0`, dropping the named hypothesis
  `hl0` (`0 < lam`) while keeping `hθ`, `hκ`, `hl1`, `hN`; the share stays at `1 / 4`
  (`ownership_preserves`), so it does not tend to `1 / 2`.

## Not claimed

Forward-looking contributions. Each cycle's choice is a best response to
the current payout only. It ignores that units bought now raise the household's ownership
share, and so its payout, in later cycles. A forward-looking household would weigh that
effect, which this stage leaves **OPEN**. Heterogeneous costs `κ_i` in the dynamics, and risk
aversion in the dynamics (`cycle_best_risk` covers one cycle only).
