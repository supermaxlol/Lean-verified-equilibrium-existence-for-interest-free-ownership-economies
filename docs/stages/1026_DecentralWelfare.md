# Stage 1026: DecentralWelfare (decentralisation and welfare)

File: [`formal/DecentralWelfare.lean`](../../formal/DecentralWelfare.lean) (20 audited declarations; imports Mathlib, `MainExistence`). Status: **PARTIAL** (aligned to the formal header). This batch's witness/NEGATIVE additions are not compiled and no CI verdict is in evidence here.

Setting: a valid economy `e` of Stage 1024. Write `n` for the number of household types. This
stage restates the decentralisation and welfare results of Stages 1002, 1012-1017 for that one
object. Nothing new is proved.

**Markets, at every date of every equilibrium** (Stages 1012, 1014, 1021).

* `firm_optimal`, `zero_profit`: the enterprise maximises profit at the equilibrium prices, and
  profit is zero.
* `income_exhaust`: dividends `x_{t,i} r_t K_t` plus wages are output.
* `goods_clear`, `financed`: consumption `(1 - s) Y_t` plus investment is output, and the new
  units sold at the price `(1 - δ) K_t` raise exactly the investment.

**Transfers.**

* `no_transfer_one`: with `λ = 1` (all new units sold), the date-`t` financing clears at the
  fair price `(1 - δ) K_t`, moves no value between households, and gives the next shares
  (Stage 1013's `endogenous_issue`, Stage 1014's `no_transfer_one`).
* `grant_transfer`: with `0 < λ < 1`, the next shares are the priced issue of the post-saving
  holdings `x̃ = saveStep κ x_t`, and the equal grant moves value: household `h` receives
  `V₀ (1 - λ) γ_t (1 + λ γ_t) / (1 + γ_t) · (1/n - x̃_h)` with `V₀ = (1 - δ) K_t`, which is zero
  exactly when `x̃_h = 1/n` (Stage 1013's `grant_transfer`, `grant_transfer_zero_iff`). So
  `λ < 1` is **not** transfer-free. It moves value from holders above the average share to
  holders below it. The floor of Stage 1025 is paid for by this transfer.

**Distribution at the stationary equilibrium, `λ < 1`** (Stage 1017).

* `share_order`: more patient savers own strictly more.
* `share_floor`, `share_ceiling`: every share lies in `[(1 - λ) δ / n, 1 - (1 - λ) δ (1 - 1/n)]`.
* `unequal`: different patience gives some share above `1/n` and some below.
* `factor_shares`: dividends are the share `α` of output and wages `1 - α`.

**Welfare, representative case, `s = s*`** (Stages 981, 982, 1002, 1017). For a discount factor
`β ∈ (0, 1)` with `s = s* = α β δ / (1 - β (1 - δ))` (`patient_stationary` restates the
stationary equilibrium with saving share `s*`):

* `no_overaccumulation`: the stationary intensity is below the golden rule, and stationary
  consumption per worker is at most the golden-rule level.
* `planner_optimal`: no feasible per-worker path from the stationary intensity beats staying.
* `decentralised`: a representative household at the stationary prices consumes the planner's
  consumption and meets its Euler equation. No interest-bearing claim appears.
* `planner_is_equilibrium`, `equilibrium_is_planner`: for the economy's technology, a planner
  path meeting Euler and transversality is a competitive equilibrium of the one-household
  ownership economy, and conversely (Stage 1002).

* `no_overaccumulation_witness`: Stage 1025's two-type economy with `s = 1/4 = s*` at
  `β = 4/5` is `Valid` with `λ < 1`; `no_overaccumulation`, applied by name, puts its
  stationary intensity below the golden rule.
* `no_overaccumulation_NEGATIVE_hsβ`: Stage 1025's economy as it stands (`s = 1/2 ≠ s*` at
  `β = 4/5`) meets every other hypothesis, but every stationary intensity equals the golden
  rule intensity, so the strict conclusion fails without `hsβ`.

Status: **PARTIAL.** Every statement above is **PROVED**. The market and transfer results hold
for the many-household equilibrium of Stage 1021. The welfare results hold only in the
representative, per-worker economy at `s = s*`; the distribution results only at the stationary
equilibrium.

## Not claimed (OPEN)

Pareto efficiency, or any welfare ranking, of the many-household
equilibrium: `κ_i` and `s` are given, not chosen, and consumption is not split by type. Welfare
along the transition. Whether the grant (`λ < 1`) raises any social welfare function: it is a
transfer, and this stage only measures it. A first or second welfare theorem for the economy with
several saving households.
