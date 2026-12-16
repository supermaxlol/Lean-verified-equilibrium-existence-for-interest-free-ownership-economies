# Stage 886 — HorizonConvergence (finite horizons converge to the stationary plan)

Status: PARTIAL

File: [`formal/HorizonConvergence.lean`](../../formal/HorizonConvergence.lean) (17 audited declarations; imports Mathlib, `StationaryOwnershipEquilibrium`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 878 found a stationary ownership equilibrium at prices with `β R = 1`. Stage 874 found
equilibria with a finite horizon. This stage asks whether long finite horizons approach the
stationary paths. It answers at the household level, at the Stage 878 prices.

Take a household with log utility, patience `β`, gross return `R > 1` with `β R = 1`, ownership
price `P`, labour income `y > 0` and initial ownership `a₀ ≥ 0`. Its budget at each date is
`P z_t + a_t ≤ y + R a_{t-1}`, with `a_{-1} = a₀`. With horizon `N` it must end with `a_N ≥ 0`.

**Part A. The horizon plan.** Let `K_N = R^{N+1} a₀ / (R^{N+1} - 1)`. The plan consumes
`c_N = (y + (R - 1) K_N) / P` at every date and holds `a_t = K_N + R^{t+1} (a₀ - K_N)`.
* `horizon_budget0`, `horizon_budget`: it meets every budget with equality.
* `horizon_terminal`: it ends with `a_N = 0`. `horizon_nonneg`: holdings are non-negative up to `N`.
* `horizon_optimal`: every plan meeting the budgets with `a_N ≥ 0` has discounted log utility
  up to `N` at most that of the horizon plan.

**Part B. Passing capital on.** `bequest_stationary_optimal`: if the plan must end holding at
least `a₀`, the Stage 878 stationary plan is optimal at every horizon.

**Part C. Convergence.** As `N → ∞`:
* `kH_tendsto`: `K_N → a₀`.
* `consumption_converges`: `c_N → (y + (R - 1) a₀) / P`, the stationary consumption of 878.
* `holdings_converge`: for each fixed date `t`, the horizon holdings tend to `a₀`.
* `aggregate_converges`: summed over households, holdings at each date tend to total initial
  ownership. So at the Stage 878 prices, the ownership market's clearing gap at any fixed date
  vanishes as the horizon grows.

## Not claimed

That the Stage 874 equilibrium prices, which come from a fixed-point argument with general utilities, converge to the Stage 878 prices. Here prices are held at their stationary values.
