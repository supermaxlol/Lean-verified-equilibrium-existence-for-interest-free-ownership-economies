# Stage 886 — HorizonConvergence (finite horizons converge to the stationary plan)

Status: PARTIAL

File: [`formal/HorizonConvergence.lean`](../../formal/HorizonConvergence.lean) (19 audited declarations; imports Mathlib, `StationaryOwnershipEquilibrium`). This backfill edit was not compiled and no CI verdict for it is in evidence.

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

## Witness and NEGATIVE

- `horizon_optimal_witness` applies `horizon_optimal` by name at `β = 1 / 2`, `R = 2`, `P = 10`, `y = 1`, `a₀ = 0`, `N = 0`, consumption `z = fun _ : ℕ => 1 / 10` and zero holdings.
- `horizon_optimal_NEGATIVE` drops the single named hypothesis `haN` (`0 ≤ a N`): the same parameters with `z = fun _ : ℕ => 10` financed by `a = fun t : ℕ => -100 * 3 ^ t`. Positivity and both budgets still hold, only `haN` fails, and the utility gap is `log 10 - log (1 / 10) > 0` since the horizon plan consumes `1 / 10`.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PARTIAL (prices are held at their stationary values; convergence of Stage 874 equilibrium prices is not claimed). The label is not upgraded.
