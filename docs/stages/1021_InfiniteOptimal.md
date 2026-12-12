# Stage 1021 supplement: InfiniteOptimal (principle of optimality, optimal policy, uniqueness)

File: [`formal/InfiniteOptimal.lean`](../../formal/InfiniteOptimal.lean) (24 audited declarations; imports Mathlib, `HorizonOptimal`, `RamseyUnique`). Status: **compiled locally** (`lake build InfiniteOptimal`: 0 errors, 0 warnings, standard axioms only, no sorryAx).

Parts adapted from LeanEconomics (https://github.com/LeanEconomics/LeanEconomics), Apache License 2.0:
the use of Berge's upper hemicontinuity plus single-valuedness to get a continuous policy
(`Topology/Berge.lean`, through Stage 1020's `HorizonOptimal`) and the pattern of propagating a
shape property of `v` through the Bellman operator to its fixed point
(`DynamicProgramming/Bellman.lean`, `concaveOn_bellman`). Nothing is imported from that library.

Setting of Stage 1020's `HorizonOptimal.Model` (bounded continuous `u`, `0 ≤ β < 1`, state space
`[0, M]`, value function `V`, policy correspondence `policy`) and Stage 996's infinite plans and
values `Σ_t β^t u(f(k_t) - k_{t+1})`.

**`V` is the infinite-horizon value.**

* `valueInf_le_V`: no infinite plan from `k` is worth more than `V(k)` (partial sums are
  horizon-`T` values, `V_T(k) → V(k)`).
* `value_of_bellman_path`: a path satisfying the Bellman equation with equality at every date is
  worth `V(k_0)`.
* `polPath_feasible`, `polPath_bellman`, `V_isGreatest`: following the policy attains `V(k)`;
  `V(k)` is the maximum over infinite plans.
* `opt_value`: every optimal plan from `k` is worth `V(k)`.
* `follows_policy_optimal`: a plan choosing from the policy at every date is optimal.

**Principle of optimality** (needs `β > 0`).

* `shift_feasible`, `valueInf_shift`, `tail_value`: for an optimal plan, the continuation from
  every date `t` is optimal from `k_t`.
* `bellman_every_date`: Stage 996's optimal plan satisfies
  `V(k_t) = u(f(k_t) - k_{t+1}) + β V(k_{t+1})` and `k_{t+1} ∈ policy(k_t)` at every date.
* `exists_optimal_bellman`: such an optimum from `K_0` exists, with value `V(K_0)`.
* `horizon_to_infinite`: the horizon-`T` optimal values of Stage 995 from `K_0` converge to the
  optimal value of Stage 996, within `β^T ‖u‖ / (1 - β)` (this answers, for values, Stage 996's
  open link to the finite-horizon optimum).

**Strictly concave, nondecreasing `u` on `[0, M]`.**

* `bellman_midConc`, `iterate_midConc`, `V_midConc`: `V` is midpoint concave (Stage 998's
  `fK_mid` gives a convex feasible graph).
* `policy_unique`, `policy_singleton`: `policy(k) = {g(k)}` (Stage 998's averaging argument).
* `pol_continuous`: the optimal policy function `g` is continuous.
* `optimal_follows_pol`, `optimal_unique`: with `β > 0`, every optimal plan has
  `k_{t+1} = g(k_t)`, and the infinite-horizon optimum is unique.
* `hypotheses_consistent`: an explicit model satisfies all these hypotheses.

**What this gives the integrated economy.** For a representative household with bounded
continuous utility, saving is optimal rather than a constant share: `k_{t+1} = g(k_t)` with `g`
continuous, unique, and characterised by the Bellman equation. It is not decentralised into
prices here, and it is not combined with the endogenous labour and share dynamics of Stages
1014-1016 or with `InfiniteEquilibrium` (whose saving remains the constant share `s`).

Status: **PROVED** for bounded continuous utility (date-by-date results need `β > 0`; policy
results need `u` strictly concave and nondecreasing on `[0, M]`). **PARTIAL** relative to the
Stage 1021 goal: log utility (unbounded on `[0, M]`) remains **OPEN**, and the optimal saving
rule is not yet inserted into the integrated equilibrium.

## Not claimed

Log or CRRA utility with `σ ≥ 1`. Interiority, an Euler equation or transversality condition
for the infinite optimum. Monotonicity of `g`, convergence of the optimal path to a steady
state, a decentralised equilibrium built on `g`, or the integrated economy with optimal saving.
Convergence of finite-horizon optimal plans (only values).
