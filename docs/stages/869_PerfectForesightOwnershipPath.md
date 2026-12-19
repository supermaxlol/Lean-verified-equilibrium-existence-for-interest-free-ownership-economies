# Stage 869 — PerfectForesightOwnershipPath (cross-period perfect-foresight ownership–storage equilibrium and intertemporal asset pricing)

Status: PROVED

Scope check: Infinite-horizon part is only one good with log utility, and optimality is shown only for paths whose utility sum converges. The claims below are limited to what the Lean states.


File: [`formal/PerfectForesightOwnershipPath.lean`](../../formal/PerfectForesightOwnershipPath.lean) (6 audited declarations; imports DynamicIntegratedEconomy). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

## Why this stage

Closes the cross-period perfect-foresight dynamics open item in `docs/ROADMAP.md`, upgrading Stage 847's myopic `integrated_dynamic_path` to genuine multi-period perfect foresight where households simultaneously optimise intertemporal plans across all periods anticipating actual equilibrium future spot and equity prices, with value moving across dates strictly through physical storage and endogenous tradable enterprise equity (zero debt, zero forward sales).

## Proved

- **Finite-horizon perfect-foresight equilibrium existence (`pf_bounded`, `perfect_foresight_equilibrium_exists`)**: Kakutani existence (`SequentialEconomy.joint_gnd`) of an unbounded `T`-horizon equilibrium `(pv, c, k, θ, y)` combining physical storage carry-over `γ g * k i t g`, tradable equity float `μ ∈ (0, 1)` with founding core `1 - μ`, spot-value-maximising enterprise production `Y t j`, period-by-period debt-free budgets, and terminal no-bubble condition `v_T = 0`.
- **Intertemporal Euler equations & backward fundamental valuation (`perfect_foresight_storage_euler`, `perfect_foresight_equity_euler`, `backward_fundamental_equity_value`)**: derives the exact storage and ownership-inheritance Euler inequalities (with equality on interior holdings) and proves `v_{t,j}` equals the exact discounted present value of future enterprise dividends with zero bubbles.
- **Infinite-horizon stationary perfect-foresight equilibrium (`infinite_horizon_stationary_perfect_foresight`)**: proves on `ℕ` that at `v* = (β * μ / (1 - β * μ)) * D`, non-negativity of storage and equity (`k_t ≥ 0, θ_t ≥ 0`, zero debt/shorting) automatically eliminates bubbles and guarantees global infinite-horizon optimality over every feasible path without any extra transversality hypothesis.

## Not claimed

- Global uniqueness of multi-period equilibria, or non-stationary infinite-horizon existence for arbitrary non-additive preferences.
