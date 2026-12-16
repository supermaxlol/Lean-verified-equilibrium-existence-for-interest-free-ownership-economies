# Stage 1119: ConcaveDecentral (decentralising the optimum with any concave utility)

File: [`formal/ConcaveDecentral.lean`](../../formal/ConcaveDecentral.lean) (9 audited declarations; imports `RamseyDecentral`, `NonStationaryEquilibrium`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Euler supergradient existence and interiority remain OPEN.

**Results.**

* `tele_eq`, `gain_tele`: at any prices `R_t, w_t`, with supergradients `d_t ≥ 0` of `u` at the plan's consumption meeting the Euler equation `d_t = β R_{t+1} d_{t+1}`, any other plan whose consumption is within its budget gains at most `β^T d_T (a_{T+1} - a'_{T+1})` up to date `T`. No differentiability is used.
* `household_optimal`: with transversality `β^T d_T a_{T+1} → 0`, no plan with nonnegative holdings and convergent utility beats it.
* `planner_budget`: by concavity of `f`, every feasible planner plan consumes at most the budget at the prices `R(k_t)`, `w(k_t)` of a positive path `k` (also when the plan's capital is zero).
* `planner_is_equilibrium`: a positive path with Euler supergradients and transversality is the household's optimum at the prices it generates, and goods clear.
* `equilibrium_is_planner`: the same conditions make it optimal for the planner among all feasible plans.
* `equilibrium_is_optimum`: in Stage 1038's Class B such an equilibrium is Stage 1021's unique optimum, and it is non-stationary exactly when `g(K_0) ≠ K_0`.
* `planner_is_equilibrium_witness`: non-vacuity. The supergradient, Euler and transversality hypotheses hold jointly at concrete numbers. Numbers `α = 1 / 2`, `A = 2`, `δ = 1 / 2`, `β = 2 / 3`. Path `k t = 1`, consumption `3 / 2`, utility `u y = 4 y - y ^ 2`, supergradient `d t = 1`. The gross return is `3 / 2`, so the Euler equation holds. Transversality holds. Both utility sums equal `45 / 4`. The conclusion `U' ≤ U` and goods clearing follow from `planner_is_equilibrium`.
* `convex_utility_not_optimal_NEGATIVE` (NEGATIVE): at the witness prices, with every other `planner_is_equilibrium` hypothesis kept and the supergradient hypothesis dropped, convex utility `u y = y ^ 2` makes a deviating household plan strictly better (`57 / 8 > 27 / 4`). The supergradient inequality cannot be dropped.

**Built on.** Stage 1002 (`hcons`, `budget_resources`, `household_cons_eq`, its telescoping method), Stage 979 (`fK`, `fK_concave`), Stage 996 (`feasibleInf`, `valueInf`), Stage 1021 (`tendsto_partial`), Stage 1038 (`optimal_nonstationary`).


## Not claimed

That the Class B optimum has Euler supergradients (an envelope theorem at an interior optimum). This stays OPEN. The witness utility `4 y - y ^ 2` is unbounded below. It is not a Class B bounded utility. So the witness does not inhabit `equilibrium_is_optimum`, and joint satisfiability inside Class B is not claimed. Interiority of the optimum. The endogenous labour and share dynamics of Stages 1014-1021.
