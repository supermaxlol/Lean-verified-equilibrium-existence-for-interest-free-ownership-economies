# Stage 1119: ConcaveDecentral (decentralising the optimum with any concave utility)

File: [`formal/ConcaveDecentral.lean`](../../formal/ConcaveDecentral.lean) (7 audited declarations; imports `RamseyDecentral`, `NonStationaryEquilibrium`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Euler supergradient existence and interiority remain OPEN.

**Results.**

* `tele_eq`, `gain_tele`: at any prices `R_t, w_t`, with supergradients `d_t ≥ 0` of `u` at the plan's consumption meeting the Euler equation `d_t = β R_{t+1} d_{t+1}`, any other plan whose consumption is within its budget gains at most `β^T d_T (a_{T+1} - a'_{T+1})` up to date `T`. No differentiability is used.
* `household_optimal`: with transversality `β^T d_T a_{T+1} → 0`, no plan with nonnegative holdings and convergent utility beats it.
* `planner_budget`: by concavity of `f`, every feasible planner plan consumes at most the budget at the prices `R(k_t)`, `w(k_t)` of a positive path `k` (also when the plan's capital is zero).
* `planner_is_equilibrium`: a positive path with Euler supergradients and transversality is the household's optimum at the prices it generates, and goods clear.
* `equilibrium_is_planner`: the same conditions make it optimal for the planner among all feasible plans.
* `equilibrium_is_optimum`: in Stage 1038's Class B such an equilibrium is Stage 1021's unique optimum, and it is non-stationary exactly when `g(K_0) ≠ K_0`.

**Built on.** Stage 1002 (`hcons`, `budget_resources`, `household_cons_eq`, its telescoping method), Stage 979 (`fK`, `fK_concave`), Stage 996 (`feasibleInf`, `valueInf`), Stage 1021 (`tendsto_partial`), Stage 1038 (`optimal_nonstationary`).


## Not claimed

That the Class B optimum has Euler supergradients (an envelope theorem at an interior optimum). Interiority of the optimum. The endogenous labour and share dynamics of Stages 1014-1021.
