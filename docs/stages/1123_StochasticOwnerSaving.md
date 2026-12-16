# Stage 1123: StochasticOwnerSaving (owners' saving under shocks with partial depreciation)

File: [`formal/StochasticOwnerSaving.lean`](../../formal/StochasticOwnerSaving.lean) (7 audited declarations; imports `StochasticProduction`, `OwnerTransition`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Owners living on returns. Workers do not save. This is not an owner worker equilibrium with partial depreciation.

**Results.**

* `owner_path_eq_policy`: when capital follows the owners' rule `k_{t+1} = β W_t`, with `W = (1 - δ) k + α Y`, owners' wealth along any shock history equals Stage 1116's optimal wealth path at that history's realised returns.
* `owner_pathwise_optimal`: along every history, no plan feasible at that history's returns gains more than `β^n / (1 - β)` over the owners' rule by date `n`. The rule uses only the past, so it is optimal under any law of the shocks.
* `expected_gain`: for any probability weights on finitely many histories, with a feasible plan on each, the weighted gain is at most `β^n / (1 - β)`.
* `owner_euler`: under any Markov kernel the owners' Euler equation holds with equality at every state, `β E[R' c / c'] = 1`.
* `saving_share`: investment is `α β Y - (1 - β)(1 - δ) k`, so the saving share is `α β - (1 - β)(1 - δ) k / Y` state by state, and `α β` when `δ = 1` (Stage 1108).
* `resources`: owners' consumption plus wages plus next capital equals output plus undepreciated capital.
* `nonstochastic_kernel_euler_NEGATIVE` (NEGATIVE): with every other `owner_euler` hypothesis kept, weights that sum to two make the Euler expression equal two, not one. The kernel must be stochastic.

**Built on.** Stage 1116 (`Plan`, `polW`, `polC`, `D`, `gain_bound`), Stage 1117 (the same formula without shocks), Stage 1108 (`StochasticProduction`), Stage 1040 (`Stochastic`, `expect`, `expect_const`), Stage 966 (`output`).


## Not claimed

The planner's problem with `δ < 1` under shocks. Whether this owner and worker equilibrium is efficient. Saving by workers. A stationary law for capital, which takes a continuum of values.
