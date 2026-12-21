# Stage 1108: StochasticProduction (a stochastic economy with production and saving)

File: [`formal/StochasticProduction.lean`](../../formal/StochasticProduction.lean) (14 audited declarations; imports `StochasticEconomy`, `EnterpriseInvest`, `LabourConverge`, `CRRAValueIteration`). Not compiled in this backfill round; no CI verdict in evidence. Label **PARTIAL** aligned to the formal header; no mismatch, no upgrade.

Status: **PARTIAL**. Log utility and full depreciation in this stage. Euler pinning and transversality are stated. Owner worker equilibrium with partial depreciation is OPEN. Worker optimality with partial depreciation is OPEN. The planner problem with partial depreciation is OPEN.

**Results.**

* `euler_rhs`: whatever the Markov kernel, the expected marginal return over next consumption is `α / ((1 - s) k')`.
* `euler_iff`: households' stochastic Euler equation `1 / c = β E[r' / c']` holds in every state exactly when the saving share is `s = α β`.
* `sstar_full`: `α β` is Stage 1009's `s*` at `δ = 1`. Household choice pins the saving share under shocks too, and the kernel does not move it.
* `path_pos`, `log_linear`: along any shock history capital stays positive and `log k_{t+1} = log s + log Z + α log k_t`.
* `band_invariant`, `path_band`: with productivity between `Zlo` and `Zhi`, the band `[(s Zlo)^{1/(1-α)}, (s Zhi)^{1/(1-α)}]` is invariant.
* `transversality`: `β^t k_{t+1} / c_t → 0` along every history.
* `income_exhausts`, `resources`, `investment_financed`: rent plus wage is output in every state, consumption plus investment is output, and investment is the saved share of output, matched by the investment identity.

* `euler_without_kernel_NEGATIVE` (NEGATIVE): without a stochastic kernel, `s = α β` need not satisfy the Euler equation.
* `witness_euler_iff`: witness applying `euler_iff` by name at one state with the identity kernel, `Z = 1`, `α = β = 1 / 2`, `s = 1 / 4 = α β`, `k = 1`, where the Euler equation holds; the paired NEGATIVE is the existing `euler_without_kernel_NEGATIVE`, dropping the single named hypothesis `hP` in the same numerical model.

**Built on.** Stage 1040 (`Stochastic`, `expect`, `expect_const`), Stage 1005 (`output`, `rent`, `wage`), Stage 1012 (`rent_mul`, `wage_mul`, `invest`), Stage 1009 (`sstar`), Stage 768 (`root_pow`).


## Not claimed

Optimality against every history-dependent plan: only the Euler equation and transversality are shown. Partial depreciation `δ < 1`, which has no closed form. Other CRRA levels. A stationary law for capital, which takes a continuum of values.

Update (Stage 1118): saving `α β` is now shown optimal against every history-dependent plan that meets transversality, with the value `α / (1 - α β) · log k + B s`.

Update (Stage 1123): with partial depreciation, the owner and worker economy has an explicit equilibrium under shocks. Owners' rule is optimal along every history, and the saving share is `α β - (1 - β)(1 - δ) k / Y` state by state (`StochasticOwnerSaving`). The planner with `δ < 1` stays OPEN.

Update (Stage 1132): Stage 1132 (StochasticOwnerWorkerGE) adds workers to this economy. Along every history the worker's Euler condition holds state by state and every household is optimal.
