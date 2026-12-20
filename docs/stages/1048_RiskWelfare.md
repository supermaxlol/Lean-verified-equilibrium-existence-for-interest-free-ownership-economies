# Stage 1048: RiskWelfare (welfare under idiosyncratic and correlated shocks)

File: [`formal/RiskWelfare.lean`](../../formal/RiskWelfare.lean) (9 audited declarations; imports Mathlib, `ExpectedWelfare`, `DiscountedWelfare`, `CorrelatedCRRA`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Allocations that exhaust output in every state.

**Results.**

* `aggregate_risk_uninsurable` (NEGATIVE): if output differs between states, someone's consumption differs, under any allocation.
* `idiosyncratic_pooled`: with constant output the equal split removes all risk.
* `pooling_gain`: removing a household's risk at the same mean weakly raises its expected concave welfare.

* `pooling_expected_composition`: `pooling_gain` composed with Stage 450's `expected_bound_450`, applied in the proof (not merely cited); `pooling_expected_composition_witness` applies it at `u = id`, `π = ![1/2, 1/2]`, `c = ![0, 2]`; `pooling_gain_NEGATIVE` drops concavity (`u x = x^2`) and pooling fails. `discounted_bound_451` and `price_cov_598` remain aliases not used in proofs.

**Built on.** Stage 450 (`expected_bound_450`), Stage 451 (`discounted_bound_451`), Stage 598 (`price_cov_598`).

Status: **PROVED**.

## Not claimed

Welfare rankings of ownership rules in the dynamic stochastic economy.
