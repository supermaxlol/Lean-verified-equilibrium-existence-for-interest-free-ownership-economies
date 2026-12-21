# Stage 1048: RiskWelfare (welfare under idiosyncratic and correlated shocks)

File: [`formal/RiskWelfare.lean`](../../formal/RiskWelfare.lean) (9 audited declarations; imports Mathlib, `ExpectedWelfare`, `DiscountedWelfare`, `CorrelatedCRRA`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

Allocations that exhaust output in every state.

**Results.**

* `aggregate_risk_uninsurable` (NEGATIVE): if output differs between states, someone's consumption differs, under any allocation.
* `idiosyncratic_pooled`: with constant output the equal split removes all risk.
* `pooling_gain`: removing a household's risk at the same mean weakly raises its expected concave welfare.

* `pooling_expected_composition`: `pooling_gain` composed with Stage 450's `expected_bound_450`, applied in the proof (not merely cited); `pooling_expected_composition_witness` applies it at `u = id`, `π = ![1/2, 1/2]`, `c = ![0, 2]`; `pooling_gain_NEGATIVE` drops concavity (`u x = x^2`) and pooling fails. `discounted_bound_451` and `price_cov_598` remain aliases not used in proofs.

**Built on.** Stage 450 (`expected_bound_450`), Stage 451 (`discounted_bound_451`), Stage 598 (`price_cov_598`).

Status: the formal header states no PROVED/PARTIAL label (welfare rankings across
ownership rules in the dynamic stochastic economy not claimed). Label mismatch flagged:
this note previously said **PROVED**, which has no counterpart in the formal header; no
label is upgraded or asserted beyond the header. Witness and NEGATIVE were already
in-file (`pooling_expected_composition_witness`, `pooling_gain_NEGATIVE`), so this round
changed only this note (label alignment; count verified 9).

## Not claimed

Welfare rankings of ownership rules in the dynamic stochastic economy.
