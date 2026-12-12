# Stage 1045: ContingentOwnership (state-contingent ownership and risk sharing)

File: [`formal/ContingentOwnership.lean`](../../formal/ContingentOwnership.lean) (6 audited declarations; imports Mathlib, `StateContingentIssues`, `StateContingentCRRA`, `ConvexOrderRiskSharing`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Log households, common beliefs, weights `w i > 0`.

**Results.**

* `share_optimal`: in each state, the fixed split `w i / W` of output maximises weighted log utility.
* `risk_sharing_optimal`: constant ownership shares of output share risk optimally across states. No debt is needed.
* `shares_feasible`: the shares exhaust output.

**Built on.** Stage 453 (`contingent_log_453`), Stage 477 (`contingent_crra_453`), Stage 862 (`convex_order_862`).

Status: **PROVED**.

## Not claimed

Optimal sharing with different CRRA utilities or different beliefs.
