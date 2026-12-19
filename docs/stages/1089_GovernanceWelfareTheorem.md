# Stage 1089: GovernanceWelfareTheorem (ownership, control, governance and welfare)

File: [`formal/GovernanceWelfareTheorem.lean`](../../formal/GovernanceWelfareTheorem.lean) (2 audited declarations; imports Mathlib, `ControlRights`, `UnilateralControl`, `Inheritance`, `GovernanceComparison`, `TaxRedistribution`, `CaptureConcentration`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `governance_welfare`: aligned control without private benefit, no unilateral control under a cap, convergence of shares under an estate levy, a payout floor, and a levy that keeps total income and shrinks gaps, in one statement.
* `capture_without_rules` (NEGATIVE): without a cap, a holder above the quota controls alone, and when `s * (-dV) < b` the controller's gain is positive (no `dV < 0` assumed; value destruction is not concluded).

**Built on.** Stages 1080-1088.

Status: **PARTIAL. The parts are joined by conjunction; deriving the rules as households' own choice, or ranking whole systems by welfare, is OPEN**.

## Not claimed

A welfare ranking of governance systems.
