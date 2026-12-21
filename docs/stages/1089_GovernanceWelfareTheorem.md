# Stage 1089: GovernanceWelfareTheorem (ownership, control, governance and welfare)

File: [`formal/GovernanceWelfareTheorem.lean`](../../formal/GovernanceWelfareTheorem.lean) (4 audited declarations; imports Mathlib, `ControlRights`, `UnilateralControl`, `Inheritance`, `GovernanceComparison`, `TaxRedistribution`, `CaptureConcentration`). Not compiled in this backfill round; no CI verdict in evidence.

**Results.**

* `governance_welfare`: aligned control without private benefit, no unilateral control under a cap, convergence of shares under an estate levy, a payout floor, and a levy that keeps total income and shrinks gaps, in one statement.
* `capture_without_rules` (NEGATIVE): without a cap, a holder above the quota controls alone, and when `s * (-dV) < b` the controller's gain is positive (no `dV < 0` assumed; value destruction is not concluded).
* `witness_governance_welfare`: witness applying `governance_welfare` by name on `Fin 2` at `s = dV = 1`, weights constantly `1`, `q = κ = 0`, `τ = 1 / 2`, `N = 2`, `x0 = 0`, `μ = 1 / 2`, `T = 10`, shares constantly `1 / 2`, `τ' = 1 / 2`, incomes `![0, 10]`, with every hypothesis checked; `governance_welfare_NEGATIVE` drops the single named hypothesis `hx` (shares sum to one) with shares constantly `1` in the same model, and the mix pays `15`, not `10`.

**Built on.** Stages 1080-1088.

Status: **PARTIAL. The parts are joined by conjunction; deriving the rules as households' own choice, or ranking whole systems by welfare, is OPEN**.

## Not claimed

A welfare ranking of governance systems.
