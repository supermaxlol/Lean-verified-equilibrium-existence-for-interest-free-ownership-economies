# Stage 1105: InstitutionalFinance (end-to-end institutional-finance theorem)

File: [`formal/InstitutionalFinance.lean`](../../formal/InstitutionalFinance.lean) (2 audited declarations; imports `EventsToStates`, `ContractsToProduction`, `DynamicSettlement`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `institutional_finance`: under honesty of the evidence system, productivity of the network, and investment of the settled amount `F`, every recognised and paid event happened; paid is at most final, at most recognised; settlement never falls and no reversed event is paid; traded claims keep total `F`; units issued at value are worth `F`; capacity converges to `F / δ`; the network has one gross output for `c0 + F b`, and the value of demand is owners' residual plus wages, with no interest.
* `recognition_not_truth_1069` (NEGATIVE): drop the honesty bound and the economy can pay on an event that did not happen.

**Built on.** Stages 1100-1104, and through them 1062, 1064, 1067, 1068, 1069, 1073, 1079, 1088.

Status: **PARTIAL**.

## Not claimed

Three gaps. The settled amount is a given investment stream, not household choice (targets 1106 and 1107). The economy is the Stage 1079 network economy, not the Stage 1024 economy: importing Stage 1028 beside this chain fails on a name clash between `ArrowDebreuGeneral` and `MaximumTheorem`. Disputes need not end.
