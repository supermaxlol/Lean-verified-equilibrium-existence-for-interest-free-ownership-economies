# Stage 1069: EscTransition (The ESC transition theorem)

File: [`formal/EscTransition.lean`](../../formal/EscTransition.lean) (6 audited declarations; imports Mathlib, `EventHistory`, `EvidenceAdmission`, `RightsObligations`, `ContractFormation`, `ContractLifecycle`, `FinancingClaims`, `DisputeFinality`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

The chain put together: every payment of a formed contract traces to one recorded event of the trigger kind, admitted on evidence, final and not reversed, with the contract's parties and amount, and both parties' consent.

**Results.**

* `esc_transition`: the theorem above.
* `total_mono`, `paid_le_final`: payable totals grow with recognition, and paid is at most final, which is at most recognised.
* `payment_claims`: payments become claims with the same total.
* `recognition_not_truth` (NEGATIVE, scope): any recorded event that an on-time quorum of `k` authorised attesters approves is admitted. The theorem shows admission depends only on the record and the votes. It does not model a false event or a dishonest attester, so it says the chain is about recorded evidence, not truth.

**Built on.** Stages 428 and 409 (`gated_interface_428`) and Stages 1060-1068.

Status: **PROVED for the ESC chain. PARTIAL for the roadmap goal.** Stages 1100-1105 link the chain to the productive network economy of Stage 1079. Stage 1105 (`settlement_finances_issuance`) links settlement to Stage 1024 issuance, assuming the settled amount matches investment.

## Not claimed

That recognised events are true. The link to Stage 1024's prices and quantities.
