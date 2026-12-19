# Stage 1069: EscTransition (The ESC transition theorem)

File: [`formal/EscTransition.lean`](../../formal/EscTransition.lean) (8 audited declarations; imports Mathlib, `EventHistory`, `EvidenceAdmission`, `RightsObligations`, `ContractFormation`, `ContractLifecycle`, `FinancingClaims`, `DisputeFinality`). Status: **PROVED for the ESC chain. PARTIAL for the roadmap goal.** The witness batch below awaits the coordinator compile. No new compile verdict is claimed here.

The chain put together: every payment of a formed contract traces to one recorded event of the trigger kind, admitted on evidence, final and not reversed, with the contract's parties and amount, and both parties' consent.

**Results.**

* `esc_transition`: the theorem above.
* `total_mono`, `paid_le_final`: payable totals grow with recognition, and paid is at most final, which is at most recognised.
* `payment_claims`: payments become claims with the same total.
* `recognition_not_truth` (NEGATIVE, scope): any recorded event that an on-time quorum of `k` authorised attesters approves is admitted. The theorem shows admission depends only on the record and the votes. It does not model a false event or a dishonest attester, so it says the chain is about recorded evidence, not truth.

**Built on.** Stages 428 and 409 (`gated_interface_428`) and Stages 1060-1068.

Status: **PROVED for the ESC chain. PARTIAL for the roadmap goal.** Stages 1100-1105 link the chain to the productive network economy of Stage 1079. Stage 1105 (`settlement_finances_issuance`) links settlement to Stage 1024 issuance, assuming the settled amount matches investment.

* `esc_transition_witness`: one event is recognised, finalised and paid.
  The state is reachable by those three steps. The payment of 7 from party 0
  to party 1 is in `triggered` at that state. The full conclusion of
  `esc_transition` holds.
* `esc_transition_NEGATIVE_hs`: the same history, contract and payment.
  The record lists the event as paid with nothing final. That record is not
  reachable. The conclusion fails there. Reachability cannot be dropped.

## Not claimed

That recognised events are true. No false event is modelled. No dishonest
attester is modelled. The link to Stage 1024's prices and quantities stays
PARTIAL and OPEN here.
