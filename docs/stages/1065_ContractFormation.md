# Stage 1065: ContractFormation (Contract formation)

File: [`formal/ContractFormation.lean`](../../formal/ContractFormation.lean) (7 audited declarations; imports Mathlib, `EscrowDispatcher`, `EscPrimitives`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

A contract forms when an offer is accepted by its counterparty with matching terms.

**Results.**

* `forms_both_consent`: a formed contract has the consent of both parties.
* `no_self_acceptance`, `third_party_no_form`, `mismatch_no_form`: no one contracts with themselves, a third party cannot accept, and changed terms do not form.
* `forms_enforceable`: formed contracts have distinct parties and a positive amount; `forms_example` gives one.

**Built on.** The escrow dispatcher (`escrow_consent`).

Status: **PROVED**.

## Not claimed

That consent is informed or free of fraud (deferred to Programme 2).
