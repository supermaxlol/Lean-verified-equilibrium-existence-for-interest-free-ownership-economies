# Stage 1065: ContractFormation (Contract formation)

File: [`formal/ContractFormation.lean`](../../formal/ContractFormation.lean) (10 audited declarations; imports Mathlib, `EscrowDispatcher`, `EscPrimitives`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

A contract forms when an offer is accepted by its counterparty with matching terms.

**Results.**

* `forms_both_consent`: a formed contract has the consent of both parties.
* `no_self_acceptance`, `third_party_no_form`, `mismatch_no_form`: no one contracts with themselves, a third party cannot accept, and changed terms do not form.
* `forms_enforceable`: formed contracts have distinct parties and a positive amount; `forms_example` gives one.

**Built on.** The escrow dispatcher (`escrow_consent`).

* `forms_escrow_composition` (fix-brief alias round, PARTIAL integration): `forms_both_consent` composed with the escrow dispatcher's `accepted_sound` (`escrow_consent`), applied in the proof. `forms_escrow_composition_witness` applies it to the contract `0 → 1` of amount `7` and an accepted escrow clock tick; `forms_escrow_composition_NEGATIVE` drops the named hypothesis `hf` (`Forms`): the payer accepting their own offer gives neither consent pattern, although the tick is still accepted. No other alias exists in this module.

Status: **PROVED**.

## Not claimed

That consent is informed or free of fraud (deferred to Programme 2).
