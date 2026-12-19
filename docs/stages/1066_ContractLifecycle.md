# Stage 1066: ContractLifecycle (Contract lifecycle)

File: [`formal/ContractLifecycle.lean`](../../formal/ContractLifecycle.lean) (8 audited declarations; imports Mathlib, `EscrowDispatcher`, `EscPrimitives`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

A live contract is amended, transferred, expires, is terminated or is settled.

**Results.**

* `step_from_active`: only an active contract changes.
* `terminal_absorbing`, `run_terminal`: expired, terminated and settled contracts stay so.
* `step_payer`, `terms_change_consent`: the payer never changes; terms change only with the payee's consent, by amendment or by transfer of the payee.
* `transfer_amount`, `step_version`: transfer keeps amount and trigger; the version never falls, and only amendment raises it (by one).

**Built on.** The escrow dispatcher (`escrow_guarded_step`).

Status: **PROVED**.

## Not claimed

That a contract ever reaches a terminal state.
