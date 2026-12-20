# Stage 1066: ContractLifecycle (Contract lifecycle)

File: [`formal/ContractLifecycle.lean`](../../formal/ContractLifecycle.lean) (11 audited declarations; imports Mathlib, `EscrowDispatcher`, `EscPrimitives`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

A live contract is amended, transferred, expires, is terminated or is settled.

**Results.**

* `step_from_active`: only an active contract changes.
* `terminal_absorbing`, `run_terminal`: expired, terminated and settled contracts stay so.
* `step_payer`, `terms_change_consent`: the payer never changes; terms change only with the payee's consent, by amendment or by transfer of the payee.
* `transfer_amount`, `step_version`: transfer keeps amount and trigger; the version never falls, and only amendment raises it (by one).

**Built on.** The escrow dispatcher (`escrow_guarded_step`).

* `step_payer_escrow_composition` (fix-brief alias round, PARTIAL integration): `step_payer` composed with the escrow dispatcher's `guarded_step` (`escrow_guarded_step`), applied in the proof. The witness settles the active contract `0 → 1` of amount `7` beside a guarded escrow tick; the NEGATIVE drops the named hypothesis `h` (a lifecycle `Step`): payer `1` is not reached from payer `0`, although the tick guard still holds. No other alias exists in this module.

Status: **PROVED**.

## Not claimed

That a contract ever reaches a terminal state.
