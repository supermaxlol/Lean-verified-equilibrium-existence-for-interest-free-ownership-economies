# Stage 1102: StatesToRights (recognised states to consistent rights and obligations)

File: [`formal/StatesToRights.lean`](../../formal/StatesToRights.lean) (7 audited declarations; imports `EventEconomy`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PROVED**. Rights and obligation consistency only. Money settlement is not proved here.

**Results.**

* `init_owes_nothing`: at the initial state no one is owed anything.
* `paid_sourced`: every paid obligation comes from a contract in the book and a recorded event of its trigger kind that is final and not reversed.
* `rights_balance`: total duties equal total rights, summed over parties.
* `step_paid`, `run_paid`, `settled_mono`: no step removes a payment, so the amount settled never falls along a run.
* `settled_falls_without_run_NEGATIVE` (NEGATIVE): without a run between the states, the settled amount can fall.

**Built on.** Stage 1064 (`book_source`, `duty_eq_right`, `no_recognition_no_duty`), Stage 1068 (`paid_final`), Stage 1100 (`payable_mono`).


## Not claimed

That obligations are met in money. Settlement is Stage 1104.
