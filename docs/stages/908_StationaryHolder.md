# Stage 908: StationaryHolder (who holds capital in the no-borrowing stationary state)

Status: PARTIAL

File: [`formal/StationaryHolder.lean`](../../formal/StationaryHolder.lean) (6 audited declarations; imports Mathlib, `ConstrainedEuler`). Status: **not compiled in this backfill evidence; no CI verdict**.

Label check (backfill): the formal header carries no PROVED/PARTIAL/NEGATIVE label, so the note label **PARTIAL** above is retained unchanged and flagged as a header/note mismatch; it is not upgraded.

* `holder_cons`: holding capital `K` forever gives consumption `(R - 1) K + y`.
* `patient_holder_optimal`: when `β R = 1`, holding `K` forever is optimal over the infinite horizon.
* `stationary_forces_rate`: a household that holds positive capital at a stationary point must
  have `β R = 1`.
* `stationary_ownership`: with one most patient household (`β_{i0} R = 1`) and all others
  `β_i R ≤ 1`, capital clears with the most patient household holding all of it, and every other
  household's best plan is to consume its grant.

## Not claimed

Ties at top patience; convergence from other starting wealth; `R` and the grants are given here (Stage 917 sets `R` from production).

## Backfill witness and NEGATIVE

`stationary_ownership_witness` applies `stationary_ownership` by name at `Fin 2`, patience `![1 / 2, 1 / 4]`, `R = 2`, grants `![1, 1]`, `i0 = 0`, `K = 1`. `stationary_ownership_NEGATIVE` drops the single named hypothesis `hle` (`∀ i, β i * R ≤ 1`) in the same model with household `1`'s patience raised to `2`, where saving `1 / 2` at date `0` beats consuming its grant (utility `log 2 > 0` to date `1`). No existing statement was changed or weakened. Not compiled in this evidence; no CI verdict.
