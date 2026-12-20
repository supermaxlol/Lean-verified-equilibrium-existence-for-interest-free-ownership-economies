# Stage 918: ConstraintLowersShares (the borrowing limit lowers impatient shares to the floor)

Status: PROVED

File: [`formal/ConstraintLowersShares.lean`](../../formal/ConstraintLowersShares.lean) (4 audited declarations; imports Mathlib, `StationaryUniqueN`, `ConstrainedShares`). This backfill edit was not compiled and no CI verdict for it is in evidence.

* `unconstrained_above_floor`: every unconstrained resting share (Stage 911) is strictly above
  the floor `(1 - λ) γ / n / (1 + γ)`.
* `constraint_lowers_shares`: each non-saver's no-borrowing share (the floor, Stage 909) is
  strictly below its unconstrained resting share.

## Not claimed

The size of the gap in closed form; the many-saver constrained case.

## Backfill witness and NEGATIVE

- `constraint_lowers_shares_witness` applies `constraint_lowers_shares` by name at two households (`Fin 2`), `γ = 1`, `λ = 0`, equal patience `fun _ => 1 / 2`, resting shares `![1 / 2, 1 / 2]`, saver `i0 = 0`, non-saver `i = 1`.
- `constraint_lowers_shares_NEGATIVE` drops the single named hypothesis `hl0` (`0 ≤ lam`) in the same model with `λ = -1`; `hγ`, `hl1`, `hβ`, `hs`, `hfix`, `hi` still hold, but the floor rises to `1 / 2`, exactly the resting share, so the strict lowering fails.
- No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
