# Stage 909: ConstrainedShares (the share path under no-borrowing saving)

Status: PROVED

File: [`formal/ConstrainedShares.lean`](../../formal/ConstrainedShares.lean) (16 audited declarations; imports Mathlib, `VotedOwnership`, `GrantSaving`). This backfill edit was not compiled and no CI verdict for it is in evidence.

Shares move by saving fractions `κ_t` (which may be zero) and then by issuance.

* `unconstrained_is_special`: with `κ = β` every date, this is Stage 885's joint path.
* `pathK_simplex`, `pathK_nonneg`: shares stay a distribution while some household saves.
* `floor_any_saving`: every share is at least the floor `(1 - λ) γ / n / (1 + γ)` from date 1,
  whatever the saving.
* `hand_to_mouth_exact`: a household that saves nothing holds exactly the floor next date.
* `single_saver_path`, `single_saver_stationary`: with one saver the share path is constant from
  date 1.
* `saver_share`, `other_share`: the saver holds `((1 + λγ) + (1 - λ)γ/n) / (1 + γ)`; every other
  household holds the floor.

## Not claimed

Several savers with different saving fractions.

## Witness and NEGATIVE (already in file, checked in backfill)

- `witness_floor_any_saving` applies `floor_any_saving` by name at two households, `γ = 1`, `λ = 0`, saving fractions `![1, 0]`, equal starting shares: household 1 holds at least the floor `1 / 4` after one date.
- `floor_any_saving_NEGATIVE` drops the named hypothesis `hκ` (saving fractions nonnegative) in the same model with `κ = ![-2, 1]`: household 1 holds `-1 / 4`, below the floor. No new declaration was added in this backfill; only this note's count and label flag were corrected.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
