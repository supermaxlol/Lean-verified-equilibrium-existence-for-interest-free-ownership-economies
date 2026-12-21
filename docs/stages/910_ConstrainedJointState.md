# Stage 910: ConstrainedJointState (the joined no-borrowing state)

Status: PARTIAL

File: [`formal/ConstrainedJointState.lean`](../../formal/ConstrainedJointState.lean) (3 audited declarations; imports Mathlib, `StationaryHolder`, `ConstrainedShares`). This backfill edit was not compiled and no CI verdict for it is in evidence.

* `constrained_joint_state`: in one statement, Stage 908's optimal plans (the most patient
  household holds all capital, the others consume their grant) and the share path these choices
  produce (Stage 909): constant from date 1, with the saver's share above and every other share
  exactly at the floor.

This is the joint path with the borrowing limit imposed and saving derived from the households'
problems.

## Not claimed

Convergence from other starting wealth; ties at top patience; `R` and grants given.

## Backfill witness and NEGATIVE

- `constrained_joint_state_witness` applies `constrained_joint_state` by name at `Fin 2`, patience `![1 / 2, 1 / 4]`, `R = 2`, grants `fun _ => 1`, saver `0`, `K = 1`, `γ = 1`, `λ = 0`, equal starting shares: the share path is constant from date one and the saver's share is the stated issuance share.
- `constrained_joint_state_NEGATIVE` drops the single named hypothesis `hi0` (`0 < s0 i0`) in the same model with starting shares `![0, 1]`; `hs0` and every other hypothesis still hold. Both households hold only the floor at date one, so the stationary path conclusion fails.
- No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PARTIAL; the label is not upgraded. Not compiled in this evidence; no CI verdict.
