# Stage 913: GrowingGrantHandToMouth (consuming growing grants)

Status: PROVED

File: [`formal/GrowingGrantHandToMouth.lean`](../../formal/GrowingGrantHandToMouth.lean) (7 audited declarations; imports Mathlib, `ConstrainedEuler`). This backfill edit was not compiled and no CI verdict for it is in evidence.

Grants `g_t = y (1 + γ)^t`.

* `growing_grant_hand_to_mouth`: under no borrowing, if `β R ≤ 1 + γ`, consuming each grant is
  optimal at every horizon.
* `growing_grant_value`: its value is `Σ β^t (log y + t log (1 + γ))`.
* `growth_widens_hand_to_mouth`: faster grant growth keeps every hand-to-mouth household
  hand-to-mouth.

## Not claimed

That grants grow at exactly `γ` in the issuance economy; the case `β R > 1 + γ`.

## Backfill witness and NEGATIVE

- `growing_grant_hand_to_mouth_witness` applies `growing_grant_hand_to_mouth` by name at `β = 1 / 2`, `R = 2`, `y = 1`, `γ = 1`, plan `fun _ => 0`, horizon `T = 1`.
- `growing_grant_hand_to_mouth_NEGATIVE` drops the single named hypothesis `hβR` (`β * R ≤ 1 + γ`) in the same model with `R = 8` (`β * R = 4 > 2`); `hβ`, `hy`, `hγ` still hold and the saving plan `a 0 = 1 / 4`, `a t = 0` for `t ≥ 1` satisfies `ha`/`hca`. At `T = 1` it consumes `3 / 4` then `4` and beats consuming the grants.
- No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
