# Stage 915: SpendDownOne (spending down wealth above the grant)

Status: PARTIAL

File: [`formal/SpendDownOne.lean`](../../formal/SpendDownOne.lean) (7 audited declarations; imports Mathlib, `ConstrainedEuler`). This backfill edit was not compiled and no CI verdict for it is in evidence.

The plan saves `s` at date 0 and nothing after: consumption `W0 - s`, then `R s + y`, then `y`.

* `plan_cons_zero`, `plan_cons_one`, `plan_cons_late`: its consumption path.
* `spend_down_optimal`: with the date-0 Euler equation, `β R (R s + y) ≤ y` and `β R ≤ 1`, the plan
  beats every no-borrowing plan at every horizon.
* `explicit_saving`: `s = (β R W0 - y) / (R (1 + β))` solves the date-0 Euler equation.

## Not claimed

Plans that save for two or more dates (larger starting wealth).

## Backfill witness and NEGATIVE

- `spend_down_optimal_witness` applies `spend_down_optimal` by name at `β = 1 / 2`, `R = 1`, `W0 = 5`, `y = 1`, `s = 1`, plan `fun _ => 0`, horizon `T = 0`.
- `spend_down_optimal_NEGATIVE` drops the single named hypothesis `heu0` (the date-0 Euler equation) in the same model with `W0 = 2`; `hβ`, `hβR`, `hs`, `hy`, `hc0`, `hc1`, `heu1` still hold and the consume-everything plan satisfies `ha`/`hca`. At `T = 0` it consumes `2` then `1` and beats the spend-down plan consuming `1` then `2`.
- No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PARTIAL; the label is not upgraded. Not compiled in this evidence; no CI verdict.
