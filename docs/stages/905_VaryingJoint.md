# Stage 905 — VaryingJoint (saving plus a changing issuance rule)

Status: PROVED

File: [`formal/VaryingJoint.lean`](../../formal/VaryingJoint.lean) (6 audited declarations; imports Mathlib, `EqualPatienceN`, `VaryingIssueConvergence`). Status: **not compiled in this backfill evidence; no CI verdict**.

Label check (backfill): the formal header carries no PROVED/PARTIAL/NEGATIVE label, so the note label **PROVED** above is retained unchanged and flagged as a header/note mismatch; it is not upgraded.

Stage 898 let `λ_k` change every date, but without saving. Stage 893 had saving with a fixed
`λ`. Here we combine them: the joint path with a changing rule.

* `jointPathV_simplex`: the path stays a share distribution.
* `equal_patience_plan`: with equal patience the joint path is exactly the Stage 898 path.
* `equal_patience_converges`: so with equal patience, any rule kept below `λ̄ < 1` reaches
  equal shares.
* `jointPathV_floor`: with any patience, each date's grant gives every household at least
  `(1 - λ_t)γ / n / (1 + γ)`.

## Not claimed

Convergence with unequal patience.

## Backfill witness and NEGATIVE

`equal_patience_converges_witness` applies `equal_patience_converges` by name at `Fin 2`, `γ = 1`, constant rule `lam = 1 / 2` with `hi = 1 / 2`, equal patience `c = 1`, initial shares `![1, 0]`. `equal_patience_converges_NEGATIVE` drops the single named hypothesis `hhi1` (`hi < 1`) in the same model with constant rule `lam = 1`, where shares never move and household `0` stays at `1`, not the equal share `1 / 2`. No existing statement was changed or weakened. Not compiled in this evidence; no CI verdict.
