# Stage 905 — VaryingJoint (saving plus a changing issuance rule)

Status: PROVED

File: [`formal/VaryingJoint.lean`](../../formal/VaryingJoint.lean) (4 audited declarations; imports Mathlib, `EqualPatienceN`, `VaryingIssueConvergence`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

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
