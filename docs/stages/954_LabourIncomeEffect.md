# Stage 954: LabourIncomeEffect (who works less: the corner and the income effect)

Status: PROVED

File: [`formal/LabourIncomeEffect.lean`](../../formal/LabourIncomeEffect.lean) (4 audited declarations; imports Mathlib, `LabourChoice`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Continuing Stage 953.

* `corner`: if non-labour income is large, `w ≤ φ m` with `m > 0`, then not working is optimal:
  `u(ℓ) ≤ u(0)` for every `ℓ ∈ [0, 1)`.
* `no_income`: with no non-labour income, labour is `1 / (1 + φ)`, whatever the wage.
* `income_effect`: more non-labour income means less labour, `m₁ ≤ m₂ ⇒ ℓ*(m₂) ≤ ℓ*(m₁)`.
* `holder_works_less`: a household with positive capital income works strictly less than one
  without, at the same wage and taste for leisure.

So once labour is chosen, ownership feeds back into labour supply: capital holders work less.
Labour weights then depend on the ownership distribution.

## Not claimed

The joint fixed point of labour choice, wages, saving and ownership. That is open.
