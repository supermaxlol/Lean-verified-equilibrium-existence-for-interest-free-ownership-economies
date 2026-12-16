# Stage 929: LabourIssuance (issuance weighted by labour)

Status: PROVED

File: [`formal/LabourIssuance.lean`](../../formal/LabourIssuance.lean) (4 audited declarations; imports Mathlib, `ConstrainedShares`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 909's issuance gives the fraction `λ` of new shares pro rata and the rest in equal parts.
Here the rest goes by labour supplied: household `i` gets the weight `ℓ_i`, with `ℓ_i ≥ 0` and
`Σ ℓ_i = 1`.

* `issueL_simplex`: the rule keeps shares on the simplex.
* `issueL_equal`: with `ℓ_i = 1 / n` it is Stage 909's rule.
* `labour_single_saver`: with one saver `i0`, the share path is stationary from date one, from
  any start in which `i0` holds a positive share.
* `labour_shares`: `i0` holds `((1 + λ γ) + (1 - λ) γ ℓ_{i0}) / (1 + γ)` and every other household
  holds `(1 - λ) γ ℓ_i / (1 + γ)`.

So the floor that issuance gives non-savers becomes proportional to the labour they supply.
Wages and issuance stay separate mechanisms: wages pay for labour out of output (Stage 921),
while issuance allocates new ownership claims. Labour enters issuance here only as a weight.
A household that supplies no labour and does not save holds nothing at rest.

## Not claimed

Which weights an economy should choose, and labour supply chosen by
households.
