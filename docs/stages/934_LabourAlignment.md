# Stage 934: LabourAlignment (ownership follows labour income)

Status: PROVED

File: [`formal/LabourAlignment.lean`](../../formal/LabourAlignment.lean) (3 audited declarations; imports Mathlib, `LabourIssuance`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Combine Stage 925 (household `i` earns `ℓ_i w`) with Stage 929 (issuance weighted by `ℓ`). In the
single-saver state:

* `floor_is_income_share`: each non-saver's ownership share is the fixed fraction
  `(1 - λ) γ / (1 + γ)` of its share of total wage income.
* `aligned`: for any two non-savers, ownership shares stand in the same ratio as wage incomes.
* `no_labour_no_floor`: a non-saver that supplies no labour holds nothing.

So with labour-weighted issuance, ownership among those who do not save tracks what they earn
from production, not a headcount. The wage itself is unchanged by issuance: wages pay labour,
issuance allocates ownership, and only the weight is shared.

## Not claimed

Labour supply chosen by households.
