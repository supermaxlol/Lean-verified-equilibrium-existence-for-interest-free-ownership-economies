# Stage 934: LabourAlignment (ownership follows labour income)

Status: PROVED

File: [`formal/LabourAlignment.lean`](../../formal/LabourAlignment.lean) (5 audited declarations; imports Mathlib, `LabourIssuance`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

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

## Backfill witness and NEGATIVE

- `floor_is_income_share_witness` applies `floor_is_income_share` by name at `I = Fin 2`, `γ = 1`, `λ = 1 / 2`, `w = 2`, equal labour weights `ℓ = fun _ => 1 / 2`, saver `i0 = 0`, household `i = 1`.
- `floor_is_income_share_NEGATIVE` drops the single named hypothesis `hsum` in the same model with labour weights `ℓ = fun _ => 1 / 4` (so `∑ j, ℓ j = 1 / 2 ≠ 1`); household `1` holds `1 / 16`, not the `1 / 8` of the income-share formula, so the conclusion fails.
- Audited count 3 → 5, with qualified `#print axioms` lines for both new declarations. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
