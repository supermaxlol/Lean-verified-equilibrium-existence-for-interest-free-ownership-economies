# Stage 929: LabourIssuance (issuance weighted by labour)

Status: PROVED

File: [`formal/LabourIssuance.lean`](../../formal/LabourIssuance.lean) (6 audited declarations; imports Mathlib, `ConstrainedShares`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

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

## Backfill witness and NEGATIVE

- `labour_single_saver_witness` applies `labour_single_saver` by name at `I = Fin 2`, `γ = 1`, `λ = 1 / 2`, labour weights `3 / 4` and `1 / 4`, only household `0` saving (fraction `1 / 2`), equal starting shares, `t = 0`.
- `labour_single_saver_NEGATIVE` drops the single named hypothesis `hκ0` in the same model with both households saving `1 / 2`; household `1` holds `7 / 16` at date one, not the single-saver issuance value `1 / 16`, so the conclusion fails.
- Audited count 4 → 6, with qualified `#print axioms` lines for both new declarations. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
