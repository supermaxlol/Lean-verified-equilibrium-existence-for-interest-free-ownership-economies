# Stage 912: RestingEquality (unequal shares at rest come only from unequal patience)

Status: PROVED

File: [`formal/RestingEquality.lean`](../../formal/RestingEquality.lean) (6 audited declarations; imports Mathlib, `StationaryUniqueN`). This backfill edit was not compiled and no CI verdict for it is in evidence.

* `equal_simplex`, `equal_split_fixed`: with equal patience the equal split is at rest.
* `resting_equal_iff`: the resting distribution is the equal split exactly when all patience
  levels are equal.
* `strict_patience_order`: strictly more patient means a strictly larger resting share.

## Not claimed

Convergence under unequal patience; the no-borrowing version with several savers.

## Backfill witness and NEGATIVE

- `resting_equal_iff_witness` applies `resting_equal_iff` by name at `Fin 2`, `γ = 1`, `λ = 0`, equal patience and the equal split `fun _ => 1 / 2`: the equal-split and equal-patience conditions are equivalent.
- `resting_equal_iff_NEGATIVE` drops the single named hypothesis `hfix` (the distribution is at rest) in the same `γ = 1`, `λ = 0` model with unequal patience `![1, 1 / 2]`; `hγ`, `hl0`, `hl1`, `hβ`, `hs` still hold for the equal split. The equal-split side holds, the equal-patience side fails, so the equivalence fails off rest.
- No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
