# Stage 984: ManySaverMap (many savers: the ownership map is a positive linear map, rescaled)

File: [`formal/ManySaverMap.lean`](../../formal/ManySaverMap.lean) (9 audited declarations; imports Mathlib, `ManySaverReduce`). Not compiled in this backfill round; no CI verdict in evidence. Label: **PROVED** for the claims above.

There are `n` households. Household `i` saves the fixed fraction `κ_i`. New issuance grows the
share base by `γ`, and the part `1 - λ` of it is shared equally (Stage 909). The share map of
Stage 909 with fixed saving fractions is `stepK γ λ κ`. Write `M(s) = ∑ κ_j s_j` (the saving
mass), `a = 1 + λγ` and `c = (1 - λ)γ / n` as in Stage 967. Define the linear map

`lin(x)_i = a κ_i x_i + c ∑_j κ_j x_j`,

whose matrix is `mat_ij = a κ_i [i = j] + c κ_j`.

* `lin_eq_mulVec`: `lin x` is the matrix `mat` applied to `x`.
* `mat_pos`: if `κ_i > 0`, `γ > 0` and `0 ≤ λ < 1`, every entry of `mat` is positive.
* `lin_sum`: the entries of `lin x` add up to `(1 + γ) M(x)`.
* `step_lin`: if `M(s) > 0`, the share map is `lin s` divided by its total:
  `stepK s = lin s / ((1 + γ) M(s))`.
* `step_sum`: if `M(s) > 0`, the new shares add up to `1`. So the map is defined wherever the
  saving mass is positive and it preserves total ownership.
* `step_smul`: the map does not change when all holdings are scaled by the same `r > 0`.

So the `n`-household ownership transition is a positive matrix followed by rescaling to total
ownership one.

## Not claimed

Invariance of the simplex and the bridge to Stages 967 to 969 (Stage 985). Convergence (Stages
986 to 990).

## Builds on

Stage 967 (`ManySaverReduce`, imported) and Stage 909 (`ConstrainedShares`, the share map).

## Backfill audit

Witness: `mat_pos_witness` applies `mat_pos` by name at two households,
`γ = 1`, `λ = 0`, saving fractions `![5 / 8, 1 / 4]`, entry `(0, 1)`.
NEGATIVE: `mat_pos_NEGATIVE` drops the single named hypothesis `hl1`
(`λ < 1`) in the same model at `λ = 1`, where the equal-grant term
vanishes and the off-diagonal entry is `0`, so positivity fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
