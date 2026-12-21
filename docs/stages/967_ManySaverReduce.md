# Stage 967: ManySaverReduce (many savers: the stationary split reduces to one number)

Status: PROVED

File: [`formal/ManySaverReduce.lean`](../../formal/ManySaverReduce.lean) (7 audited declarations; imports Mathlib, `ConstrainedShares`). Not compiled in this backfill round; no CI verdict in evidence.

There are `n` households. Household `i` saves the fixed fraction `κ_i > 0`. New issuance grows the
share base by `γ > 0`, and the part `1 - λ > 0` of it is shared equally (Stage 909). Write
`a = 1 + λγ`, `b = 1 + γ`, `c = (1 - λ)γ / n`, and for a number `M > 0`

  `den_i(M) = b - a κ_i / M`,  `share_i(M) = c / den_i(M)`,  `F(M) = ∑ share_i(M)`.

* `mass_pos`: on the simplex, the saving mass `M = ∑ κ_j s_j` is positive.
* `fixed_form`: at a stationary split `s`, with `M = ∑ κ_j s_j`, every `den_i(M)` is positive and
  `s_i = share_i(M)`.
* `of_form`: conversely, if `M > 0`, every `den_i(M) > 0` and `F(M) = 1`, then `share(M)` is on the
  simplex, has saving mass `M`, and is a stationary split.

So finding the stationary split of `n` savers comes down to solving `F(M) = 1` for one number.

## Not claimed

That a solution exists (Stage 968) or is unique (Stage 969).

## Backfill audit

Witness: `of_form_witness` applies `of_form` by name for two
households each saving one half, at `γ = 1`, `λ = 0` and saving mass
one half. NEGATIVE: `of_form_NEGATIVE` drops the named hypothesis
`hF` (`F γ λ κ M = 1`) in the same model at saving mass one, where the
share formula sums to two thirds and is not on the simplex.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
