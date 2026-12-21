# Stage 971: ManySaverUnequal (many savers: equal saving gives equal shares, unequal saving does not)

Status: PROVED

File: [`formal/ManySaverUnequal.lean`](../../formal/ManySaverUnequal.lean) (5 audited declarations; imports Mathlib, `ManySaverOrder`). Not compiled in this backfill round; no CI verdict in evidence.

Setting of Stages 967 and 970, with a stationary split `s` on the simplex.

* `uniform`: if every household saves the same fraction, every share is `1/n`.
* `exists_above`: if two households save different fractions, some household holds strictly
  more than `1/n`.
* `exists_below`: and some household holds strictly less than `1/n`.

So under these rules ownership stays unequal exactly when saving behaviour differs. The equal
part of new issuance keeps every share above the floor of Stage 970, but does not erase the gap.

## Not claimed

How large the gap is as a function of the `κ_i`.

## Backfill audit

Witness: `exists_above_witness` applies `exists_above` by name at two
savers with saving fractions `![5 / 8, 1 / 4]`, `γ = 1`, `λ = 0`, at the
stationary split `![2 / 3, 1 / 3]`: some household holds strictly more
than `1 / 2`. NEGATIVE: `exists_above_NEGATIVE` drops the named
hypothesis `hij` (`κ i < κ j` for some pair) with equal saving fractions
`![1 / 2, 1 / 2]` at the same issuance growth and equal-sharing weight;
the stationary split `![1 / 2, 1 / 2]` has no household above `1 / 2`,
so the conclusion fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
