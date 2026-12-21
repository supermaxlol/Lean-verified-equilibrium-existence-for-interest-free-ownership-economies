# Stage 970: ManySaverOrder (many savers: who holds more at the stationary split)

Status: PROVED

File: [`formal/ManySaverOrder.lean`](../../formal/ManySaverOrder.lean) (8 audited declarations; imports Mathlib, `ManySaverReduce`). Not compiled in this backfill round; no CI verdict in evidence.

Setting of Stage 967. Let `s` be a stationary split on the simplex and `M = ∑ κ_j s_j` its
saving mass (the share-weighted average saving fraction).

* `order`: a saver who saves a strictly larger fraction holds a strictly larger share.
* `order_le`, `equal_save`: weak order, and equal saving gives equal shares.
* `floor`: every share is at least `(1-λ)γ / (n(1+γ))`.
* `above_avg`: a saver with `κ_i ≥ M` holds at least `1/n`.
* `below_avg`: a saver with `κ_i ≤ M` holds at most `1/n`.

## Not claimed

A formula for the split in terms of the `κ_i` alone.

## Backfill audit

Witness: `order_witness` applies `order` by name at two savers with
saving fractions `![5 / 8, 1 / 4]`, `γ = 1`, `λ = 0`, at the stationary
split `![2 / 3, 1 / 3]`: the saver with the smaller fraction holds the
strictly smaller share. NEGATIVE: `order_NEGATIVE` drops the named
hypothesis `hl1` (`λ < 1`) at the same saving fractions and issuance
growth with `λ = 1`; `![0, 1]` is then stationary on the simplex even
though household `1` saves the smaller fraction, so the strict order
conclusion fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
