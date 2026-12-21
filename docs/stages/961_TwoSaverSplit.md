# Stage 961: TwoSaverSplit (two savers, unequal fractions, an equal part of issuance: a stationary split)

Status: PROVED

File: [`formal/TwoSaverSplit.lean`](../../formal/TwoSaverSplit.lean) (5 audited declarations; imports Mathlib, `ConstrainedShares`). Not compiled in this backfill round; no CI verdict in evidence.

Stage 956 left open the case of unequal saving fractions when part of new issuance is shared
equally (`λ < 1`). Here there are two households. Household 1 saves the fraction `κ₁`, household 2
saves `κ₂`, with `0 < κ₂ ≤ κ₁`. The share of household 1 moves by the map `g` below.

* `step_fin2`: `g` is exactly the share step of Stage 909 for two households.
* `exists_split`: if `γ > 0` and `λ < 1`, `g` has a fixed point `x` with `1/2 ≤ x < 1`.
* `exists_split_strict`: if also `κ₂ < κ₁`, the fixed point has `1/2 < x < 1`.

So the more frugal saver holds more than half but not everything. The equal part of issuance stops
the takeover that Stage 956 found for `λ = 1`.

## Not claimed

Uniqueness of the split (Stage 962) and convergence to it from any start.

## Backfill audit

Witness: `exists_split_strict_witness` applies `exists_split_strict` by
name at `κ₁ = 1 / 2`, `κ₂ = 1 / 4`, `γ = 1`, `λ = 1 / 2`. NEGATIVE:
`exists_split_strict_NEGATIVE` drops the named hypothesis `hl1`
(`λ < 1`) at the same saving fractions and issuance growth with
`λ = 1`; there is then no stationary split strictly between one half
and one. Label: the formal header carries no explicit status label, so
the note label PROVED is retained and flagged as unmatched in the
header, not upgraded. Not compiled in this backfill round; no CI
verdict in evidence.
