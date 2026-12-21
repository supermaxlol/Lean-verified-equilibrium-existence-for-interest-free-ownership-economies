# Stage 973: ManySaverBounds (many savers: a ceiling on any share and bounds on the saving mass)

Status: PROVED

File: [`formal/ManySaverBounds.lean`](../../formal/ManySaverBounds.lean) (6 audited declarations; imports Mathlib, `ManySaverReduce`). Not compiled in this backfill round; no CI verdict in evidence.

Setting of Stage 967, with a stationary split `s` on the simplex and saving mass
`M = ∑ κ_j s_j`.

* `ceiling`: every share is at most `(1 + λγ + (1-λ)γ/n) / (1 + γ)`. This does not depend on the
  saving fractions: however frugal one household is, the equal part of issuance caps its share
  strictly below `1` when `n ≥ 2` and `λ < 1`.
* `ceiling_lt_one`: that cap is below `1` when `n ≥ 2`.
* `mass_le`, `le_mass`: the saving mass lies between the smallest and largest saving fraction.

## Not claimed

That the ceiling is reached.

## Backfill audit

Witness: `ceiling_witness` applies `ceiling` by name at two savers with
saving fractions `![5 / 8, 1 / 4]`, `γ = 1`, `λ = 0`, at the stationary
split `![2 / 3, 1 / 3]`: household `0`'s share is at most the ceiling
`3 / 4`. NEGATIVE: `ceiling_NEGATIVE` drops the named hypothesis `hs`
(`Simplex s`) at the same saving fractions, issuance growth and
equal-sharing weight; `![-1 / 4, 5 / 4]` is stationary but not on the
simplex and household `1` holds `5 / 4`, above the ceiling, so the
conclusion fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
