# Stage 971: ManySaverUnequal (many savers: equal saving gives equal shares, unequal saving does not)

Status: PROVED

File: [`formal/ManySaverUnequal.lean`](../../formal/ManySaverUnequal.lean) (3 audited declarations; imports Mathlib, `ManySaverOrder`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Setting of Stages 967 and 970, with a stationary split `s` on the simplex.

* `uniform`: if every household saves the same fraction, every share is `1/n`.
* `exists_above`: if two households save different fractions, some household holds strictly
  more than `1/n`.
* `exists_below`: and some household holds strictly less than `1/n`.

So under these rules ownership stays unequal exactly when saving behaviour differs. The equal
part of new issuance keeps every share above the floor of Stage 970, but does not erase the gap.

## Not claimed

How large the gap is as a function of the `κ_i`.
