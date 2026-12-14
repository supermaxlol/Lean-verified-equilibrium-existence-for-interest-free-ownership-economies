# Stage 956: UnequalSaveTakeover (under pro-rata issuance the most frugal saver takes everything)

Status: PROVED

File: [`formal/UnequalSaveTakeover.lean`](../../formal/UnequalSaveTakeover.lean) (3 audited declarations; imports Mathlib, `UnequalSaveClosed`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Continuing Stage 955 (`λ = 1`, fixed saving fractions `κ i > 0`). Let household `i0` save the
strictly largest fraction and start with a positive share.

* `bound`: `s_{t,j} ≤ (κ_j / κ_{i0})^t · s_{0,j} / s_{0,i0}`.
* `others_vanish`: every other share goes to zero.
* `top_takes_all`: the share of `i0` goes to one.

So with purely pro-rata issuance the tie split is selected by saving fractions: the household that
saves the largest fraction ends up owning everything. Together with Stage 940 (equal fractions plus
an equal part of issuance give equal shares) and Stage 942 (equal fractions, pro rata: the start
persists), this answers which split is reached in these three cases.

## Not claimed

Unequal fractions with an equal part of issuance (`λ < 1`). The issuance floor of Stage 909 still applies there, so no one is driven to zero, but the limit is open.
