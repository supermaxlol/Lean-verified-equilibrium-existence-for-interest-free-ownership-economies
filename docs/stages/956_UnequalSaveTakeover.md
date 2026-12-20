# Stage 956: UnequalSaveTakeover (under pro-rata issuance the most frugal saver takes everything)

Status: PROVED

File: [`formal/UnequalSaveTakeover.lean`](../../formal/UnequalSaveTakeover.lean) (5 audited declarations; imports Mathlib, `UnequalSaveClosed`). Not compiled in this backfill round; no CI verdict in evidence.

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

## Backfill audit

Witness: `witness_top_takes_all` applies `top_takes_all` at `γ = 0`, `κ = ![1 / 2, 1 / 4]`, `s0 = ![1 / 2, 1 / 2]`, `i0 = 0`. NEGATIVE: `others_vanish_NEGATIVE` drops the named hypothesis `hj` (`κ j < κ i0`) with `j = i0 = 0` in the same model; that share tends to one, not zero. Label unchanged: PROVED. The formal header carries no explicit status label, so the note label is flagged as unmatched in the header, not upgraded. Witness and NEGATIVE added in this backfill round; not compiled in this round and no CI verdict in evidence.
