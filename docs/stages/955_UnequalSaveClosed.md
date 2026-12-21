# Stage 955: UnequalSaveClosed (unequal saving fractions under pro-rata issuance: closed form)

Status: PROVED

File: [`formal/UnequalSaveClosed.lean`](../../formal/UnequalSaveClosed.lean) (5 audited declarations; imports Mathlib, `ConstrainedShares`). Not compiled in this backfill round; no CI verdict in evidence.

Stages 939 to 942 assumed tied savers save the same fraction. Here each household saves its own
fixed fraction `κ i > 0`, and issuance is purely pro rata (`λ = 1`).

* `pos_mass`: if some starting share is positive, `∑ κ_j^t s_{0,j} > 0` at every date.
* `closed_form`: `s_{t,i} = κ_i^t s_{0,i} / ∑_j κ_j^t s_{0,j}` at every date.
* `ratio`: `s_{t,i} κ_j^t s_{0,j} = s_{t,j} κ_i^t s_{0,i}`. Relative shares move by the factor
  `κ_i / κ_j` each date.

## Not claimed

Issuance with an equal part (`λ < 1`) and unequal fractions. That is open.

## Backfill audit

Witness: `witness_closed_form` applies `closed_form` at `γ = 0`, `κ = ![1 / 2, 1 / 4]`, `s0 = ![1 / 2, 1 / 2]`, `i0 = 0`, `t = 1`. NEGATIVE: `pos_mass_NEGATIVE` drops the named hypothesis `hκ` (`∀ i, 0 < κ i`); with `κ = ![-1 / 2, 1 / 4]` the mass at `t = 1` is `-1 / 8`, not positive, while the simplex and positive-holder hypotheses still hold. Label unchanged: PROVED. The formal header carries no explicit status label, so the note label is flagged as unmatched in the header, not upgraded. Witness and NEGATIVE added in this backfill round; not compiled in this round and no CI verdict in evidence.
