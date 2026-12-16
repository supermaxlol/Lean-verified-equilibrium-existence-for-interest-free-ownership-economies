# Stage 955: UnequalSaveClosed (unequal saving fractions under pro-rata issuance: closed form)

Status: PROVED

File: [`formal/UnequalSaveClosed.lean`](../../formal/UnequalSaveClosed.lean) (3 audited declarations; imports Mathlib, `ConstrainedShares`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stages 939 to 942 assumed tied savers save the same fraction. Here each household saves its own
fixed fraction `κ i > 0`, and issuance is purely pro rata (`λ = 1`).

* `pos_mass`: if some starting share is positive, `∑ κ_j^t s_{0,j} > 0` at every date.
* `closed_form`: `s_{t,i} = κ_i^t s_{0,i} / ∑_j κ_j^t s_{0,j}` at every date.
* `ratio`: `s_{t,i} κ_j^t s_{0,j} = s_{t,j} κ_i^t s_{0,i}`. Relative shares move by the factor
  `κ_i / κ_j` each date.

## Not claimed

Issuance with an equal part (`λ < 1`) and unequal fractions. That is open.
