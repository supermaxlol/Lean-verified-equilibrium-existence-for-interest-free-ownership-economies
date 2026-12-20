# Stage 957: WorkersInelastic (wage-only households: labour weights derived)

Status: PROVED

File: [`formal/WorkersInelastic.lean`](../../formal/WorkersInelastic.lean) (6 audited declarations; imports Mathlib, `LabourIncomeEffect`, `VotedOwnership`). Not compiled in this backfill round; no CI verdict in evidence.

Stages 925 and 944 took labour weights `ℓ i` as given. Using the choice of Stage 953, a household
with no non-labour income works `1 / (1 + φ_i)`, at any wage.

* `wage_free`: the chosen hours of a wage-only household are the same at every wage.
* `weights_simplex`: the normalised hours `ℓ i = e_i / ∑ e_j`, with `e_i = 1 / (1 + φ_i)`, are
  positive and sum to one.
* `weights_chosen`: `ℓ i · ∑ e_j` equals household `i`'s chosen hours, at any wage `w > 0`.
* `wage_income`: its labour income is `w / (1 + φ_i)`, proportional to the wage.

So for households without capital income, the given labour weights of earlier stages are what they
would choose, and they do not move with the wage.

## Not claimed

Households with capital income choose differently (Stages 954 and 958), so for them the weights are not wage-free.

## Backfill audit

Witness: `witness_weights_simplex` applies `weights_simplex` at leisure weights `φ = ![1, 3]`. NEGATIVE: `weights_simplex_NEGATIVE` drops the named hypothesis `hφ` (`∀ i, 0 < φ i`); with `φ = ![-2, 1]` the second normalised weight is `-1`, not positive. Label unchanged: PROVED. The formal header carries no explicit status label, so the note label is flagged as unmatched in the header, not upgraded. Witness and NEGATIVE added in this backfill round; not compiled in this round and no CI verdict in evidence.
