# Stage 520: ForeseenVote

Status: PROVED

File: [`formal/ForeseenVote.lean`](../../formal/ForeseenVote.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 10 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

A pooling rate that is voted after saving and foreseen before it.

Beliefs are common, so after the pool household `h` has `((1−τ) S_h + τ m) w_s / A`, where `m` is mean savings
(stages 503, 509). Households choose savings foreseeing `τ`; the rate is then put to a majority vote. A rate is
consistent if it is undefeated given the savings chosen in anticipation of it.

(i) `value_order`: the household's ranking of rates is the ranking of `(1−τ) S_h + τ m`.
(ii) `undefeated_of`: a rate is undefeated if at least half save at most the mean and at least half at least the mean;
     the top rate needs only the first, the zero rate only the second.
(iii) `sav_iff`, `sav_exists`, `sav_unique`: for each foreseen rate exactly one savings profile, the one of stage 509.
(iv) `upSet_closed`, `downSet_closed`: rates after which at least half are at or below (above) the mean form closed
     sets.
(v) `foreseen_vote_exists`: a consistent rate exists, for any incomes and saving rates.
(vi) `poor_majority_full`: with a common saving rate, full pooling is consistent whenever at least half of incomes
     are at or below the mean.
(vii) `zero_rate_saving`: foreseeing no pooling, each saves `γ y/(1+γ)`.

Limits: common beliefs and log utility; one vote per household; the consistent rate need not be unique; households
take the rate as given and do not vote strategically through their savings.

## Witness/NEGATIVE backfill
- `foreseen_vote_exists_witness`: two households, `γ = ![1, 1]`, `y = ![2, 4]`; every hypothesis checked and `foreseen_vote_exists` applied.
- `foreseen_vote_exists_NEGATIVE`: same `γ`, named hypothesis `hy` (positive incomes) dropped at `y = ![-2, -4]`; the saving-weight hypothesis holds and the conclusion fails, since its bounds `0 ≤ S 0 < y 0 = -2` are impossible.
- Composition: `foreseen_vote_exists` composes `sav_exists`/`sav_unique` (stage 509 via `sav_iff`), `one_side`, closedness of the up/down rate sets and `undefeated_of`. Common beliefs, log utility, non-unique consistent rate, as above.
