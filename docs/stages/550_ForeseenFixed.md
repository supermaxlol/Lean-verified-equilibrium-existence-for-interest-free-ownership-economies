# Stage 550: ForeseenFixed

File: [`formal/ForeseenFixed.lean`](../../formal/ForeseenFixed.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx; 5 linter warnings, not errors).

Label: **proved**, under the assumptions below.

A foreseen majority rate without increasing differences.

Stage 534 finds a foreseen majority rate when favourites rise with the anticipated rate; stage 542 shows that this
can fail. Here the condition is replaced by continuity. Household `k` has favourite rate `t k τ` when it anticipates
the rate `τ`.

(i) `lmed`: the lower weighted median, written as the least over half-weight coalitions of the coalition's highest
    favourite. `lmed_lower`, `lmed_upper`: at least half the weight has favourite at or below it, and at least half at
    or above it, so it is a weighted median (with single-peaked values it is beaten by no rate, stage 494).
(ii) `lmed_mem`: the median is one of the favourites.
(iii) `lmed_cont`: if each favourite is continuous in `τ`, so is the median. This holds for any weights: the median is
      a least of greatests of continuous functions.
(iv) `foreseen_fixed`: if favourites are continuous and lie in `[0, 1]`, some anticipated rate `τ` is itself the
     weighted median of the favourites it induces.

Status: PROVED under continuity of favourites. Continuity holds when each household's value is continuous and has a
unique maximiser: stage 554 (`FavouriteContinuity`) proves this (Berge, unique-maximiser case) for jointly
continuous, strictly concave values; that stage 524's values have these properties is not proved. This replaces increasing differences (stage 534), which fails in stage 542's example.

Witness/NEGATIVE backfill: `foreseen_fixed_witness` applies the headline to two weight-`1` households with favourites `τ / 2 + k / 4`. `foreseen_fixed_NEGATIVE` drops continuity (`hf`): step favourites (`1` below `1 / 2`, `0` above) lie in `[0, 1]` but no anticipated rate is their median. Label unchanged: PROVED under continuity; stage 524 values still OPEN as above.
