# Stage 561: StrictPoolValue

File: [`formal/StrictPoolValue.lean`](../../formal/StrictPoolValue.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Stage 524's pooling values have one favourite, and a foreseen median rate exists.

Stage 554 needs values strictly concave in the household's own rate and jointly continuous in (anticipated rate,
own rate). Stage 524's value `VC δ p a Y t` does not depend on the anticipated rate at all, so joint continuity reduces
to continuity in `t`, shown in stage 524 on `[0, 1]`. Here, for log utility (`δ = 0`):

(i) `vc_strict`: `VC 0 p a Y` is strictly concave on `[0, 1]` when some state with positive weight has own income
    different from pooled income (`a s ≠ Y s`): otherwise pooling changes nothing and every rate is a favourite.
(ii) `vc_foreseen`: with that condition for every household, each household has one favourite, and some rate is the
     weighted median of the favourites (stage 554 applied to stage 524).

Status: PROVED for log utility. CRRA with `δ ≠ 0` (every `δ > −1`) is stage 585
(`StrictPoolCRRA`, PROVED, Lean-clean 2026-11-30). Because 524's values ignore the anticipated
rate, the foreseen rate here is simply the median favourite; models where the anticipated rate enters values need
stage 554 directly.

Witness/NEGATIVE backfill: `vc_foreseen_witness` applies the headline to two households, own incomes `![![2, 1], ![1, 2]]`, pooled incomes `![![1, 1], ![1, 1]]`, state weights `1 / 2`. `vc_strict_NEGATIVE` drops the differing-income hypothesis (`hdiff`): own income equal to pooled income makes the pooling value constant, not strictly concave. The witness is for `vc_foreseen`; the NEGATIVE is for its strict-concavity input `vc_strict`, at the same state weights with own income set equal to pooled income. Label unchanged: PROVED for log utility (CRRA stage 585).
