# Stage 542: ForeseenCounter


Batch H status line: Status: PROVED for the stated conditional result only. Any warning count in the original note is a historical compile record, not a current verdict.
File: [`formal/ForeseenCounter.lean`](../../formal/ForeseenCounter.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx; 2 linter warnings, not errors).

Label: **proved**, under the assumptions below.

The increasing-differences condition of stage 534 can fail.

Stage 534 finds a foreseen majority rate when every voter's favourite rises with the anticipated rate, and checks
that by strictly increasing differences (`ForeseenMedian.fav_mono`). We test this in the simplest special case of
stage 524: common beliefs, log utility, saving foreseen as in stage 509. There a household ranks pooling rates `τ`
by `(1 − τ) S + τ m` (own savings `S`, mean savings `m`; stage 520's `value_order`), so it favours full pooling when
it saves below the mean and none when it saves above.

Two households, `N = 2`: household 0 with `γ = 5`, `y = 3/20`; household 1 with `γ = 3/20`, `y = 6/5`.

(i) `profile_zero`, `profile_one`: the unique stage 509 saving profiles at anticipated rates 0 and 1 are
    `(1/8, 18/115)` and `(273/2360, 33/590)`.
(ii) `favourite_flips`: anticipating rate 0, household 0 saves below the mean and strictly prefers `τ = 1` to `τ = 0`;
     anticipating rate 1, it saves above the mean and strictly prefers `τ = 0`. Its favourite falls as the
     anticipated rate rises.
(iii) `no_increasing_differences`: household 0's log value `log ((1 − τ) S + τ m)` does not have increasing
      differences in (anticipated rate, chosen rate).

Status: PROVED counterexample. Stage 534's condition does not hold in general for stage 524's values, even with
common beliefs and log utility. A foreseen rate in this special case still exists by stage 520 (other argument);
stage 550 (`ForeseenFixed`) replaces the condition by continuity of favourites, which gives a foreseen median rate
whenever favourites move continuously with the anticipated rate. A numerical
search (random two- to seven-household economies) found such flips in about 8% of cases.

Witness/NEGATIVE backfill: `favourite_flips_witness` applies `favourite_flips` to the concrete profiles `S0`/`S1` (via `S0_fix`/`S1_fix`). `profile_zero_NEGATIVE` drops `hT` (fixed-point hypothesis): the zero profile is not `S0`, so uniqueness fails without it. Label unchanged: PROVED counterexample; stage 534's condition still fails in general and existence here still rests on stage 520/550 arguments, not on increasing differences.
