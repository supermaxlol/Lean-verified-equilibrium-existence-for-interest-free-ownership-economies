# Stage 557: KnifeEdge

File: [`formal/KnifeEdge.lean`](../../formal/KnifeEdge.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 3 linter warnings, not errors).

Label: **proved**, under the assumptions below.

The knife-edge case of market selection.

Stage 546 decides survival by the sign of `log (b h / b k) + KL(q‖π k) − KL(q‖π h)`. Here that sum is zero.

(i) `mean_log_ratio`: the expected log wealth ratio stays at its starting value in every period: no drift either way.
(ii) `equal_types`: equal beliefs and equal saving keep the wealth ratio fixed on every path.

Status: PROVED. What (i) does NOT show: whether the ratio wanders without limit, settles, or returns (recurrence of a
mean-zero random walk). That needs results on random walks (recurrence or the central limit theorem) and remains
OPEN (stage 563 `KnifeSpread` shows the spread grows); the expected value alone cannot rule out either household vanishing on some paths.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 627, 628, 633: vanishing ruled out: knife-edge recurrence (finite-state 627, bounded 628, general Chung–Fuchs 633).
- Nothing in this note stays OPEN.

Witness/NEGATIVE backfill: `mean_log_ratio_witness` applies the headline to beliefs `![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]`, state `0` realised for sure, saving ratio `1 / 3` offsetting the belief ratio `3`, constant wealths `2` and `1`: expected log ratio at period `3` is `log 2`. `mean_log_ratio_NEGATIVE` drops zero drift (`hzero`) with saving ratio `1`: drift is `log 3`, the step equation holds for growing wealths, and the expected log ratio is `log 54`, not `log 2`. Label unchanged: PROVED; recurrence settled by later stages as noted above.
