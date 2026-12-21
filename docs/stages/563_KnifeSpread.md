# Stage 563: KnifeSpread

File: [`formal/KnifeSpread.lean`](../../formal/KnifeSpread.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

At the knife edge the wealth ratio spreads out.

Stage 557 shows that with zero drift the expected log wealth ratio stays at its start. Here, with independent
periods:

(i) `variance_grows`: the variance of the log wealth ratio after `n` periods is `n` times the one-period variance.
(ii) So whenever the one-period log ratio is not constant, the spread grows without bound: the ratio does not settle at
     any fixed value, and neither household's share converges to a point in a mean-square sense.

Status: PROVED. Still OPEN: whether, path by path, the ratio returns infinitely often (recurrence of a mean-zero random
walk), which would mean both households keep coming back. Mathlib does not yet provide this.

Witness/NEGATIVE backfill: `spread_unbounded_witness` applies the headline to fair-coin coordinate states with one-period log ratio `![-1, 1]` of variance `1` (computed): some horizon has variance above `10`. `variance_grows_NEGATIVE` drops independence (`hind`) with perfectly correlated states: measurability and identical distribution hold, but two-period variance is `4`, not `2`. Label unchanged: PROVED; pathwise recurrence OPEN as above.
