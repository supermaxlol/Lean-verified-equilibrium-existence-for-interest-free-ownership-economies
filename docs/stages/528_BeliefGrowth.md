# Stage 528: BeliefGrowth

Status: PARTIAL

Scope check: Note labels itself proved, but the demand rule and clearing price are assumed by definition; limits admit the link is open. The claims below are limited to what the Lean states.


File: [`formal/BeliefGrowth.lean`](../../formal/BeliefGrowth.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx).

Label: **PARTIAL**, under the assumptions below.

Exact growth with different beliefs, under log utility.

Stage 522 bounds growth when beliefs differ. Here, in a log-utility market for state-contingent payoffs, the growth
is exact. Household `h` saves `S h`, has belief `π h`, and keeps fraction `b h` of next-period wealth as savings.
With log utility each household spreads savings across states in proportion to its belief divided by price, so
next-period wealth is `W h s = R s · S h · π h s / P s`, where `P s = ∑ S k π k s / ∑ S k` is the wealth-weighted
belief.

(i) `clears`: next-period wealth adds up to `R s · ∑ S`.
(ii) `growth_exact`: total savings next period are `R s · ∑ b h S h π h s / P s`, exactly.
(iii) `growth_common`: with a common saving fraction `b`, growth is exactly `b R s`, whatever the beliefs.
(iv) `growth_between`: growth lies between `R s · min b` and `R s · max b`.
(v) `share_update`: wealth shares move by the ratio of a household's belief to the weighted belief.

Limits: the log-utility portfolio rule is taken as the model here, not derived from stage 522's economy, and
linking the two is open.

Four tests: `growth_between_witness` constructs two households saving `1` and `2` with beliefs `(1/2,1/2)` and `(1/4,3/4)`, returns `(2,3)` and saving fractions `(1/4,1/2)`, then applies `growth_between`. `growth_between_NEGATIVE` drops the named hypothesis `hlo` by taking `lo = 1` in the same economy: the lower bound would require `6 ≤ 9/4`. Composition: OPEN — this module imports only Mathlib, so no earlier stage theorem is used. Hollow: the bounds are on the derived next-period wealth `W`, not a supplied quantity.
