# Stage 714 — EffortSelect

Status: PARTIAL

File: [`formal/EffortSelect.lean`](../../formal/EffortSelect.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

B1: effort consistency without contraction (704's open item).

## Results
1. `two_consistent`, `two_consistent_hyp`: a continuous, monotone valuation `Φ m = 1 + (m − 1)²` mapping [1,2] into itself with TWO consistent values (1 and 2). NEGATIVE: uniqueness genuinely fails without contraction.
2. `least_fix`, `greatest_fix` (Tarski on an order interval of any conditionally complete lattice) and `effort_select`: a monotone valuation on a box has a least and a greatest consistent contract value, a canonical selection.

## Not claimed / OPEN
- Monotonicity of the 507 valuation in `m` (assumed).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 750: valuation monotone in m: fixed-control case only (vote-reactive case OPEN).
- Whatever the list does not cover stays OPEN.

## Update 2026-12-02 (stage 758)
758 `VoteMonotone` (compiled) covers the case where the control vote reacts to contract values. If favourites are
monotone in `m` and payoffs are nondecreasing in the voted profile, the valuation is monotone, and a least and a
greatest consistent value exist (`vote_effort_select`). If instead the vote cuts owner payoff as `m` rises,
monotonicity fails (`vote_not_mono`, NEGATIVE: valuation `m(1 − m)`).
