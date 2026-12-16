# Stage 723 — RetentionIdeal

Status: PROVED

File: [`formal/RetentionIdeal.lean`](../../formal/RetentionIdeal.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 1 linter warning, not errors).

Closes 711/712's "ideal points taken as given" for concave household values.

## Results
1. `ideal_exists`: a continuous value on [0,1] has an ideal retention rate.
2. `peak_up`, `peak_down`: a concave value weakly falls moving away from its maximiser.
3. `sp_of_concave`: clamped concave values satisfy 712's single-peakedness hypothesis.
4. `voted_undefeated`: the weighted median of ideal rates is undefeated by majority for the households' own values.

## Not claimed / OPEN
- Concavity of each household's value in the retention rate is assumed (holds for log of payouts affine in the
  rate, on paper); deriving it inside the 711 loop's continuation values is not done.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 745: concavity derived for CRRA one-period affine payouts; loop continuation values OPEN.
- Whatever the list does not cover stays OPEN.

## Update 2026-12-02 (stage 757)
757 `BellmanConcave` (compiled): the Bellman operator preserves concavity (convex feasible graph, jointly concave
reward, affine transitions). The limit of value iteration from a concave start is concave. So inside the loop the value of
the retention rate is concave, and the median vote is strategy-proof and undefeated (`loop_vote`). Still open:
convergence of value iteration for CRRA γ ≠ 1 on a continuum of states.

Update (Stage 1115): concavity of the continuation value inside the loop is now derived for CRRA households at every level, from Stage 768's value.
