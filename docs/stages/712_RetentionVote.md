# Stage 712 — RetentionVote

Status: **PARTIAL**. Ideal retention rates, weights and single peaked preferences are supplied. Deriving ideal points from household optimisation is OPEN. Later stages partly close it.

File: [`formal/RetentionVote.lean`](../../formal/RetentionVote.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

A2: the retention rate is voted, not given.

## Results
1. `rmed`: the least weighted median of households' ideal retention rates in [0,1]; `rmed_mem`, `rmed_low`, `rmed_high`: it is in [0,1] and is a weighted median.
2. `rmed_undefeated`: with single-peaked preferences no rate beats it by weighted majority.
3. `voted_path`: plugging the voted rate (a function of the state) into 711 gives a unique loop path.

## Not claimed / OPEN
- Ideal points are taken as given functions of the state; deriving them from household optimisation is not done.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 723, 745: ideal points taken as given (723), derived for CRRA with one-period affine payouts (745).
- Concavity of continuation values inside the 711 loop stays OPEN.

## Update 2026-12-02 (stage 755)
Strategic voting on the retention rate is settled by 755 `MedianStrategyProof` (compiled): under single-peaked (or concave, 723/745) values, no household gains by misreporting its ideal rate; the voted rate is the truthful one. Coalitional manipulation is not formalised.

## Update 2026-12-02 (stage 757)
757 `BellmanConcave` (compiled): the Bellman operator preserves concavity (convex feasible graph, jointly concave
reward, affine transitions). The limit of value iteration from a concave start is concave. So inside the loop the value of
the retention rate is concave, and the median vote is strategy-proof and undefeated (`loop_vote`). Still open:
convergence of value iteration for CRRA γ ≠ 1 on a continuum of states.
