# Stage 723 — RetentionIdeal

Status: PARTIAL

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

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note previously said PROVED; mismatch flagged, no label upgrade).
`voted_undefeated_witness` applies `voted_undefeated` by name to three households (`Fin 3`) with unit weights, ideal rates `0, 1 / 2, 1`, constant values `Vk = 0` and alternative rate `x = 1`.
`voted_undefeated_without_concavity_NEGATIVE` drops the named hypothesis `hV` (concavity) with spike values `Vk k y = if y = tk k then 2 else if y = 1 then 1 else 0`, retaining unit weights, ideal rates, `ht`, `hmax` and `x = 1`; the voted median is proved to be `rmed = 1 / 2` from the `sInf` definition, only household `1` weakly prefers it to `x = 1`, and the undefeated conclusion `3 ≤ 2 * 1` fails.
Added this round and not yet compiled; the qualified `#print axioms` audits for both new declarations are in the file but their output is not yet in evidence.
