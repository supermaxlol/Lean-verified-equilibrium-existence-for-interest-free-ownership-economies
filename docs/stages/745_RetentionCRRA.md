# 745 RetentionCRRA (723's concavity derived for CRRA households, affine payouts)

Status: PROVED

File: [`formal/RetentionCRRA.lean`](../../formal/RetentionCRRA.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 1 linter warning, not errors).

Built only from existing theorems: 524 `VC_concave`, `VC_continuousOn` (CombinedCycle) and 723 `ideal_exists`,
`voted_undefeated`.
- Household k: relative risk aversion 1 + δ_k (δ_k > −1, log at δ_k = 0), beliefs π_k, resources
  (1 − λ)·a_k(s) + λ·Y_k(s) with a_k, Y_k > 0.
- `crra_ideals`: each household has an ideal retention rate in [0,1].
- `crra_voted_undefeated`: the weighted median of those ideal rates is undefeated by majority for the households'
  own expected CRRA utilities.

So for one-period affine payouts, 712's ideal points and single-peakedness are derived (not assumed) at every
CRRA level. Still OPEN: concavity of continuation values inside 711's infinite loop; strategic voting.

## Update 2026-12-02 (stage 757)
757 `BellmanConcave` (compiled): the Bellman operator preserves concavity (convex feasible graph, jointly concave
reward, affine transitions). The limit of value iteration from a concave start is concave. So inside the loop the value of
the retention rate is concave, and the median vote is strategy-proof and undefeated (`loop_vote`). Still open:
convergence of value iteration for CRRA γ ≠ 1 on a continuum of states.

Update (Stage 1115): the remaining open item is closed. Stage 768's CRRA value is the limit of value iteration on a continuum of wealth levels, and it is concave and continuous, so Stage 757's loop vote applies to CRRA households for every `γ ≠ 1`. Strategic voting beyond misreporting one's ideal rate stays OPEN.

## Witness / NEGATIVE backfill (check-first)

Label: PROVED, as in this note and the file header (no mismatch, no label change).
`crra_voted_undefeated_witness` applies `crra_voted_undefeated` by name to one household/state (both `Unit`), log utility (`δ = 0`), `π = 1`, `a = 1`, `Y = 2`, weight `w = 1`: an ideal rate `tk` with undefeated weighted median exists, and `tk () = 1` since `VC 0 1 1 2 t = log (1 + t)`.
`crra_voted_undefeated_without_weight_NEGATIVE` drops the named hypothesis `hw : ∀ k, 0 ≤ w k` in the same model with weight `w = -1` (`hδ`, `hπ`, `ha`, `hY` retained); every ideal rate is `tk () = 1`, the voted median is then `rmed w tk = 0`, and against `x = 0` the undefeated conclusion reads `-1 ≤ 2 * (-1)`, so no ideal rate is undefeated.
Added this round; not compiled yet and no axiom-audit output for these new declarations is in evidence yet (the qualified `#print axioms` audits for both are in the file, their output is not yet in evidence).
