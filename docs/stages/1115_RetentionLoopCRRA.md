# Stage 1115: RetentionLoopCRRA (the retention vote inside the infinite loop, for CRRA households)

File: [`formal/RetentionLoopCRRA.lean`](../../formal/RetentionLoopCRRA.lean) (4 audited declarations; imports `BellmanConcave`, `CRRAValueIteration`). Backfill edit not compiled; no CI verdict in evidence for this edit.

Status: **PROVED**. Affine loop payouts are assumed.

**Results.**

* `hom_continuousOn`: `A W^{1-γ}/(1-γ)` is continuous on `W > 0`.
* `value_concave_continuous`: the CRRA saver's value `v* W = A* W^{1-γ}/(1-γ)` solves the Bellman equation, is the limit of value iteration from every start in a band, and is concave and continuous on `W > 0`.
* `crra_loop_vote`: with CRRA period utility and continuation value `v*`, the weighted median of the households' ideal retention rates is undefeated by majority, and no household gains by misreporting its ideal rate.

* `crra_loop_vote_witness`: non-vacuity. `crra_loop_vote` applied by name at `γ = 1 / 2`, `β = 1 / 4`, `R = 1`, one shock, one household and weight `1`; same explicit model as the NEGATIVE below with non-negative weights restored.
* `negative_weight_NEGATIVE` (NEGATIVE): without non-negative weights, the majority clause in `crra_loop_vote` can fail for every ideal-rate profile.

**Built on.** Stage 757 (`loop_vote`), Stage 768 (`hom`, `hom_concave`, `bellman`, `value_iteration`, `Astar_pos`), Stage 745 (the CRRA retention setting).


## Not claimed

Payouts inside the loop are assumed affine in the rate, as in Stages 745 and 757. Strategic voting beyond misreporting one's own ideal rate. Infinitely many shock values.
