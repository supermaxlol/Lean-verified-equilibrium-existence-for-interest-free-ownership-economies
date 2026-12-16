# Stage 1115: RetentionLoopCRRA (the retention vote inside the infinite loop, for CRRA households)

File: [`formal/RetentionLoopCRRA.lean`](../../formal/RetentionLoopCRRA.lean) (3 audited declarations; imports `BellmanConcave`, `CRRAValueIteration`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PROVED**. Affine loop payouts are assumed.

**Results.**

* `hom_continuousOn`: `A W^{1-γ}/(1-γ)` is continuous on `W > 0`.
* `value_concave_continuous`: the CRRA saver's value `v* W = A* W^{1-γ}/(1-γ)` solves the Bellman equation, is the limit of value iteration from every start in a band, and is concave and continuous on `W > 0`.
* `crra_loop_vote`: with CRRA period utility and continuation value `v*`, the weighted median of the households' ideal retention rates is undefeated by majority, and no household gains by misreporting its ideal rate.

* `negative_weight_NEGATIVE` (NEGATIVE): without non-negative weights, the majority clause in `crra_loop_vote` can fail for every ideal-rate profile.

**Built on.** Stage 757 (`loop_vote`), Stage 768 (`hom`, `hom_concave`, `bellman`, `value_iteration`, `Astar_pos`), Stage 745 (the CRRA retention setting).


## Not claimed

Payouts inside the loop are assumed affine in the rate, as in Stages 745 and 757. Strategic voting beyond misreporting one's own ideal rate. Infinitely many shock values.
