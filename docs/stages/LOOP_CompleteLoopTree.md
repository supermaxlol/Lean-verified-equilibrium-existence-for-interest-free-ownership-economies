# Saving with no borrowing on a finite event tree

Module: `CompleteLoopTree.lean`. Label: **PROVED** under an assumed capital range (named gap below). Author: Shehzad Ahmed.

Households choose their claims at every node of a finite event tree, with no borrowing inside each
household's own choice. The return on claims and household income are functions of the node and the
capital there, so a levy split or an investment rule can be plugged in. Histories of shocks
(`Hist S T`) form a tree, and the weights can be patience times a common shock probability
(`ProbWeights`). Where a failed repair has closed financing (`κ n = 0`), a household can carry out at
most its undepreciated claims. That limit is on each household, so it also stops sales of claims
between households at a closed node; the institution's rule blocks only new claims.

| Result | Content |
| --- | --- |
| `exists_best`, `best_floor`, `best_unique` | A household's best plan exists, never consumes below the floor `δ`, and its claims are unique. |
| `argmax_value_continuousAt` | Berge's theorem when only a continuous function of the maximiser is unique. |
| `best_acl_cont` | The best plan's claims move continuously with capital. |
| `tree_equilibrium` | A capital profile in `[0, M]` and, for every household, a plan whose claims are the unique best among all feasible plans; capital at each node equals the claims carried into it; goods balance at each node. |
| `tree_witness` | Two-shock tree: a worker with patience `1/4`, income `1/2` now and `1` after either shock and no starting claims, beside an owner with patience `1/2`. In every equilibrium the worker holds zero claims at every node. |
| `worker_would_borrow_NEGATIVE` | Drop no borrowing: the same worker does strictly better borrowing a quarter at the root than with any feasible plan. |

Utility: continuous, increasing, strictly concave on `[δ, ∞)`, and either `δ = 0` or bounded above and
low enough at `δ`. CRRA with curvature above one enters in flattened form `crraUtility σ (max c δ)`;
below one with `δ = 0`. Log is not covered.

Gaps. The capital range is assumed (`top`, bounds on returns and incomes on `[0, M]`), not derived on
the tree. Every household's income is at least `ybar > 0` and the return is bounded on `[0, M]`; this
excludes ordinary production (with `A K^α` the return is unbounded and wages vanish near zero capital)
and a pure owner with no labour income. For a production economy with closing nodes depreciation must
also be below one. The tree is finite, so there is a last date. The witness has a constant return and incomes that do not depend on
capital; a production instance on the tree is not built.
