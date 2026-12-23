# The limit on the infinite tree for a family of economies

Module: `CompleteLoopTreeFamily.lean`. Label: **PROVED**, given finite equilibria at every date with votes in
the box and capital in node bounds. Author: Shehzad Ahmed.

With votes, the return and income at a node depend on the node's votes (capacity, levy split, investment
share), which differ with the date. The family `F.at (v T)` has the votes at node `n` in a compact box `B n`
that may differ by node but not with `T`, and node bounds on capital free of `T`, as `flat_ihyp` gives.

| Result | Content |
| --- | --- |
| `FHyp.ihyp` | At votes in the box each economy meets `IHyp`, so one consumption floor serves the whole family. |
| `limit_existsF` | Plans and votes converge at every node along one subsequence of dates; the limit votes are in the box. |
| `family_tree_equilibrium` | At the limit votes: capital in the node bounds and equal to total claims; feasible plans with no borrowing; positive consumption; catching up with every feasible plan with positive consumption; convergent values. Returns the subsequence and the limits. |
| `family_witness` | Thin: votes that move income and differ with the date, `1/(T+1)` at date `T`, on the line economy with satiated utility. |
| `unbounded_votes_NEGATIVE` | Votes in `[0, ∞)` running off with the date have no convergent subsequence at any node. |

Gaps. The finite equilibria with votes are inputs; `vote_equilibrium_on_tree` supplies them, not joined
here. What the votes satisfy in the limit is not stated: next is the slope form (`Slopes`, `slopes_limit`),
with each node's slope summed over its children. Curvature above one, catching up, no borrowing.
