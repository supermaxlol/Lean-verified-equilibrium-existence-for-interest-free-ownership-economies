# One capital range for returns, output and wages that differ by node

File: `formal/CompleteLoopNodeRange.lean`. Builds on `CompleteLoopTreeRange` and `CompleteLoopVoteTreeHouse`.

## What it does

`CompleteLoopTreeRange` has one output function for all nodes of the tree. Votes and chosen hours change output,
returns and wages from node to node. This file derives the range for any numbers that meet four bounds: a least
output near the node's own floor, least shares of output for claims and for work, and goods that add up to no more
than there are.

| Result | Status | What it says |
|---|---|---|
| `node_step` | PROVED | The lower edge at one node, from bounds on the children's returns and goods. No function of capital appears. |
| `fam_edges_exist` | PROVED | The edges exist for any least shares and any least part of output above zero. |
| `node_range` | PROVED | The range for any profile of floors that falls by `1 - δ` at a closed node and rises by at most a fixed factor after an open one. |
| `family_range` | PROVED | One range for every finite tree and every family, given a bound `k` on closures in a row. |
| `family_range_runs` | PROVED | The same with no bound on closures, with floors that count the run of closures. |
| `least_output_needed_NEGATIVE` | NEGATIVE | Drops only the least output. Nobody carries any claims, at any technology. |

## Why no floor depends on the length of the tree

An open node starts the count of closures again. If capital is at `m (1-δ)^k` after `k` closures, one open node brings
the floor back to `m`, because output per unit of capital is large near zero capital. So `m` depends on `k` and not on
the number of dates.

## Limits

- The tree is finite.
- Curvature is not one, and every household has some labour. A household with no labour is not covered.
- `m` and `M` are proved to exist and are not computed.
