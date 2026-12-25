# Bounds on a vote equilibrium that do not use the length of the tree

Module: `CompleteLoopVoteTreeBounds.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved
- `weights_le`: discounted chances add up to at most `1 / (1 - β)` on every tree
  whose first nodes have total chance at most one.
- `best_consumption_floor`: a best plan never consumes less than `cLow`, the least
  income times a power of the discounted chance of the node.
- `node_bounds`: in any vote equilibrium in the band, bounds on capital, capacity,
  returns, incomes, consumption net of the cost of work, and claims, at every node.
- `votes_consumption_floor`: existence as in `votes_on_every_tree`, with these
  bounds for every vote equilibrium in the band.
- `reach_root`: a tree of shocks has one first node, of chance one.
- `year_bounds_witness`: one set of bounds serves the yearly economy of
  `CompleteLoopVoteTreeWitness` on trees of every length.

## What is assumed
- Every constant depends on technology, patience, labour, the levy bound and the
  bound `k` on closures in a row, and not on how many dates the tree has.
- Curvature is above one and patience below one.
- `node_bounds` takes a vote equilibrium whose capital stays in the band, with
  positive floors for capital and capacity.

## What fails
- No NEGATIVE in this file.

## Where it stops
- The floor of consumption uses income from work; it is zero for a household with
  no labour, and `CompleteLoopVoteTreeOwners` gives such a household its own floor.
- The floor falls with the date and with the chance of the node. These bounds serve
  the limit with no last date; that limit is not proved here.
