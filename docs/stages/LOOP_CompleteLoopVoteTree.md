# Votes on the event tree

Files: `CompleteLoopVoteTreeHouse`, `CompleteLoopVoteTree`, `CompleteLoopVoteTreeChain`, `CompleteLoopVoteTreeRange`,
`CompleteLoopVoteTreeWitness`, `CompleteLoopVoteTreeHours`, `CompleteLoopVoteTreeBounds`,
`CompleteLoopVoteTreeOwners`, all in `formal/`.

## What holds

On every finite tree of shocks there is an equilibrium in which households plan for the risk that a repair fails, vote
at every node on who pays the levy and on new compute capacity, and the milestone chain holds at every node. The
conditions are on technology, patience, labour, the levy and the voting rule. No range for capital is assumed.

| Result | Status | What it says |
|---|---|---|
| `held_equilibrium_exists` | PROVED | A vote equilibrium when capital is read in a band. |
| `vote_equilibrium_on_tree`, `vote_chain` | PARTIAL | The same without the reading, with the band as an input. |
| `votes_range` | PROVED | That input, for every rule, quota and levy up to `lbar`. |
| `votes_on_every_tree` | PROVED | Vote equilibria on every finite tree, from primitives. |
| `votes_chain_from_primitives` | PROVED | The milestone chain with votes at every node, from primitives. |
| `goods_vote` | PROVED | Goods balance at every node with nothing left over. |
| `hours_votes_chain` | PROVED | The same chain when households choose their hours. No plan of consumption, hours and claims does better. |
| `votes_tree_witness` | PROVED | Yearly numbers, fixed hours, scarce compute. Capacity falls from the first date to the next. |
| `hours_votes_witness` | PROVED | Yearly numbers with chosen hours. |
| `votes_consumption_floor` | PROVED | Bounds on capital, capacity, returns, incomes, consumption and claims at every node that do not use the length of the tree. |
| `year_bounds_witness` | PROVED | The same bounds at yearly numbers, for trees of every length. |
| `owners_witness` | PROVED | Yearly numbers with chosen hours. One household owns all claims at the start and never works, the other works and starts with nothing. |
| `owners_floor` | PROVED | An owner's floor of consumption that does not use the length of the tree, under a condition on patience, wear and curvature. `owners_floor_witness` applies it at yearly numbers. |
| `no_means_NEGATIVE` | NEGATIVE | A household with neither labour nor claims. No vote equilibrium exists. |
| `lost_share_NEGATIVE` | NEGATIVE | With fixed hours, shares that do not add up to one lose goods at every node. |
| `least_output_needed_NEGATIVE` | NEGATIVE | Drops the least output that the capacity floor gives. In `CompleteLoopNodeRange`. |
| `wealth_ranking_NEGATIVE` | NEGATIVE | Values a change in income at the return on claims in place of the household's own marginal utility. |

## No output left over

The output that is not paid to capital, compute or labour's net pay has to be the households' own cost of work. With
fixed hours that cost is zero, so labour is paid the whole remaining share. With chosen hours it is the cost of the
hours each household chooses, and the sum follows from the cleared labour market (`hours_work`). The data field `work`
is open, so any further use has to prove what its cost of work is.

## Who pays for new compute

The compute rent pays first. `topUp` in `VData` is a part of claims' other earnings that may be added, below one. It is
zero unless an economy says otherwise, and then the rent alone pays, as before. Claims always get something out of
output. The files with chosen hours have their own rule for investment and do not read `topUp`. `CoreInvestMore` says what `topUp` changes.

## Gaps

- **The levy counts as used up here.** `CompleteLoopVoteTight` follows it and names every use. Its `hours_votes_tight`
  is the theorem to cite for the finite version.
- **Hours do not respond to the split (OPEN).** They respond to capital and capacity, and so to the voted investment.
  Labour's part of the levy is a head charge here.
- **No last date (OPEN).** The floors do not depend on the length of the tree, but the limit is not taken here.
- **Votes do not set the levy (OPEN).** They split a given levy and choose investment.
- **An owner's consumption with no last date (PARTIAL).** `owners_floor` asks that `β (1 - δ)^(1 - σ)` is below one. The
  owner in the yearly example meets it at curvature `3/2`. At curvature two these yearly numbers do not.
- Every household has some labour or starts with some claims.
- Curvature is above one. Uniqueness is not claimed.

Labour, the limits of the ballot and the voting rule may differ from node to node, within `NodeData`. When they are
not named, they are the same everywhere (`nodeData_same`).
