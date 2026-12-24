# Chosen hours and votes on every finite tree of shocks

Module: `CompleteLoopVoteTreeHours.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved
- `hours_base`: chosen hours meet every condition of the votes; the output that is
  not paid out equals the households' costs of work because the labour market clears.
- `hours_node`: at every node the labour market clears, hours are each household's
  one best choice, and every budget holds in goods, hours and claims.
- `hours_best`: no plan of consumption, hours and claims does better.
- `hours_votes_chain`: all of this with the milestone chain at every node of every
  finite tree of shocks, from `HoursBase`, with no range assumed.
- `hours_votes_witness`: yearly numbers, where the household that is twice as
  efficient works twice as long.

## What is assumed
- `HoursBase`: conditions on technology, patience, efficiency, the levy bound,
  capacity and the voting rule; labour's part of the largest levy stays below its
  pay net of the cost of work.
- Every household has efficiency above zero or some claims at the start.
- The production side is the cleared labour market of `CompleteLoopHoursMarket`, as
  in `CompleteLoopVoteHours`.

## What fails
- No NEGATIVE in this file.

## Where it stops
- Hours respond to capital and capacity, and so to the voted investment, but not to
  the levy or its voted split, because labour's part of the levy is a head charge.
  A levy collected on hours is **OPEN** on the tree.
- The wage levy rate `G.τ` is not used, wealth does not change hours, the tree is
  finite, and the levy counts as used up.
