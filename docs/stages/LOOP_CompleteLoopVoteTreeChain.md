# The milestone chain on the tree, with votes in it

Module: `CompleteLoopVoteTreeChain.lean`. Label: **PARTIAL** for `vote_at` and
`vote_chain`, **PROVED** for the rest. Author: Shehzad Ahmed.

## What is proved
- `goods_vote`: goods balance at every node with nothing left over; what households
  use (`eats`) is their consumption and the cost of the hours they work.
- `fixed_hours_shares`: with fixed hours that balance holds only if labour is paid
  all that capital and compute leave.
- `net_income`, `owes`: each household's part of the levy in the voted split, and
  its income before and after it.
- `split_moves`, `split_low`, `split_high`: when a decisive coalition wants another
  split, the split in force moves.
- `vote_at`, `vote_chain`: the chain at every node of an equilibrium whose capital
  stays in the band.
- `floor_share`, `small_floor`: one share of the demand for compute, the same at
  every level of capital, up to which the rent can always keep a floor of capacity.

## What is assumed
- A vote equilibrium (`VoteEq`) on the tree, with positive capital and capacity at
  the node for the goods balance.
- Shares of claims and of labour each add to one, production meets `MktReg`, and
  the costs of work add up to the gap in the shares.
- For `vote_at` and `vote_chain`, capital stays in the band; that band is assumed
  here, not proved.

## What fails
- `lost_share_NEGATIVE`: drop the tie between the gap in the shares and the cost of
  work, and with fixed hours goods go missing at every node.

## Where it stops
- `CompleteLoopVoteTreeRange.votes_chain_from_primitives` has the same conclusion
  with no band assumed.
- The levy counts as used up: in `VoteAt.goods` the whole levy leaves the
  households, and what the institution does with it is not followed here.
