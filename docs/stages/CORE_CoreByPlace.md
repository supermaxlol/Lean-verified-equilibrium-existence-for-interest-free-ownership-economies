# Labour, the ballot and the voting rule by place and date

Module: `CoreByPlace.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

In `CompleteLoopVoteTreeJoin.complete_no_last_date` each household has one amount of
labour for ever, and every ballot has the same limits and the same voting rule. Here
all three may differ from node to node, so they may follow what has happened. The
core's own files carry these data now (`CompleteLoopVoteTree.NodeData`), and this
file states the loop with them.

## Results

- `by_place` (**PROVED**): the complete loop with no last date, when labour, the limits
  of the ballot on the levy's split and the voting rule differ by node. Every link
  of the core holds at every node, and the vote at a node is counted by that node's
  rule, over that node's splits.
- `by_place_witness` (**PROVED**): two households. The first shock decides who works
  more from then on. The limits of the ballot and the voting rule change with the
  date: votes go by claims at even dates and by heads at odd dates.

## NEGATIVE

- `no_work_yet_NEGATIVE`: a household that owns nothing and has no labour at the first
  node has no way to live there, however much it works later. There is no
  equilibrium with it. So somebody who joins the economy later can't be written as a
  household whose labour is zero until then.

## Limits

`NodeData` says how far the data may move.

- Labour at a node adds up to one, and stays above a fixed part `lq` of a first
  amount `ℓ`. The first amount may be zero for some households.
- After a node with financing closed, nobody's labour is larger than it was there.
  No capital can be added at such a node beyond what is left of the old, and the
  proof's floor for capital uses this. No counterexample is given without it.
- The limits of each ballot lie inside one interval that keeps wages and claims
  paying their dues. Quotas are at least one half, and the weights of votes move
  continuously with claims.
- The data depend on the node alone. They are not chosen by anybody and do not
  answer to what the households do.
- Labour that differs by node is joined here to the core. The files on chosen hours,
  growth, families that die out and exits still take one amount of labour for each
  household (`CompleteLoopVoteTreeCut.VInf.Plain`).
