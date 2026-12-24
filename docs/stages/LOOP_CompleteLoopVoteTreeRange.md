# The capital range with votes, and votes on every finite tree

Module: `CompleteLoopVoteTreeRange.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved
- `least_output`: with capacity at least the part `q` of the demand at capital
  `s m`, output is at least the part `(q s)^g` of full output at any capital up to
  `m`, and that part does not depend on `m`.
- `votes_range`: `RangeIn`, capital staying in a band, for every rule and quota,
  every levy up to `lbar`, and every finite tree with at most `k` closures in a row.
- `votes_from_every_start`: the same from every start of capital and capacity inside
  one band, when financing is open there; the band does not depend on the start.
- `votes_on_every_tree`: vote equilibria on every finite tree from `VoteBase`,
  which mentions no tree and no range, with one floor of capital, one top and one
  floor of capacity serving all of them.
- `votes_chain_from_primitives`: the milestone chain with votes at every node of
  every finite tree of shocks, for every law and every levy rule that costs at most
  `lbar` of output.
- `fixedL_top`, `hoursMkt_top`, `hours_work`: production with fixed hours and with
  chosen hours meet the conditions.

## What is assumed
- `VoteBase`: regular primitives, `MktReg` production, patience below one, curvature
  above one, and `cap_ok` and `wage_ok` — capital and labour keep something when
  the largest levy falls on them as far as the ballot allows.
- Each household has some labour or some claims at the start, starting shares add
  to one, costs of work add up to the gap in the shares, and the voting quota is at
  least one half.
- On the tree, levies stay between zero and `lbar`, with at most `k` closures in a
  row and chances positive and adding up.

## What fails
- No NEGATIVE in this file; the NEGATIVE for the least output is
  `CompleteLoopNodeRange.least_output_needed_NEGATIVE`.

## Where it stops
- The tree is finite, and the condition on closures is on their number in a row.
- The floor of capacity comes first in the use of the rent; it is a rule of the
  economy and is not voted. The levy counts as used up.
