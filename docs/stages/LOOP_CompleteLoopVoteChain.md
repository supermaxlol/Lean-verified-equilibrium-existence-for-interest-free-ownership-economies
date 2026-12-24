# The milestone chain with votes that matter

Module: `CompleteLoopVoteChain.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `vote_chain_closes`: every link of the milestone chain on one path on which votes set who pays the
  upkeep levy and how much compute rent is invested. Governance feeds back: the voted split enters
  household income, and the voted investment enters next date's capacity.
- `vote_chain_witness`: an equilibrium of the witness economy with votes by claims, and the whole
  chain on it at every date.
- `split_vote_is_utility_vote`: on the menu of splits, a household prefers the split that gives its
  best plan more utility.
- `invest_vote_is_utility_vote`: against the share in force, a household prefers another investment
  share exactly when that share leaves it positive wealth and gives its best plan more utility.
- `levy_moves_witness`: an economy with an equilibrium, on all of whose equilibria the levy falls on
  wages at date 0 and on capital income from some date on, with votes by claims throughout.

## What is assumed

- `VHyp` for the vote economy; upkeep given by `lamI u x0 d` from a viable institutional start `x0`;
  a vote equilibrium `IsVoteEq` for `vote_chain_closes`. The witnesses use their constructed
  economies.

## What fails

- `slack_NEGATIVE`: with capacity above demand there is no rent, so whatever the vote nothing is
  invested and capacity wears out.
- `unpayable_split_NEGATIVE`: drop `share_hi` and keep every other condition (upkeep `3/10` of
  output, wage share `1/4`). The owner holds the majority of claims and strictly prefers the whole
  levy on wages to any other split, but wages cannot pay it.

## Where it stops

- The last part of `unpayable_split_NEGATIVE`, that an idle institution leaves its viable set, is a
  separate fact from Stage 1862; nothing here links it to the unpaid levy on the path.