# One economy, two ballots

Module: `CompleteLoopVoteWitness.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved
- `votes_change_economy`: an equilibrium exists under each ballot, and for every
  equilibrium of the first and every equilibrium of the second, the outcomes differ
  as follows.
- Who pays upkeep at dates 0 and 1: wages, all of it, under votes by claims;
  capital income, all of it, under one household one vote.
- Net wages at date 0 are `45/16` under votes by claims and `15/4` under one
  household one vote.
- Capital at date 1 is above 1.06 under votes by claims and below 0.86 under one
  household one vote; output at date 1 is above 15 and below 14.5.
- Compute at date 1 is below demand with positive rent under votes by claims, and
  equal to demand with zero rent under one household one vote.
- The owner's claim share at date 1 is below `2/3` under votes by claims and above
  `2/3` under one household one vote.

## What is assumed
- Three households of the same patience `1/8`; one owns two thirds of the claims and
  does not work, two own one sixth each and do half of the work each.
- A cost surge at date 0 doubles the upkeep from `1/16` to `1/8` of output from
  date 1 on.
- The only difference between the two cases is the ballot: one claim one vote, or
  one household one vote.

## What fails
- No NEGATIVE in this file.

## Where it stops
- This is one economy at these numbers; the owner's share falls when wages pay
  because workers who expect a higher levy later save more, and rises when capital
  income pays. No general claim about ballots is made here.
