# One CRRA economy, two ballots, and a quota that is too low

Module: `CompleteLoopVoteCRRAWitness.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `votes_change_crra_economy`: an equilibrium exists under each ballot, the
  milestone chain closes on it, and on every equilibrium the ballot decides
  the outcome. With votes by claims, wages pay all the upkeep at date 0, net
  wages are 45, the owner owes 0, and compute at date 1 is below demand with
  rent positive. With one household one vote, capital income pays all the
  upkeep at date 0, net wages are 60, the owner owes `25/3`, and compute at
  date 1 equals demand with no rent.

## What is assumed

- Three households with curvature `2` and patience `1/128`; half of capital
  wears out each date. One owner holds `5/9` of the claims and does not work;
  two workers hold `2/9` each and do half of the work each. Upkeep takes
  `1/16` of output. Only the ballot differs between the two economies.

## What fails

- `low_quota_NEGATIVE`: drop only the quota of one half. With a quota of one
  quarter every other condition holds (`CBase` and continuous weights) and
  there is no vote equilibrium, because the owner and the workers can each
  overturn the other.

## Where it stops

- One constructed economy with the numbers above; the date-0 and date-1
  outcomes are stated for every equilibrium of that economy, under each
  ballot, and not for other economies.
