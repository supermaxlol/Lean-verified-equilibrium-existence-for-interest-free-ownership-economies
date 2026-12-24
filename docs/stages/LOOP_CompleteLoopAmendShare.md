# When the smallest owner's share grows

Module: `CompleteLoopAmendShare.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `next_share`: what a household's share adds, times the capital carried out, is what it earns
  from work beyond its share of claims, less what it consumes beyond that share. It follows from
  the accounts alone.
- `share_grows_iff`: so the share grows exactly when the first is more than the second, at every
  node where the chain holds.
- `shares_toward_labour` and `small_owner_falls`: with two dates and equal patience, shares move
  toward labour when wages today outrun wages tomorrow, and a small owner who works falls behind
  when it is the other way round.
- `slow_sign`: in every equilibrium of the economy `slowV` with the chain at both dates, a levy on
  work lowers the small owner's share and a levy on claims raises it.
- `vote_decides_share`: the small owner has a quarter of the claims and three quarters of the
  labour. Votes by claims put the levy on work and the share falls below a quarter; votes by work
  put it on claims and the share rises above a quarter. Everything else is the same.

## What is assumed

- Labour shares add to one (`∑ j, V.ℓ j = 1`), the chain holds at the node (`VoteAt V z a n`), and
  capital carried out is positive.
- The example has equal patience, curvature two, a levy of a quarter of output at the first date
  and none at the last, and capital sixteen times output or more; the voting rule in force is
  given.

## What fails

- `wages_alone_NEGATIVE`: earning more from work than one's share of claims is not enough; in the
  vote by claims that holds, and the share falls.

## Where it stops

- Nothing is claimed about the long run: the test is from one date to the next, and the example
  has two dates.
- The example's numbers are chosen to be clear and are not fitted to data.
- The levy in the example is a number at a node, not tied to the institution there, and nobody
  votes on which voting rule is in force.
