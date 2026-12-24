# Planning again after a shock nobody forecast, with no last date

Module: `CompleteLoopSurpriseInfinite.lean`. Label: **PARTIAL**. Author: Shehzad Ahmed.

## What is proved

- `billInf_ok`: the bill economy meets the infinite-tree conditions, with at
  most one closure in a row.
- `heldInf_of_inBand`: from a start in the band there is a vote equilibrium
  with no last date, the chain and settlement at every node, and capital and
  capacity in bands with positive floors.
- `replan_no_last_date`: after any number of unforecast bills that fit in the
  reserve, people are in the same finite band as before and can plan again with
  no last date. The header marks this headline PARTIAL for the limits below.
- `replan_no_last_date_witness`: yearly numbers, any number of surprises of
  100 units, then the complete loop with no last date.

## What is assumed

- Each unforecast bill, together with that date's planned bill, is at most the
  reserve and does not fall on the date of a cut.
- Future planned bills satisfy `Passing`: no lasting cost surge, no bill above
  the reserve, and no bill on the date of a cut. Every shock has a positive
  chance.
- Each household has some labour or is patient enough against the worst return
  (`hj`), as in the join.

## What fails

- `too_big_no_last_date_NEGATIVE`: dropping the size bound, a surprise of
  `R + 1` units leaves no start in the band.

## Where it stops

- A larger bill closes financing; nothing here is safe against anything at all.
- A surprise is a bill: it does not destroy capital, claims or compute, and it
  does not change technology, patience or the reserve.
- Nobody is said to have done well against the surprise; the plans before it
  were best only for the shocks on the list.
