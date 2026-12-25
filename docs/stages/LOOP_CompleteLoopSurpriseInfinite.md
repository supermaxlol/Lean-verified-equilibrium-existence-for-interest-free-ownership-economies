# Planning again after a shock nobody forecast, with no last date

Module: `CompleteLoopSurpriseInfinite.lean`. Label: **PARTIAL**. The steps are proved, with the limits named below.
Author: Shehzad Ahmed.

`CompleteLoopReplan` leaves people inside one band after any number of unforecast bills that fit in the reserve, and
gives them a vote equilibrium on every finite tree from there. This file gives them one with no last date.

| Result | Content |
| --- | --- |
| `heldInf_of_inBand` (PROVED) | From a start in the band there is a vote equilibrium with no last date. The chain and the settlement hold at every node, every use of output is named, and capital and capacity stay between bounds above zero. |
| `replan_no_last_date` (PARTIAL) | One band is chosen once. Start anywhere in it. After any number of unforecast bills that fit, people are in the same band and can plan again with no last date. |
| `replan_no_last_date_witness` (PROVED) | Yearly numbers. Any number of surprises of 100 units, with a reserve of one administration, then the loop with no last date. |

**NEGATIVE.** `too_big_no_last_date_NEGATIVE`: a surprise of one unit more than the reserve, on a date without a cut, leaves no
start in the band.

**Limits.**

- Each unforecast bill has to fit in the reserve `R` together with the bill planned for that date. It may not come on
  the date of a cut.
- The first start is inside the band. Two administrations and the reserve cost at most `lbar` of output.
- The shocks planned for afterwards satisfy `Passing`: no jump in costs that lasts, no bill above the reserve, and no bill on
  the date of a cut.
- Each household has some labour, or is impatient enough: `β (1 - δ) ^ (1 - σ) < 1`.
- A surprise is a bill. It does not destroy capital, claims or compute. It does not change technology, patience or the
  reserve.
- Nobody is said to have done well against the surprise. The plans before it were best only for the shocks on the
  list.
