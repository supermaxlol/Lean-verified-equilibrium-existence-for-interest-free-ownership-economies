# Cost jumps that pass, with a reserve, and no last date

Module: `CompleteLoopRepairReserveInfinite.lean`. Label: **PARTIAL**. Author: Shehzad Ahmed.

## What is proved

- `billInf_ok`: when every extra bill is at most the reserve `R`, no bill comes on the date of a cut, and no
  surge lasts, the levy refilling to one administration and `R` costs at most `lbar` of output and financing
  never closes twice in a row, however often the jumps come, with no bound on their number.
- `reserve_no_last_date`: a vote equilibrium with no last date under cost jumps that pass and a reserve. Capital
  stays in `[m0, M]`, capacity carried out in `[cT, ch]`, the stock never exceeds one administration and `R`,
  only a cut closes financing and never twice in a row, and output is used up by named uses at every node, the
  extra bill and the reserve included.
- `reserve_no_last_date_witness`: yearly numbers; a cut and a surge that passes, each with chance `1 / 8` after
  every history, a reserve of one administration, votes by claims, no last date.

## What is assumed

- `Passing e g R`: extra bills are at most the reserve, none falls on the date of a cut, and no surge lasts.
  Every shock has a positive chance.
- Each household has some labour or is patient enough against the worst return (`hj`); the starting budget is at
  most one administration and `R`, and refilling to that stock costs at most `lbar` of output.

## What fails

- `reserve_too_small_NEGATIVE`: drop the bound on the bill. A bill above the reserve closes financing after
  every history, so the reserve covering the jump cannot be removed.

## Where it stops

- Status in the header: PARTIAL as a whole, for the gaps below; the headline `reserve_no_last_date` is proved as
  stated.
- Surges that last are not here: a lasting surge doubles the cost for good, and with a reserve and no last date
  it is still open.
- The reserve and the levy are rules, not votes; the theorems hold for each `R`, so a vote on it can be added.
- A cut destroys the reserve itself, so no reserve saves financing from a cut; it only keeps the closure to one
  date. The sizes of the extra bills are known and bounded by `R`; a bill nobody expected is a separate piece.
