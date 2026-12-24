# A shock nobody forecast

Module: `CompleteLoopSurprise.lean`. Label: **PROVED** for the institution, with the gaps named below.
Author: Shehzad Ahmed.

A bill comes that is on nobody's list of shocks. This file says how big a reserve survives it. It does not
prove safety against anything at all. Somebody has to choose a largest size of a surprise to be ready for,
which is the reserve `R`.

| Result | Content |
| --- | --- |
| `surprise_survived` | A surprise of `v` units with a planned bill `g` and no cut leaves financing open exactly when `g + v` is at most `R`. The next levy is one administration and `g + v`. |
| `surprise_affordable` | That levy is within the bound on output that the reserve needs anyway. |
| `many_survived` | With a levy in between, any number of surprises is survived. |
| `no_response` | While the levy cannot respond, their sum counts. |
| `surprise_reopens` | A surprise of any size closes financing for one date at most, when the next date has no cut and its bill is within the reserve. |
| `surprise_ledger` | The surprise is its own term in the account of the levy. |
| `surprise_restart` | The state after a survived surprise is a start for the reserve's theorems. |

**NEGATIVE.** `every_rule_NEGATIVE`: every levy rule has a surprise that closes financing.
`beyond_reserve_NEGATIVE`: one unit more than the reserve does it.

**Remaining gaps.**

- What cannot be paid of a surprise is not followed.
- A surprise is a bill. It does not destroy capital, claims or compute.
- Households plan again after a surprise. That is in `CompleteLoopReplan`.
