# Cost jumps that pass, a reserve, and no last date

Module: `CompleteLoopRepairReserveInfinite.lean`. Label: **PARTIAL** as a whole, for the gaps named below. The headline is
**PROVED** as stated. Author: Shehzad Ahmed.

| Result | Content |
| --- | --- |
| `reserve_no_last_date` (PROVED) | A vote equilibrium with no last date under cost jumps that pass and a reserve. The jumps may come at every date. Only a cut closes financing, and never twice in a row. Every use of output is named, the extra bill and the reserve included. |
| `billInf_ok` (PROVED) | The levy that refills the stock to one administration and `R` costs at most `lbar` of output, and financing never closes twice in a row. |
| `reserve_no_last_date_witness` (PROVED) | Yearly numbers. A cut and a jump that passes, each with chance 1/8 after every history. |
| `reserve_owner_witness` (PROVED) | The same with chosen hours and an owner who never works. |

**NEGATIVE.** `reserve_too_small_NEGATIVE`: a bill above the reserve closes financing after every history.

**Limits.**

- Every extra bill is at most the reserve `R`, and none comes on the date of a cut (`Passing`).
- Two administrations and the reserve cost at most `lbar` of output.
- Jumps that last are not here. With at most `N` of them along each history they are in
  `CompleteLoopRepairLasting.lasting_no_last_date`.
- The reserve and the levy are rules, not votes.
- No reserve saves financing from a cut, since a cut destroys the reserve itself.
- Each household has some labour, or is impatient enough: `β (1 - δ) ^ (1 - σ) < 1`.
- A bill nobody forecast is in `CompleteLoopSurpriseInfinite`.
