# What keeps compute scarce when the levy lowers hours

Module: `CompleteLoopHoursLasts.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

A vote on who pays the levy has one best split per household when compute is scarce. This module gives the
condition on primitives that keeps it scarce from one date to the next, and the one-date facts behind it.

| Result | Content |
| --- | --- |
| `YM_low`, `rentM_low` | While compute is scarce, output at a levy on wages is output under the heaviest levy, times a number that depends on the levy alone. |
| `low_D`, `low_scale` | Demand for compute under the heaviest levy, and how it scales with capital. |
| `Wears` | The condition: compute wears out fast enough next to capital. |
| `claims_hold` | Under `Wears` one household's saving condition stops total claims from falling so far that compute is no longer scarce. |

**Limits.** `Wears` is sufficient, and whether it is close to necessary is not shown. Households do not work less
when they are richer. All have the same response of hours to pay. The condition holds at yearly numbers
(`CompleteLoopHoursVoteTight.yearS_wears`), and it cannot be dropped (`no_wear_NEGATIVE` there).
