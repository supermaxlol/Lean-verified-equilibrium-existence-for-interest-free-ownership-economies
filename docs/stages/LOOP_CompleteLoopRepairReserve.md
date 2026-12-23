# Surges that pass, and what a reserve buys

Module: `CompleteLoopRepairReserve.lean`. Label: **PROVED**, with the gaps named below. Author:
Shehzad Ahmed.

A surge here raises the cost of administration for one date only. It is an extra bill on that date. The
levy refills the stock to one administration and a reserve of `R`. The reserve is a named use of output
with a fixed ceiling.

| Result | Content |
| --- | --- |
| `reserve_ceiling` | The stock is never above one administration and `R`, and the levy never above two and `R`. |
| `reserve_buys` | A surge of `g` units leaves financing open exactly when `g` is at most `R`. The next levy is one administration and `g`. |
| `reserve_costs` | A cut after a quiet date destroys one administration and `R`, and the next levy is two administrations and `R`. |
| `reserve_covers` | When `R` covers every extra bill, only a cut closes financing, and never twice in a row. |
| `bill_ledger`, `bill_chain` | Every unit of the levy is accounted for, and goods balance with each use named. |
| `votes_reserve` | Existence with votes on every finite tree of shocks. |
| `infinite_reserve` | The accounts with no last date, for any plans that keep them. |
| `reserve_choice` | Yearly numbers. With a reserve of 100 the surge leaves financing open, and a cut destroys 200. Without it the surge closes financing, and a cut destroys 100. |

**NEGATIVE.** `small_reserve_NEGATIVE`: an extra bill above the reserve closes financing after every
history. With no reserve one unit does it.

**Remaining gaps.**

- No reserve saves financing from a cut, since a cut destroys the reserve itself.
- The sizes of the extra bills are known and bounded by `R`. A bill nobody expected is in
  `CompleteLoopSurprise` and `CompleteLoopReplan`.
- The reserve is a rule, not a vote. There is no equilibrium with no last date here.
- A cut and an extra bill do not come on the same date.
