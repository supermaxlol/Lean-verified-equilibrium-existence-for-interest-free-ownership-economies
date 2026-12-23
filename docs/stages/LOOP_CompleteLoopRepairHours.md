# The complete chain with chosen hours and no last date

Module: `CompleteLoopRepairHours.lean`. Label: **PROVED**, with the gaps named below. Author:
Shehzad Ahmed.

Households choose claims and hours on a tree of shocks with no last date. Repair can fail and close
financing. The whole chain holds at every node. Votes are the one part that is not here.

| Result | Content |
| --- | --- |
| `HoursOn`, `chain_hours_on` | The links at a node of any tree, for feasible plans that clear the market. The next repair works exactly when the dues collected at the node pay for it. |
| `hours_tight` | Existence with the levy that leaves nothing over, however likely a failure is, with the levy split by use. |
| `hours_react`, `hours_bounded` | The same for any levy that covers the next shock after a failure, and for any rule with few closures in a row. |
| `hours_rare` | Any levy rule, when failures are rare enough for `ClosureRare`. |
| `often_hours_witness` | Yearly numbers, a cut three dates out of four, a levy of 0.75% of output on wages that goes to 1.5% after a failure. Both households work at every node. |
| `flat_hours_witness` | A flat levy and a cut with chance `1/4`. |

**NEGATIVE.** `hours_levy_NEGATIVE`: without room in pay for the levy some household has no feasible
plan. `planned_levy_NEGATIVE`: a levy reckoned at the old hours collects less than planned, and the
repair fails.

**Remaining gaps.**

- The rate on wages is the same at every node. Only the part paid by labour share reacts.
- Compute capacity is free. It is the same at every node, costs nothing and never wears out.
- The levy is a share of output, and votes do not set it yet.
- `hours_tight` leaves out a surge in costs. Every shock has a positive chance after every history.
- Every household has some ability, curvature is above one, and wealth does not change hours.
- Best means catching up. Uniqueness is not claimed.
