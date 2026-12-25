# What no allowed change of the levy rule can take away

Module: `CompleteLoopAmendFloor.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `floor_under_any_rule`: one set of numbers from the primitives serves every
  procedure of amendment, every law of shocks and every length. In every
  equilibrium in the band each household earns at least `yLow j` from work at
  every node, and consumes at least `cLow`, which is above zero.
- `exit_always`: at any node, with financing open or shut, a household may stop
  carrying claims, consume all that they bring there and live from its income
  afterwards, keeping the limits whatever gates a rule sets later.
- `exit_consumes`: a household that leaves still consumes at every node.

## What is assumed

- The two limits of `CompleteLoopAmend.Keeps` stay out of reach of every
  amendment: a largest levy, and covering a failed repair.
- Every household has some labour (`0 < D.ℓ j`), the unit cost `u` is
  non-negative, and the starting institution is viable.
- No shock is a cost surge; chances are non-negative and add to one; the
  starting rule and every amended rule stay in `Keeps`.

## What fails

- `floor_NEGATIVE`: drop the largest levy. A levy as large as labour's share,
  put on labour, leaves nobody any income from work.
- `shut_gate_NEGATIVE`: the right to leave is not a right to stay whole. Behind
  a shut gate a household cannot even keep the claims it brought in.

## Where it stops

- The income floor does not depend on the date; the consumption floor falls
  with the chance of a node and with its date.
- `exit_always` takes returns and incomes as given, and is about one household
  leaving, not all of them leaving together.
- The two limits themselves are assumed out of reach of the procedure; who
  guards them is OPEN in this file. The tree is finite, and shocks to the
  running costs of the institution are left out.
