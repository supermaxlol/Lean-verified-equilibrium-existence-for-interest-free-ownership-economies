# Wages paid on a measured output, when the measure is wrong

Module: `CorePayFromReading.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

In `CompleteLoopWitness` goods are handed out from readings of output, but what a household earns is its part of the **true** output. Here wages are paid on the reading. The reading at a node is `(1 + e)` times output, and the error `e` may
differ by node and by history. Claims get what is left.

The main fact is a simple one. **A wrong reading of wages is a shift of the levy between work and claims.** Work gets `(ω (1 + e) - (1 - t) λ) Y` and claims get `(α - t λ - ω e) Y`. These are the core's own parts, with the split `t` moved to `t + ω e / λ`.
What it buys is that the core's results hold for pay from a reading, as long as the errors are smaller than the levy.

## Who bears a wrong reading

The gap goes between two sides: those who are paid on the reading, and those who get what is left. Here work is paid on the reading and claims get what is left.

- A reading too high takes from claims and gives to work. A reading too low does the opposite.
- The Witness's safe rule never reads too high (`safe_err`). So under this rule of pay, its shortfall falls on work, and claims gain it. If claims were paid on the reading and work got what is left, it would fall on claims (`mirror`).
- Goods can't be missing. The return on claims is worked out last, from the goods that are there. So each claim has capital behind it, also after a reading that is too high (`Books`).

## PROVED

- `same_economy`: the outcomes are the same, both ways. A plan is an outcome with wages paid on the reading exactly when the same plan, with the split moved by `ω e / λ`, is an outcome of the core with the ballot's range moved as far. With no error it is the core (`no_error`).
- `undo_iff`: when a ballot can undo an error. Voters know the reading, so they can move the split back, but only inside the ballot's range. **Where the split is already at the end that the error pushes against, no ballot undoes it.**
- `pay_from_reading`: an equilibrium with votes, shocks, closures and no last date, for every pattern of errors that are `Small`, with the accounts at every node.
- `confirmed_pay`: wages paid on the Witness's safe reading, when `4 ε ω` is at most the levy times the room below the ballot's range.
- `pay_with_bills`: the same with the institution's bills, cuts and reserve. The levy is paid in true goods, so the institution's path does not change. One bound on the errors serves every node, because the levy is never below one administration.
- `left_pos_iff`: the exact size of an error at which claims can still get something at a date.
- `small_errors_witness`, `safe_pay_witness`, `bills_witness`: yearly numbers. With a levy of 2% that may be split between a quarter and three quarters, readings may be 0.8% wrong at every node.

## NEGATIVE

- `too_large_NEGATIVE`: if the overpaid wages at the first date are not below all that claims could get there, there is no equilibrium. Whoever only owns has nothing to eat.
- `young_NEGATIVE`: in numbers. In a young economy with one unit of capital, a first reading that is 62% too high, or more, leaves no equilibrium. The number is `153/248`, and it is exact for that date (`young_exact`).

## Limits

- **The errors are small**: they have to fit in the levy and in the room that the ballot leaves on both sides (`Small`). So there are none at a node without a levy. **Larger errors are OPEN**, up to the size where claims get nothing. The limit comes from two conditions of
  the core, that the split of the levy is not below zero and not above one.
- **The error is a part of output, set before compute is chosen.** An error that is a fixed amount of goods would change what one more unit of compute is worth, and would not carry over to that ballot.
- The errors after each history are given, and people know them as they know the shocks. Nobody learns, and nobody disputes a reading.
- Only wages are paid on the reading. The levy, running cost and new compute are goods, so they are true amounts.
- Between the small errors and the size in the NEGATIVE nothing is said about all dates together.
- Who reads, and why they read true, is in `CompleteLoopHonestReader`.
