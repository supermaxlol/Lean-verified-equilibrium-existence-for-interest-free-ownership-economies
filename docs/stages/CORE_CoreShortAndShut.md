# One outcome when compute is short and financing is shut

Module: `CoreShortAndShut.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`CoreForgetsStart.one_outcome_with_closures` proves one outcome when financing may shut, and it does not ask for plenty of compute: compute only stays
above some number above zero. This file shows that its conditions are met by an economy in which compute **is** short where financing **is** shut.

## PROVED

- `one_outcome_short_shut`: the theorem for one economy, without the second start it was written for. Two outcomes in one band with the same split and
  the same path of compute are the same.
- `short_and_shut_witness`: yearly numbers, two households of unlike size, a levy of 1% or 2% by the toss of a coin. At the first node compute earns a rent
  and financing is shut. There is an outcome, and every other one in its band with the same path of compute is the same.

## Limits

- Short and shut meet at the **first node only** in the witness. A later shut node with short compute is covered by the theorem, and not shown here.
- The path of compute is the same by hypothesis. The vote on new compute need not settle it: it can end in two ways, on two dates
  (`CoreTwoAnswers`) and with no last date (`CoreTwoAnswersForever`).
- People are in proportion: one patience, one curvature, first claims in proportion to labour. `CoreOneWhenUnlike` has two cases in which they differ.
