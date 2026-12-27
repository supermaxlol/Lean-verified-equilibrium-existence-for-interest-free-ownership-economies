# Loans with a fixed interest, with real shocks and no last date

Module: `CompleteLoopFixedForever.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

This is a comparison. The core has no loan with a fixed interest. Here households may also lend and owe a payment
that is the same at every shock. The question is whether the core's economy still has an equilibrium then, with
risk, closures and votes.

## PROVED

- `fixed_small_limits`: technology, patience, labour, the bound on the levy and a bound on closures in a row give one band
  for capital and one `ε > 0`. They serve every finite set of shocks and its tree with no last date, and every limit on
  what is due up to `ε` times a household's least labour. For each there is a vote equilibrium with claims,
  loans and a price for the loans at every node (`CompleteLoopFixedLoan.VoteEqX`). Loans add up to zero. All are paid, at every shock.
- `fixed_limit`: how it is reached. Equilibria on trees cut at later and later dates have a limit. The dislike of loans,
  the top on lending, the smoothing of ballots and the part of labour shared alike go away together with the last date.
- `vote_of_limit`: the limit is a vote equilibrium. Best plans and the slopes of the ballots are enough for it.
- `price_pos`: where financing is open a loan has a price above zero.
- `interest_ge_worst`: if somebody lends at a node, the return on claims is no better than the interest at one of the next nodes.
- `no_free`: no plan within the limits eats as much as a best one everywhere and more somewhere.

## What this says

A loan with a fixed interest does not break the core's economy when the limits on it are small. The payment does not
move with the harvest, so the one who owes carries that risk. Votes go with claims, and a loan gives none.

## Limits

- With every limit at zero this gives back the core (`CompleteLoopFixedLoan.zero_is_core_fixed`). So the theorem alone does not show that
  anybody owes. That is `CompleteLoopFixedUsed.somebody_owes`.
- The limit is on what is due, not on the goods borrowed now. It is so small that it can be paid from pay alone after
  every shock. So nobody fails to pay, and what happens after a failure is not treated here.
- `ε` is above zero, but its size is not worked out.
- The interest is a comparison only. Nothing in the core uses it.
