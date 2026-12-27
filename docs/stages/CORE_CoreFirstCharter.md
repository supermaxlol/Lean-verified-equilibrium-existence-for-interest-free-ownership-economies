# The first charter decides

Module: `CoreFirstCharter.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

Take one town: the same people, technology, shocks and first claims. Some own and never work. The others work and start with nothing. Give the town one of two
voting rules at its start. People vote on who pays the levy at every node, and may vote on the voting rule again at every node.

## PROVED

- `first_charter_decides`, the main result. Under votes by claims the levy falls on work as far as the ballot allows, at every node, in every outcome. Under votes
  by heads it falls on claims, when the workers are more than half of the heads. Each rule keeps itself (`CoreRuleKeepsItself.KeepsItself`). So one town has
  two lasting orders, and the first voting rule alone selects between them. Real shocks, and cuts that shut financing.
- `workers_idle`: in every outcome the workers never save. No floor under capital is assumed. `gapNeeded` is the condition: a formula in people and
  technology for how much less patient a worker has to be than an owner.
- `workers_idle_on`: they would not save under any other path of splits either.
- `carried_is_worth`, `claim_worth`: what a claim is worth to somebody who carries one, and to a worker against an owner, closures included.
- `nothing_to_invest`: in a town nothing can be invested in compute under any share, so a rule matters through the split alone.
- `Town.outcome`: there is an outcome, from the core's existence theorem.
- `first_charter_witness`: one owner and two workers at yearly numbers, except the workers' patience.

## What it does not give

The charter changes who bears the levy and what people eat. **It does not change who owns.** The workers own nothing under either charter, because they are impatient and not because
of the rule. Nothing here says that a rule makes the rich richer.

## NEGATIVE

- `owners_most_heads_NEGATIVE`: when the owners are also more than half of the heads, both charters put the levy on work.

## How

At the first node where a worker saved, all claims would have come in with owners. So an owner eats well there against the worker. Later on the two can't get further
apart than fixed bounds, because a person of this kind always eats a fixed part of what it has. The owner may take one more claim there, and the worker one less. The
owner is so much more patient that both can't be content.

## Limits

- Workers have to be much less patient than owners. In the witness their patience is some number above zero, and it may be far below any yearly number. The
  condition is enough, not needed.
- Everybody has one curvature, and owners have one patience. Compute is plentiful and does not wear out.
- Another path of rules is judged by voters who take prices as given, with capital as it is. See `CoreRuleKeepsItself`.
- The levy's size and the ballot are the same under both charters. Who writes the first charter is not modelled.

## OPEN

- Workers who save, and owners who work. A small owner who works can gain from the other path by selling claims first.
