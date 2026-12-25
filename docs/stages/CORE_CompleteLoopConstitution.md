# The rules chosen before the first date

Module: `CompleteLoopConstitution.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

In `CompleteLoopVoteTreeJoin.complete_no_last_date` the voting rule, the range of the
split on the ballot and the levy rule are given. Here people choose them, once, before
the first date. What they choose between are whole economies with no last date.

A **charter** is a voting rule (weights and quota), a range for the split of the levy, and
a levy rule. People, technology and shocks are the same under every charter. A charter is
allowed when it keeps the fixed limits (`Within`): `VoteBase`, levies of at most `lbar` of
output, closures at most `k` in a row. Then it has a vote equilibrium with no last date.

## What is known and what is new

That a quota of at least `1 - 1 / m` rules out cycles over `m` options, and that less does not,
is a known result about votes (Greenberg 1979, "Consistent majority rules over compact sets of
alternatives", Econometrica 47; Nakamura 1979, "The vetoers in a simple game with ordinal
preferences", International Journal of Game Theory 8). `in_every_group`, `some_stands` and
`small_quota_NEGATIVE` prove the finite case here.
`AmendmentCycles.supermajority_stable_choice` has another condition: nobody can be left out.

New is what the core adds: every allowed charter has an equilibrium with no last date, its
worth to each household is a finite number, and a charter stands whatever outcome
people expect under each charter.

## PROVED

- `worth_of_best`, `outcome_worth`: the discounted expected utility of every household over
  the endless future is a finite number in every outcome, also for an owner who never
  works. So whole economies can be ranked by a number, and no overtaking is needed.
- `charter_stands`: one choice, made once before the first date, over a finite list. Let there be
  `m` allowed charters, and let the first constitution, with
  its own weights and quota, decide between them at the first shares. If its quota is at
  least `1 - 1 / m`, some charter is beaten by no other. This holds for **every** way to pick
  one outcome for each charter, so it holds whatever people expect each charter to
  bring. With two charters a simple majority is enough, and with three it takes two
  thirds.
- `charter_keeps_itself`: no constitution from outside is needed when the charters give the
  same weights to votes and each has a quota of at least `1 - 1 / m`. Each charter decides
  on its own replacement by its own rule, and some charter keeps itself.
- `in_proportion_agree`: when every household holds the same part of the claims as of the
  labour, and patience and curvature are the same, everybody ranks the charters the same
  way. The best one stands under any constitution.
- `charter_witness`: yearly numbers and real shocks, two households, three charters: votes by
  claims, votes by work, and votes by claims with a larger levy. The first two lead to
  different economies: at the first date the whole levy falls on wages under the first
  and on claims under the second. One household, one vote, and two thirds to carry.

## NEGATIVE

- `small_quota_NEGATIVE`: for every number `m ≥ 2` of options and every quota from zero to
  below `1 - 1 / m`, there are `m` voters with one vote each and finite worths under which
  each option is beaten by another. So `1 - 1 / m` can't be lowered in the theorem that
  reads worths only. The worths here are given numbers. Whether the core itself can
  bring such worths is OPEN.

## Limits

- The choice is made once, before the first date. Changing the voting rule later is not here.
- The first constitution is given in `charter_stands`. `charter_keeps_itself` does without one,
  for charters with the same weights.
- Where a charter has several outcomes, one is picked for each, and which charter stands
  may depend on the pick.
- To stand is not to win: that a charter beats all others is not claimed.
- Voters who are indifferent do not vote for a change.
- The other limits are those of `complete_no_last_date`.
