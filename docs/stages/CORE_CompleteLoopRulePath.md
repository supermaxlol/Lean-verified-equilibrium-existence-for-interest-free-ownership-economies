# People choose how the voting rule changes over time

Module: `CompleteLoopRulePath.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopConstitution` lets people choose one voting rule for all dates. `CoreByPlace` lets the rule differ by node, but
the rules there are given. Here people choose the whole path: which rule and which ballot range is in force after each history.

A plan names one charter at each node, from a menu. It may depend on the shocks. The vote on plans is held once,
before the first date, and everybody foresees what each plan brings.

## PROVED

- `one_change_stands`: the choice is to keep the plan in force or to take one given change, for example from a date on. Both have an outcome, every worth is a finite
  number, and one half is quota enough: one of the two is not beaten by the other.
- `one_change_witness`: yearly numbers. Votes go by claims for ever, or by heads from date 10 on.
- `mix_allowed`: a plan that names allowed terms at every node gives data by node as the core allows. So any change at any node is allowed.
- `plan_outcomes`: every plan has an outcome, the complete loop with no last date.
- `outcome_worth`: in every such outcome each household's worth is a finite number.
- `options_stand`: the same vote on any finite list of economies of the core, whatever they differ in.
- `plan_stands`: with `p` plans on the table and a first vote whose quota is at least `1 - 1 / p`, some plan is beaten by no other. For
  a long list that is close to unanimity.
- `all_plans_stand`: the same for the list of all plans on the first `N` dates, where the terms in force at date `N` stay for good.

## NEGATIVE

- `date_by_date_NEGATIVE`: suppose that people instead vote at each node on the terms there, with the choice at other nodes given. With exact worths, two nodes and two
  sets of terms, every pair of choices is then changed at one of the nodes, by everybody and under every quota below one. The worths are given numbers. Whether the
  core itself brings such worths is OPEN.
- That is about choices for certain. `MarkovGovernance.mixed_stationary_equilibrium_exists` (Stage 1287) lets a draw decide between rules, and then a consistent
  choice exists. It has finitely many rules and given payoffs, so it does not cover saving, prices or shares that answer to
  the rule. Whether a draw gives a consistent choice in the core is OPEN.
- `CompleteLoopConstitution.small_quota_NEGATIVE`: with a smaller quota than `1 - 1 / p` plans can beat each other in a circle.

## Limits

- **The promise is kept.** The vote is held once, before the first date, and nobody can reopen it. That people would still want the plan when a later date
  comes is not claimed.
- The levy rule and the shocks are the same in all plans.
- An outcome is picked for each plan. If a plan has more than one, which stands can depend on the pick.
- To stand is not to win: that a plan beats all others is not claimed.
