# A best plan with no last date is unique

Module: `CompleteLoopPlanUnique.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

- PROVED `plan_unique`: at given returns, incomes, closures and positive chances, two plans
  that keep the limits, consume a positive amount everywhere and catch up with
  every plan that does are the same plan. Utility is CRRA and strictly concave, so
  at a node where they consume different amounts half of each would be better, by
  an amount that later dates never take back.
- PROVED `vote_plans_unique`: two vote equilibria with the same votes, capital and
  capacity at every node have the same claims for every household.

This is about one household at given numbers. It does not say that the numbers
themselves are the only ones possible.
