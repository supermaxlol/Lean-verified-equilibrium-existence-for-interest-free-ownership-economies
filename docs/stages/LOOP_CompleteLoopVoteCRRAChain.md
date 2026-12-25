# The milestone chain with votes, CRRA households and any depreciation

Module: `CompleteLoopVoteCRRAChain.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `block_eq`, `Kp_eq`, `Fj_eq5`: a vote equilibrium solves the household side of
  `CompleteLoopVoteHouseholds`, with the same capital, and claims are the vote weights' shares of
  it.
- `vote_chain5_closes`, `vote_chain5_exists`: an equilibrium exists, and at every date on it the
  milestone chain holds — events, evidence, recognition, what each household owes, financing, the
  compute market, incomes, budgets, optimal plans, ownership, governance, the institution, and goods
  balance.
- `fixed_labour_clears`: with labour fixed, output is the core's rationed output and the compute
  market clears at the rent.
- `split_vote_is_utility_vote5`, `invest_vote_is_utility_vote5`: a household prefers an option
  exactly when it gives more CRRA lifetime utility at the coming returns.
- `split_top5`, `split_bottom5`: the levy goes to capital income or to wages, depending on whether a
  decisive coalition holds more labour or more claims.
- `owners_keep_scarce5`, `workers_build_full5`, `full_meets_demand5`: decisive owners leave compute
  short and keep a rent; decisive workers build until it is gone, if the rent can pay.

## What is assumed

- `CHyp` for the CRRA vote economy; continuous voting weights for existence; upkeep given by `lamI u
  x0 d` from a viable institutional start `x0`; a vote equilibrium `IsVoteEq5` for
  `vote_chain5_closes`.
- `owners_keep_scarce5` also asks `(α + γ) g < γ`: owners gain less than a unit of compute costs
  once demand is met. With labour fixed `g = γ`, and this is `α + γ < 1`.

## What fails

No NEGATIVE in this file.

## Where it stops

- This is a chain of its own, not a corollary of `one_chain_milestone`: there output depends on
  capital alone and capacity is fixed.
- `fixed_labour_clears` is stated with labour fixed.