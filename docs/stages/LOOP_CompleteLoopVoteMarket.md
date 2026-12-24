# Production as an input: output, rent and wages at given capital and capacity

Module: `CompleteLoopVoteMarket.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved
- `Mkt` names what the votes need from production: output, compute rent, demand for
  compute, and the shares of capital, compute and labour, as functions of capital
  and capacity.
- `MktReg` states what the votes ask of that production side.
- `fixedL_reg`: the core's production, with labour fixed and compute rationed, meets
  all of `MktReg`, given `P.α + P.γ < 1`.
- Facts from `MktReg` include `rn_le`, `rn_cont` and `uc_le_marginal`: bounds and
  continuity of the rent, and a lower bound on what another unit of compute adds.

## What is assumed
- In `MktReg`: output rises in both inputs and falls per unit of capital, and below
  demand it is `bs K * C ^ g` with `g < 1`.
- The rent is what compute's share leaves after running cost, and is positive exactly
  when capacity binds.
- Labour's share `ω` may be less than `1 - α - γ`, the rest being the cost of work;
  the shares satisfy `α + γ + ω ≤ 1`, with each share positive.

## What fails
- No NEGATIVE in this file.

## Where it stops
- Output does not depend on who pays the levy. With chosen hours this needs labour's
  part of the levy to be a head charge.
- This file names conditions on production and checks one case; it proves no vote
  equilibrium by itself.
