# The household side for any path of returns and income shares

Module: `CompleteLoopVoteHouseholds.lean`. Label: **PROVED** for given paths (named limits below).
Author: Shehzad Ahmed.

The complete core keeps capital, returns and wages on one path. This file takes the household side out
of that path, so votes, hours or any other economy can use it. The inputs are the return on claims
`R_t` and the part `a_t` of household resources that is paid as capital income, undepreciated capital
included. Any depreciation rate is therefore allowed.

Households have CRRA utility with their own curvature and patience, starting claims and labour shares.
A household may start with no claims, if it has labour. The conditions (`BHyp`) are: every discounted
factor `β_j R_{t+1}^{1-σ_j}` is at or below one `k < 1`, `0 < a_t < 1`, and shares add up. No range for
capital or for `a_t` is assumed.

## The linear form

Let `u_t` be capital income over total wealth (capital income plus the value of future wages), and
`B_t` the wealth-weighted saved fraction. Claims clear exactly when
`u_t = a_t (1 - B_t + B_t u_{t+1})`. This is linear, so its solution is a series. The single chain writes
the same relation for `1/u_t`, where it is not linear and needs a cap. What is left to solve is one
number, `u_0`, which sets the starting wealth shares.

| Result | Content |
| --- | --- |
| `block_exists` | A solution exists for every pair of paths that meet `BHyp`. |
| `households_close` | On it (`BlockProps`): claims start at `x0_j K0` and clear; budgets; goods balance; human wealth is the convergent value of future net wages; consumption is positive; every whole plan beats every plan with the same start and budget and claims never negative, up to a tail that tends to zero. |
| `eq_usol` | Given `u_0`, the rest of the path is the series. |
| `one_chain_is_block` | Every equilibrium of `CompleteLoopOneChain` solves this household side, with the same capital and the same claims. |
| `no_borrowing`, `start_of_le` | Claims are never negative with one curvature, labour with the most patient, and `ℓ_j (u_0 - u_t) ≤ x0_j u_0`. A share of claims at least as large as the share of labour is enough. |
| `one_chain_no_borrowing` | The same for the single chain. Its own start condition uses the loose bound `gmax`, which is not needed here. |
| `impatient_worker_borrows` | A worker who saves at most a part `q < 1` of what another household saves has negative claims at some date. |
| `households_witness` | The return path `1, 4, 1, 1, …`, curvature 2, patience `1/4` and `1/9`, equal claims, all labour with the patient one. The income share starts at `10/17` and moves. At date zero resources are `17/10`, the worker consumes `1`, the owner `2/5`, and next capital is `3/10`, of which the worker holds `1/5` and the owner `1/10`. Nobody ever borrows. |
| `labour_with_impatient_NEGATIVE` | Drop only "labour with the most patient". Claims and labour are split equally, so the start condition holds on every solution. A solution exists, and on every solution the less patient household ends up with negative claims. |

## Reused

`CompleteLoopCRRADated` (`PathHyp`, `sOpt`, `z_rec`); `CompleteLoopOneChain` (`crra_plan_optimal`,
`crra_tail_tendsto`, `sOpt_eq`, `sOpt_mono`, `utilC`). The aggregate steps are stated again because the
single chain's versions are tied to an output function of capital alone.

## Named limits

- The paths are given. An economy uses this file by producing `R` and `a` from its own technology and
  matching its capital to `Kp`.
- `u_0` is not shown to be unique.
- Curvature one (log) is outside `PathHyp`.
- Rival plans cannot borrow. Without the conditions of `no_borrowing` a household's own plan may.
- The household takes both paths as given.
