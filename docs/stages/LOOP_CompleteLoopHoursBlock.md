# Chosen hours joined to the household side

Module: `CompleteLoopHoursBlock.lean`. Label: **PROVED** for given paths. Author: Shehzad Ahmed.

The votes branch solves the household side for any path of returns and income shares, with labour fixed.
`CompleteLoopHoursMarket` clears one date's labour market. This module joins them. Households choose consumption,
hours and claims, and the levy on wages may change at every date. Compute rent that is not invested is paid to claims.

| Result | Content |
| --- | --- |
| `joint_plan_best` | If a consumption path is best at income from the best hours less their cost, no plan of consumption, hours and claims beats it. |
| `hours_join` | On any paths that meet `PHyp`, a solution whose claims add up to capital gives: cleared labour and compute markets, cleared claims, budgets with dues written out, dues that add up to the whole levy, goods balance with actual consumption, consumption above the cost of work, and a best whole plan for every household, up to a tail that tends to zero. |
| `join_exists` | A solution of the household side exists on every path that meets `PHyp`. |
| `join_no_borrowing` | Claims are never negative with one curvature, labour with the most patient, and each worker's share of claims at least its share of labour. |
| `hours_chain_is_join` | Every equilibrium of `CompleteLoopHours` is one case, with the same capital and claims and all compute rent used up. |
| `join_witness` | One economy whose dates are of three kinds in any order. The wage levy, the levy on capital income, the levy by labour share, capacity, rent and hours change by date. Capacity binds at the first kind and its rent is paid to claims. |
| `capital_not_held_NEGATIVE` | Drop only "claims add up to capital". Households then choose to hold more than the given capital, and the conclusions fail on every solution. |

## Assumptions

- `HReg` from `CompleteLoopHours`.
- `PHyp`: positive capital and capacity, `0 ≤ τ_t < 1 - α - γ`, `κ_t < α`, `η_t < (1 - α - γ - τ_t)/(1 + ψ)`, invested
  rent at most the rent there is, and returns that keep each household's discounted factor at or below some `k < 1`.
- In `hours_join`, claims add up to the given capital.

## Limits

- The paths are given. The existence of matching capital for a chosen levy or vote is not proved here.
- The levies on capital income and by labour share may be negative, which is a rebate.
- Wealth does not change hours. The preference rules it out.
- In the witness every household has the same patience and capital is constant.
