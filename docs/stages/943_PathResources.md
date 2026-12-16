# Stage 943: PathResources (resources balance at every date, from any holdings)

Status: PROVED

File: [`formal/PathResources.lean`](../../formal/PathResources.lean) (5 audited declarations; imports Mathlib, `DepreciationWage`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 927 checked the goods market only at the stationary state. This stage checks it at every
date, for any capital holdings and any saving choices.

At a date, household `i` holds capital `k i ≥ 0`. Total capital is `K = ∑ k i > 0`. Output is
`Y = A K^α`. Each household earns the gross return `R(K) = 1 - δ + α A K^(α-1)` on its capital and
a wage `ℓ i · w(K)`, with `w(K) = (1 - α) A K^α` and labour weights summing to one. It then chooses
next-date holdings `k' i` and consumes the rest: `c i = R(K) k i + ℓ i w(K) - k' i`.

* `income_total`: total household income is `(1 - δ) K + Y`. Production pays out exactly what it
  makes, and the undepreciated stock comes back to its owners.
* `accumulation`: so for any choices, `∑ k' = (1 - δ) K + (Y - C)`. The capital identity is not
  assumed. It follows from the budgets.
* `net_income`: income net of the capital held is `Y - δ K`, net product.
* `path_accumulation`: along any path of holdings with positive total, the identity holds at every
  date.
* `share_simplex`: ownership shares `k i / K` lie in the simplex at every date.

So the goods market clears at every date by aggregation of budgets, with no stationarity.

## Not claimed

That the choices are optimal, or that consumption stays non-negative. Those are the household problem, not the accounting.
