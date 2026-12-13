# Stage 1046: StochasticExistence (stochastic multi-household equilibrium)

File: [`formal/StochasticExistence.lean`](../../formal/StochasticExistence.lean) (5 audited declarations; imports Mathlib, `ContingentOwnership`, `BeliefPrices`, `NegishiHetero`, `OverlapHeteroExistence`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Log households with shares `θ i` of output and a common belief; state claims cost `π s / Y s`.

**Results.**

* `budget_exact`: the allocation `θ i Y s` costs each household exactly its endowment share.
* `clears`: it exhausts output in every state.
* `equilibrium_efficient`: it is the `θ`-weighted risk-sharing optimum of Stage 1045.

**Built on.** Stage 749 (`a3_hetero_749`), Stage 490 (`overlap_490`), Stages 597 and 1043.

Status: **PARTIAL. PROVED for the exchange economy above; existence for the dynamic stochastic economy with production and saving is OPEN**.

## Not claimed

Existence with production, saving and shocks together.


Update (Stage 1108): production and saving under shocks are now covered with log utility and full depreciation. The saving share `α β` is pinned by the stochastic Euler equation for every kernel. Optimality over all plans and `δ < 1` stay OPEN.
