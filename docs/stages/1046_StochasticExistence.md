# Stage 1046: StochasticExistence (stochastic multi-household equilibrium)

File: [`formal/StochasticExistence.lean`](../../formal/StochasticExistence.lean) (8 audited declarations; imports Mathlib, `ContingentOwnership`, `BeliefPrices`, `NegishiHetero`, `OverlapHeteroExistence`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

Log households with shares `θ i` of output and a common belief; state claims cost `π s / Y s`.

**Results.**

* `budget_exact`: the allocation `θ i Y s` costs each household exactly its endowment share.
* `clears`: it exhausts output in every state.
* `equilibrium_efficient`: it is the `θ`-weighted risk-sharing optimum of Stage 1045.

**Built on.** Stage 749 (`a3_hetero_749`), Stage 490 (`overlap_490`), Stages 597 and 1043.

Status (aligned to the formal header, which states the block goal is PARTIAL): **PARTIAL**. Proved: the candidate allocation `θ i Y s` meets each budget at claim prices `π s / Y s`, exhausts output, and is the `θ`-weighted risk-sharing optimum. Not proved here: that each household chooses this allocation at those prices, so no equilibrium is shown in this module. Existence for the dynamic stochastic economy with production and saving is OPEN.

## Not claimed

Existence with production, saving and shocks together.


Update (Stage 1108): production and saving under shocks are now covered with log utility and full depreciation. The saving share `α β` is pinned by the stochastic Euler equation for every kernel. Optimality over all plans and `δ < 1` stay OPEN.

Alias composition (fix-brief round): `efficient_a3_composition` applies Stage 749's `a3_hetero_749` and `equilibrium_efficient` in one proof, with `efficient_a3_composition_witness` (one household/issue/state) and `efficient_a3_composition_NEGATIVE` (dropping `hθ`: `θ = 2` pays `6` against output `3`). `overlap_490` remains an alias not used in proofs. Household choice of `θ i Y s` at prices `π s / Y s` and existence with production, saving and shocks together remain OPEN; status unchanged (PARTIAL, as in the formal header). Witness and NEGATIVE were already in-file (`efficient_a3_composition_witness`, `efficient_a3_composition_NEGATIVE`), so this round changed only this note (label alignment; count verified 8).
