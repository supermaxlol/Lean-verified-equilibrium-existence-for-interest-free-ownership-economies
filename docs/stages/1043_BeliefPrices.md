# Stage 1043: BeliefPrices (heterogeneous beliefs and prices)

File: [`formal/BeliefPrices.lean`](../../formal/BeliefPrices.lean) (10 audited declarations; imports Mathlib, `BeliefComplete`, `HeteroFailurePricing`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Households with different beliefs; state claims priced at the wealth-weighted average belief over output (Stage 597).

**Results.**

* `pibar_common`: shared beliefs aggregate to themselves.
* `pibar_between`: the average belief lies between the extreme beliefs.
* `beliefs_move_prices` (NEGATIVE for invariance): different average beliefs give different prices at the same output.
* `wealth_moves_prices`: shifting wealth toward those who find a state likelier raises its price.

* `pibar_clears_composition`: `pibar_common` composed with Stage 597's `clears_597`, applied in the proof (not merely cited); witness with one household and one state; NEGATIVE drops shares summing to one (`θ = 2`) and the average belief is `6`, not `3`. PARTIAL integration: `representative_597` and `failure_premium_602` remain aliases not used in proofs.

**Built on.** Stage 597 (`representative_597`, `clears_597`), Stage 602 (`failure_premium_602`).

Status: **PROVED**.

## Not claimed

Learning and information (Programme 2).
