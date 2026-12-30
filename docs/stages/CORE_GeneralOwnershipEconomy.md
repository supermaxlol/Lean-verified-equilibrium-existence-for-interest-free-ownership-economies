# General axiomatic multi-good, multi-sector productive-ownership economy

Module: `formal/GeneralOwnershipEconomy.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

This module establishes Module 1 of the General Theory of Productive Ownership (`docs/roadmap/GENERAL_OWNERSHIP_THEORY.md`). It removes all CRRA utility and Cobb-Douglas technology assumptions, working over arbitrary finite commodity spaces `G`, finite households `I`, finite productive sectors `K`, and finite horizons `Fin T`.

## Main results

- `Economy.general_ownership_equilibrium_exists`: for arbitrary continuous, concave, strictly monotone utilities `U_i`, positive endowments `ω_i`, simplex ownership shares `θ_{i,k}`, compact convex net-output sets `Y_k` containing inaction with stock-investment-output decompositions `Y_decomp`, and continuous monotone concave multi-stock depreciation operators `Δ_k`, a zero-debt productive-ownership equilibrium exists with dated and spot simplex prices, non-negative sector claim values `q_k`, value-exhausting dividends `d_{i,k} = θ_{i,k} * q_k`, household optimality, commodity clearing, and complementary slackness (`witness_general_ownership`).
- `ProdEconomy.production_ownership_equilibrium_exists`: derives compact convex net-output sets `pathSet` directly from closed-graph convex production correspondences `Φ_k(s, inv)` under bounded investment and output, proving equilibrium existence with explicit multi-good capital accumulation `s(t + 1) ≤ Δ_k(s(t)) + inv(t)` (`witness_production_ownership`).
- Sharpness `NEGATIVE` suite: `nonconvex_technology_NEGATIVE` and `nonconvex_production_NEGATIVE` show non-convex technologies destroy equilibrium or graph convexity; `zero_survival_endowment_NEGATIVE` forces zero consumption under inaction; `flat_boundary_desirability_NEGATIVE` breaks budget exhaustion; and `unbounded_investment_NEGATIVE` destroys compactness of the net-output set.

## Prior literature and scope boundaries

Built directly on Gale-Nikaido-Debreu competitive existence (`ArrowDebreuGeneral`), this module isolates the exact structural axioms under which productive equity claims finance multi-good production without primitive loan contracts. Infinite-horizon non-parametric limits, shock-tree contingent spot trade, and secondary share-trading markets remain open extensions outside this finite-horizon foundation.
