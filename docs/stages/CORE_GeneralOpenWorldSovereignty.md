# General open-world productive-ownership equilibrium and mixed-regime sovereignty

Module: `formal/GeneralOpenWorldSovereignty.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

This module establishes Module 5 of the General Theory of Productive Ownership (`docs/roadmap/GENERAL_OWNERSHIP_THEORY.md`). It couples a general multi-good, multi-sector `GeneralOwnership.Economy` (with arbitrary continuous, concave, strictly monotone utilities and compact convex domestic production sets) to outside non-ownership trade partners without CRRA or Cobb-Douglas assumptions.

## Main results

- `coupleExternalTrade` and `general_open_world_equilibrium_exists`: any domestic `GeneralOwnership.Economy G I K T` trading through a compact convex autarky-inclusive external net-trade correspondence `Y_ext` admits a zero-debt open-world equilibrium with dated and spot simplex prices, non-negative domestic enterprise claim values `q_dom k`, exact domestic dividend exhaustion without foreign equity dilution, non-negative external trade surplus `q_ext`, and multi-good market clearing (`witness_general_open_world`).
- `open_world_cutoff_survival_iff`: under complete external cutoff (`y_ext = 0`), a multi-good subsistence floor `sub : I → Fin T → G → ℝ` is achievable by a feasible domestic allocation `(x, y)` if and only if domestic endowments plus some feasible domestic fallback production plan cover aggregate subsistence `∑_i sub i t g` in every dated commodity `(t, g)`.
- `external_fixed_delivery_squeeze_NEGATIVE` and `chokepoint_essential_good_starvation_NEGATIVE`: enforcing fixed external commodity debt deliveries above domestic endowment-plus-dividend capacity eliminates all open-world equilibria, and zero domestic endowment plus non-positive domestic fallback production in even a single essential commodity makes cutoff survival impossible regardless of abundance in other goods.

## Scope boundaries

External trade `Y_ext` models finite-horizon multi-good export-import correspondences and dated cutoff windows (`y_ext t = 0`). Infinite-horizon stochastic reserve-and-stockpile sovereign reproduction is paired in `CoreSovereignTrade`.
