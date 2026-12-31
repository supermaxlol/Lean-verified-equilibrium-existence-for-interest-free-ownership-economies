# General non-parametric governance, single-peaked menus, and constitutional persistence

Module: `formal/GeneralGovernanceAndPersistence.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

This module establishes Module 3 of the General Theory of Productive Ownership (`docs/roadmap/GENERAL_OWNERSHIP_THEORY.md`). It lifts institutional ballot existence, multidimensional cycling, dynamic class-share ordering, two-date charter irreversibility, and capital-levy wage incidence beyond CRRA preferences and Cobb-Douglas technologies.

## Main results

- `single_peaked_unbeaten_exists` and `multidimensional_ballot_cycling_NEGATIVE`: for any finite electorate, any weighted voting rule with `1 / 2 ≤ quota` and positive total weight, and any finite nonempty ordered menu, single-peaked preferences admit a constructive weighted-median unbeaten policy `m*`, whereas dropping ordered single-peakedness on a three-package multidimensional menu destroys existence (`MenuBeats` cycles).
- `nonparametric_above_stays` and `nonparametric_charter_irreversibility`: in any dynamic productive-ownership economy (including CES, Leontief, or multi-sector concave production) whose saving transitions preserve strict cross-class and weak all-pair per-labour-unit ordering, class `G` remains strictly above its labour share at every date `t` (`ℓ i < x_t i`) and `univ \ G` strictly below (`x_t j < ℓ j`), locking both claims-weighted (`majorityRule`) and headcount (`headsCharter`) constitutions against reversal at any future date `T`.
- `general_capital_levy_lowers_wages`: for any neoclassical production technology (including arbitrary-elasticity CES) with strictly decreasing marginal product of capital `mpk` and strictly increasing gross wage `wage` on `(0, ∞)`, raising the steady-state capital tax share `τ_1 < τ_2 < 1` at stationary discount pin `(1 - τ) * mpk K = r_star > 0` strictly reduces steady-state capital `K_2 < K_1` and gross wages `wage K_2 < wage K_1` (`witness_general_governance`).

## Prior literature and scope boundaries

Generalizes Black (1948) weighted-median voting, Chamley-Judd steady-state capital-tax incidence, and Barbera-Jackson (2004) constitutional self-stability to non-parametric productive-ownership economies. Per-labour-unit saving monotonicity is stated as an abstract structural property of homothetic saving transitions rather than derived for non-homothetic preferences.
