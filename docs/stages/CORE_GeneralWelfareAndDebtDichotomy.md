# General welfare, proportional spanning, and the debt-versus-ownership dichotomy

Module: `formal/GeneralWelfareAndDebtDichotomy.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

This module establishes Module 2 of the General Theory of Productive Ownership (`docs/roadmap/GENERAL_OWNERSHIP_THEORY.md`). All theorems hold for general multi-good commodity spaces and arbitrary convex production sets without CRRA preferences or Cobb-Douglas production functions.

## Main results

- `concave_ownership_efficient_equilibrium`: every multi-good productive-ownership economy with continuous, concave, locally non-satiated utilities and compact convex production sets admits a debt-free Pareto-efficient equilibrium with value-exhausting non-negative dividends and strictly positive prices on desired goods.
- `proportional_spanning_iff` and `proportional_ray_unique`: generalizes proportional equity spanning (Stages 266, 275, and 281) to arbitrary finite state-commodity spaces `S` and arbitrary positive-ray-homogeneous utilities `U_i = c_i * U_0`, proving both necessary-and-sufficient optimality and converse uniqueness of `x_i = α_i • Z`.
- `fixed_claim_redundant_at_spanning` and `fixed_claim_trades_under_mrs_gap`: proves that any no-arbitrage fixed-debt or derivative contract is redundant (`z_i = 0` optimal, zero Pareto gain) at a complete productive-ownership equilibrium, whereas under incomplete sequential markets a strict gap in marginal valuations makes positive fixed-claim trade strictly Pareto-improving.
- `ad_debt_overhang_NEGATIVE`, `seq_date_debt_overhang_NEGATIVE`, and `ownership_conversion_restores_both`: unpayable fixed physical debt eliminates all Arrow-Debreu equilibria (and single-date illiquidity eliminates all credit-free sequential equilibria despite abundant later wealth), while converting debt into any funded productive-ownership share matrix restores both equilibria (`general_dichotomy_witness`).

## Scope boundaries

Proportional spanning requires common ray-homogeneous base preferences `U_0`, while `ownership_conversion_restores_both` uses funded capital-call bounds on the sequential leg (`SequentialEconomy`). Infinite-horizon non-parametric default and renegotiation games remain separate questions.
