# Sequential ownership: finite production bridge and infinite blocks

Module: `formal/GeneralOwnershipSequential.lean`. Label: **PROVED as stated, PARTIAL as general Module 1**. Author: Shehzad Ahmed.

This module extends Module 1 of the General Theory of Productive Ownership (`docs/roadmap/GENERAL_OWNERSHIP_THEORY.md`) in two directions: a finite sequential budget bridge for the general production economy, and an infinite sequence of finite production blocks with valuation identities. Holdings are supplied shares; there is no endogenous claim market in this module.

## Main results

- `prod_sequential_equilibrium`: feeds a `GeneralOwnership.ProdEconomy` over dates `Fin T` into a `SeqEconomy I K (Fin T) G` with net-output set `flatten '' pathSet`, capital-call bound `cap`, and funded-call affordability. It derives per-date budgets (not one budget over all dates), per-date clearing, production maximising total dated value, recovery of the stock, investment and output tuple behind each sector net-output path, per-date budget exhaustion from strict monotonicity, and complementary slackness from aggregate exhaustion. Per-date dividends can be negative at a capital-call date; no sign is claimed.
- `infinite_sequential_shock_valuation`: an infinite sequence of finite blocks `SeqEconomy I J D G`, with supplied shares constant across blocks and utility bounded on nonnegative bundles, yields an equilibrium with per-node budgets and clearing, positive owner wealth at every node, discounted optimality via `InfiniteSequential.summable_disc`, and aggregate dividend identities.
- Valuation layer: `claimValue_summable` and `claimValue_recursion` prove that `claimValue` is summable for `beta` in `[0, 1)` and satisfies the discounted recursion, and `value_eq_sum_vd` ties `nodeValueSum` to total dated value. The recursion is a valuation identity that cancels by definition; nobody trades at `claimValue`.
- Witness `infinite_sequential_shock_valuation_witness` applies the infinite headline to a two-household, one-sector, two-node economy and forces unit output and unit node values.
- Sharpness: `claimValue_NEGATIVE_beta_one` shows the valuation series diverges at `beta = 1`; `aggregate_nodeDividend_NEGATIVE_share_sum` and `share_sum_leak_example` show that holdings summing to a value other than one leave part of sector node value without a receiver.

## Scope boundaries

Holdings are supplied and are renamed shares, not chosen portfolios; there is no shock tree, no parent node, no filtration measurability, and no ex ante trade. Stock resets every block: no production, storage, saving or claim trade links one period to the next. There is no resale receiver, no buyer at `claimValue`, and no capital gain. The finite bridge is not an equivalence theorem between dated and sequential equilibrium; no converse is proved. Portfolio choice, claim trade, issuance, capital gains and endogenous share dynamics remain open extensions.
