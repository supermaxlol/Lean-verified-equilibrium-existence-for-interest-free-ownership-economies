# Endogenous claim trade on a depth-one shock tree

Module: `formal/GeneralOwnershipClaimTrade.lean`. Label: **PROVED as stated, PARTIAL as general Module 1**. Author: Shehzad Ahmed.

This module adds a genuine root claim market for productive-ownership shares on a depth-one shock tree, built by composing competitive equilibrium on an extended commodity space. Initial holdings and dividend bundles are supplied primitives.

## Main results

- `ClaimEconomy.claim_trade_equilibrium_exists`: for a finite economy with one root node and child shock nodes, households trade claim holdings `alpha i k` at the root before the child shock is known, jointly with root consumption, in one root budget. Claim prices `q k`, root spot prices `p g`, root consumption `x i`, and holdings `alpha i k` are derived from `ArrowDebreu.Economy.competitive_equilibrium` on the extended commodity space `G ⊕ K`. Conclusion: positive root and claim prices with joint normalisation, non-negative consumption and holdings, budget exhaustion with initial claim value and claim purchases, joint optimality over consumption and holdings, exact root-goods clearing, exact claim clearing `∑ i, alpha i k = 1`, child consumption equal to child endowments plus the full sector dividend bundles in kind, and zero aggregate net claim purchases.
- Root measurability is by type: chosen holdings have no child-node argument, so the same holdings pay dividends in every child.
- Witness `witness_claim_trade`: two households, one sector, two child shocks, one good, initial holdings one half each; applying the headline by name and joint optimality forces holdings `(0, 1)`, so trade volume is positive and holdings differ from initial holdings. No unique price is claimed.
- Sharpness: `theta_sum_NEGATIVE` shows that if initial holdings sum to one half instead of one, exact clearing, budget exhaustion and a positive claim price cannot hold together, because aggregate budgets leave half the claim value unpaid.

## Scope boundaries

Dividend bundles `div k d` are supplied primitives and are not derived from a sector production choice at endogenous child prices. There is no child spot market, no borrowing across child nodes, no resale after the root, no issuance, and no capital-gain leg. Production link, deeper trees with rebalancing at intermediate nodes, endogenous child prices, and iteration to an infinite horizon remain open. The leak table in the module header records each paid item and each absent receiver.
