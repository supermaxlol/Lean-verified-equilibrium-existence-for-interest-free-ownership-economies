# Stage 866 — OwnershipAMMAndConsensus (interest-free CFMM secondary-share liquidity and Aumann attester consensus)

Status: PROVED

File: [`formal/OwnershipAMMAndConsensus.lean`](../../formal/OwnershipAMMAndConsensus.lean) (8 audited declarations; imports Mathlib; ported and adapted from `PaperLib.Probability.Finance.MarketMaker` and `PaperLib.Probability.AumannAgreement`, The PaperLib contributors, Apache 2.0 license, with CFMM liquidity and attester consensus bridges). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

## Why this stage

Provides an interest-free automated market maker (CFMM / CPMM) model for secondary equity-share liquidity alongside Aumann's agreement theorem for common-prior claim attesters.

## Proved

- **CFMM/CPMM reserve-grid execution and slippage** (`ConstantFunctionMarketMaker.buyRateAt_succ_eq_sellRateAt`, `marginalRate_cpmmPriceGrid`, `buyRate_cpmmPriceGrid`, `sellRate_cpmmPriceGrid`).
- **Aumann agreement & no-common-knowledge limit** (`aumann_agreement`, `exists_counterexample_without_common_knowledge`).
- **Liquidity & consensus bridges** (`interest_free_cfmm_liquidity_duality`, `attester_common_knowledge_consensus_and_limit`): prove positive reserves, positive zero-borrowing buy/sell quotes, and exact adjacent-tick buy/sell duality for CFMM pools; and bundle Aumann consensus under common knowledge with the 3-state counterexample showing persistent posterior disagreement without common knowledge.

## Not claimed

- Consensus without a common prior or without common knowledge of posteriors, or zero slippage on finite trades.
