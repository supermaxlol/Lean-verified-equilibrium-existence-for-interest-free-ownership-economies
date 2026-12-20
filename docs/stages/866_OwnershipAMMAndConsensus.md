# Stage 866 — OwnershipAMMAndConsensus (interest-free CFMM secondary-share liquidity and Aumann attester consensus)

Status: PROVED

File: [`formal/OwnershipAMMAndConsensus.lean`](../../formal/OwnershipAMMAndConsensus.lean) (10 audited declarations; imports Mathlib; ported and adapted from `PaperLib.Probability.Finance.MarketMaker` and `PaperLib.Probability.AumannAgreement`, The PaperLib contributors, Apache 2.0 license, with CFMM liquidity and attester consensus bridges). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Provides an interest-free automated market maker (CFMM / CPMM) model for secondary equity-share liquidity alongside Aumann's agreement theorem for common-prior claim attesters.

## Proved

- **CFMM/CPMM reserve-grid execution and slippage** (`ConstantFunctionMarketMaker.buyRateAt_succ_eq_sellRateAt`, `marginalRate_cpmmPriceGrid`, `buyRate_cpmmPriceGrid`, `sellRate_cpmmPriceGrid`).
- **Aumann agreement & no-common-knowledge limit** (`aumann_agreement`, `exists_counterexample_without_common_knowledge`).
- **Liquidity & consensus bridges** (`interest_free_cfmm_liquidity_duality`, `attester_common_knowledge_consensus_and_limit`): prove positive reserves, positive zero-borrowing buy/sell quotes, and exact adjacent-tick buy/sell duality for CFMM pools; and bundle Aumann consensus under common knowledge with the 3-state counterexample showing persistent posterior disagreement without common knowledge.

## Not claimed

- Consensus without a common prior or without common knowledge of posteriors, or zero slippage on finite trades.

## Witness and NEGATIVE (backfill)

Added in this backfill round: `interest_free_cfmm_liquidity_duality_witness` applies `interest_free_cfmm_liquidity_duality` by name at `M = AMMCore.cpmmMarketMaker 1`, grid `G = ⟨1, fun j => (j.val : ℝ) + 1⟩`, interval `j = ⟨0, _⟩`; `interest_free_cfmm_liquidity_duality_NEGATIVE` keeps the same pool with `AMMCore.IsCFMM M` retained, dropping the single named hypothesis `[AMMCore.IsReserveGrid G]` (constant grid `⟨1, fun _ => 1⟩`, `strictMono_grid` fails), where the buy rate is `0`, not positive. **Name mismatch flagged:** the formal header (Contents item 3) calls this bridge `interest_free_cpmm_price_duality`, but the actual declaration is `interest_free_cfmm_liquidity_duality`; the note already used the actual name. Qualified `#print axioms` lines were added for both new declarations (audited count 8 → 10). No existing statement was weakened or changed. **Label mismatch flagged:** the formal header carries no `Status:` label, so the note label **PROVED** cannot be aligned to a formal-header label; it is left unchanged and not upgraded.
