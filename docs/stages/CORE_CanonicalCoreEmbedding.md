# Canonical embedding of the calibrated macro-compute core into the General Theory

Module: `formal/CanonicalCoreEmbedding.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

This module establishes Module 6 of the General Theory of Productive Ownership (`docs/roadmap/GENERAL_OWNERSHIP_THEORY.md`), connecting the 2,100-module calibrated macro-compute core (`CompleteLoop*` and `Core*`) directly to the non-parametric multi-good axioms of `GeneralOwnershipEconomy`.

## Main results

- `tangentExt`, `tangentExt_continuous`, `tangentExt_concave`, and `tangentExt_strictMono`: extends CRRA utility `crraUtility σ` below any positive consumption floor `d > 0` along its exact supporting tangent `u(d) + d^(-σ) * (c - d)`, proving global continuity, strict monotonicity, global `ConcaveOn ℝ Set.univ`, and exact agreement `tangentExt σ d c = crraUtility σ c` on `[d, ∞)`.
- `flat_horizontal_not_concave_NEGATIVE`: proves that horizontal flattening `crraUtility 2 (max c 1)` violates midpoint concavity on `ℝ`, demonstrating why tangent extension is mathematically required for global concavity.
- `coreToGeneral` and `complete_loop_embeds_in_general_theory`: constructs a formal functor mapping every `VoteBase D lbar` core economy into `GeneralOwnership.Economy (Fin 1) I (Fin 1) T`, proving exact CRRA utility agreement above floor `d` and general productive-ownership equilibrium existence with strictly positive enterprise claim price `0 < q 0`, exact dividend exhaustion `∑_i div i 0 = q 0`, and core depreciation bounds (`yearly_core_embedding_witness`).

## Scope boundaries

The embedding functor maps arbitrary finite-horizon truncations `Fin T` of any `VoteBase` core economy into `GeneralOwnership.Economy`; infinite-horizon stochastic shock-tree limits and endogenous ballot transitions remain proved directly on `VInf` in `CompleteLoopVoteTreeJoin`, `CoreSelfGoverningLoop`, and `CoreUnifiedFlagship`.
