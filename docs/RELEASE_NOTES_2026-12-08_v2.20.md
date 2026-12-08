# Release notes — 8 December 2026 (v2.20)

Extends v2.19 (701 modules, 4,885 audited declarations) with Stages 858–870 (13 modules, 91 audited
declarations). No earlier module is changed.

- Modules: 714 (was 701; 695 in v2.18). Audited declarations: 4,976 (was 4,885; 4,841 in v2.18).
- Fresh build: every new module was built in CI: `Build completed successfully`, 0 errors,
  **0 warnings**, no `sorryAx`, every audited declaration depending strictly on `propext`,
  `Classical.choice`, and `Quot.sound` only (`0` custom axioms, `0` megatheorems).
- Third-party attribution: Stages 858–866 include axiom-free Lean 4.35 ports of Apache-2.0
  `PaperLib` modules (The PaperLib contributors; full provenance in `NOTICE.md`), each extended
  with original ownership general-equilibrium bridge theorems.

## What is new

### Part A — Mathematical & Game-Theoretic Extensions with Ownership-GE Bridges (Stages 858–866)

| Capability added | Main proved theorems | Stage |
|---|---|---|
| Multidimensional certified equilibrium computation in Banach spaces and `ℝⁿ` | `radiiPolynomial_existsUnique_zero`, `certified_equilibrium_ball_of_radiiPoly`, `certified_symmetric_equilibrium`, `certified_two_state_log_crra_equilibrium` (exact irrational `q² + q - 3 = 0` witness) | 858 |
| Nonlinear Boyd–Wong contractions & monotone/cooperative orthant box convergence | `IsBoydWongGauge.existsUnique_fixedPoint`, `existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc`, `forward_ownership_boydWong_unique`, `positive_monotone_forward_box_convergence`, `cooperative_two_fund_return_convergence` | 859 |
| Supermodular competing-fund games, Topkis monotonicity & exact potential games | `exists_least_greatest_isNashEquilibriumOn_Icc`, `tendsto_simultaneousBR_of_unique`, `competing_funds_extremal_equilibria`, `competing_funds_unique_br_convergence`, `co_investment_funds_supermodular_and_potential` | 860 |
| Undiscounted (`β = 1`) average-reward reserve control via Dobrushin span contraction | `spanSeminorm_relBellmanOp_sub_le`, `exists_relBellmanOp_fixedPt_of_nullMeasurable`, `undiscounted_reserve_acoe_solution`, `two_regime_reserve_acoe_and_boundary` | 861 |
| General Borel Rothschild–Stiglitz convex order & Bell–Cover–Kelly zero-debt equity portfolios | `isConvexOrderLe_iff_forall_lipschitz`, `isLogOptimalPortfolio_iff_integral_div_le_one`, `supermartingale_compoundedPortfolioWealth_div`, `concave_utility_prefers_convex_order_smaller`, `kelly_equity_kuhn_tucker_and_numeraire` | 862 |
| Cooperative Core stability, Shapley value & Contribution-Based Allocation (CBA) for mutual funds | `nonempty_coreSet_of_isSupermodularGame`, `isEfficient_shapleyValue`, `exists_isCBAOptimal_of_singleton_nonneg`, `supermodular_fund_core_shapley_cba`, `majority_blocking_empty_core_limit` | 863 |
| Strategy-proof VCG / Clarke project allocation & Gale–Shapley investor–enterprise matching | `procurement_informationRent_nonneg`, `isDSIC_clarkePayment`, `isExPostIROn_clarkePayment`, `nonempty_stableMatchings`, `clarke_project_allocation_dsic_and_ir`, `investor_enterprise_stable_matching_invariance` | 864 |
| `α`-fair social welfare & indivisible share-lot EF1 / MMS fair division | `isMaxOn_alphaFairnessObj_iff_pos_and_forall_sum_le`, `equal_ownership_unique_alpha_fair_opt`, `indivisible_share_ef1_mms_separation` | 865 |
| Interest-free CFMM / CPMM secondary-share liquidity & Aumann attester consensus | `buyRateAt_succ_eq_sellRateAt`, `buyRate_cpmmPriceGrid`, `aumann_agreement`, `interest_free_cfmm_liquidity_duality`, `attester_common_knowledge_consensus_and_limit` | 866 |

### Part B — Four Remaining Pure-Math `ROADMAP.md` Open Items Closed (Stages 867–870)

| Open item from `docs/ROADMAP.md` | Resolution in v2.20 | Stage |
|---|---|---|
| Necessity of Stage 845's several-fund uniqueness bound `n_f L_f < m_f²` | **Resolved positively (bound NOT necessary):** proves several-fund returns `R ≥ 1` of Stage 834 are **unconditionally unique for every `n ≥ 0`** (`returns_unique_unconditional`, `multi_fund_unconditionally_unique`), monotone in inflows (`returns_monotone_in_inflow`), with an explicit witness violating Stage 845's bound (`49/9 < 500/3`) that still has a unique equilibrium (`stage845_bound_not_necessary_witness`). | 867 |
| Uniqueness for non-CRRA `LogPlusOverlap` (Stage 780) when `RRA > 1` | **Resolved negatively (exact sharp boundary at `RRA = 1`):** constructs an explicit `C¹` `LogPlusOverlap.Bonus` (`gRamp_bonus`, `gRamp_rra_gt_one`) where the single-household Law of Demand fails (`29/6936 > 0`, `logplus_single_household_law_of_demand_fails`) and a symmetric 2-household 2-state economy admits **three strictly distinct `LogPlusOverlap.GEq` equilibria** at exact rational prices `(1/2, 1/2)`, `(2/3, 1/3)`, and `(1/3, 2/3)` (`logplus_rra_gt_one_three_equilibria`, `logplus_rra_le_one_sharp_boundary`). | 868 |
| Cross-period perfect-foresight dynamics combining storage and endogenous ownership inheritance | **Closed (`PerfectForesightOwnershipPath`):** proves Kakutani existence of an unbounded multi-period perfect-foresight ownership–storage equilibrium over arbitrary finite horizons `T` (`perfect_foresight_equilibrium_exists`) with zero debt and zero forward sales, derives exact intertemporal storage and equity-inheritance Euler equations and backward no-bubble dividend valuation (`perfect_foresight_storage_euler`, `perfect_foresight_equity_euler`, `backward_fundamental_equity_value`), and proves global infinite-horizon optimality of the stationary equilibrium `v* = (β μ / (1 - β μ)) D` from non-negative equity and storage alone (`infinite_horizon_stationary_perfect_foresight`). | 869 |
| Deriving gross substitutes (Stages 842, 848) from household preferences | **Closed with exact sharp `σ = 1` boundary (`CESGrossSubstitutesBoundary`):** proves global CES utility optimality (`cesDemand_optimal`), derives `GrossSubstitutes.Homog`, Walras' law, and `GrossSubstitutes.GrossSub` endogenously for all heterogeneous `σ_i ≥ 1` (`cesExcess_grossSub_of_ge_one`) unlocking global `PFin` uniqueness (`ces_unique_equilibrium_on_PFin`), proves `GrossSub` fails for every `σ ∈ (0, 1)` (`ces_below_one_fails_grossSub`), and exhibits an exact rational `σ = 1/3` CES economy with three distinct normalised equilibria `(1/2, 1/2)`, `(1/9, 8/9)`, and `(8/9, 1/9)` (`ces_below_one_three_equilibria`). | 870 |
