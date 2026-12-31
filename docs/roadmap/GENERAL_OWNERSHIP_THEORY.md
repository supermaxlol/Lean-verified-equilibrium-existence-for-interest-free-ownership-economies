# Roadmap: General Theory of Productive Ownership and Complete Core Closure

Author: Shehzad Ahmed
Date: 29 December 2026

## Purpose

This document sets out the ten-part mathematical programme that turns the repository from a parametric macro-compute benchmark into a general axiomatic economic theory of productive ownership, while closing the four remaining endogenous gaps in the infinite-horizon core.

Every positive theorem in this programme pairs its structural axioms with formal `NEGATIVE` counterexamples. When dropping any axiom breaks equilibrium existence, efficiency, or survival, the conditions are sharp mathematical boundaries rather than arbitrary modelling restrictions.

---

## Part I: Four Closures of the Infinite-Horizon Core

Before and alongside the general axiomatic lift, four targeted closures complete the self-contained infinite-horizon core (`VInf`) so no economic or institutional coordinate remains ad hoc.

### Core Closure 1: Full positive curvature (`σ > 0`) and unified self-governance
- **Curvature completion (`CoreBelowLogAble.lean`, `CoreAllPositiveCurvature.lean`):** Extend `0 < σ < 1` from all-working households (`CoreBelowLogForever`) to non-working owners with `β_j (1 - δ)^(1 - σ_j) < 1` and heterogeneous profiles mixing `0 < σ_i < 1`, `σ_j = 1`, and `σ_k > 1` in one economy (closing item 50 without qualification).
- **Joined self-governing tuple (`CoreSelfGoverningLoop.lean`):** Join endogenous levy-size and reserve voting (`CompleteLoopLevySize`) with two-date and multi-date foreseen constitutional stability (`CoreForesight`, `CoreLaterVotes`) at a single infinite-horizon equilibrium tuple. Households choose the institutional budget, reserve, tax incidence, productive investment, and voting charter inside one model.

### Core Closure 2: State-only Markov equilibrium reproduction (`CoreMarkovEquilibrium.lean`)
- In `CoreThreeRepos.lean`, equilibrium plans `z(n)` and `a_j(n)` still read full shock histories `n : IHist S`.
- Construct a compact state space `S = (K, C, x, inst, s)` and prove existence of a stationary Markov-perfect productive-ownership equilibrium policy `Γ*(S)` whose induced path satisfies `S(t + 1) = T(S(t), Γ*(S(t)))` and characterizes membership in the recursive viability kernel (closing item 70).

### Core Closure 3: Unified productive-ownership flagship economy (`CoreUnifiedFlagship.lean`)
- Join `CoreOneEconomy.lean` (multi-sector input-output stocks, steady skill and population growth, overlapping family generations) with `CoreClaimsForever.lean` (irreversible capital and endogenous secondary-market equity claim prices `q_t` carrying real dividends and capital gains).
- Anchor the three flagship papers directly to machine-checked theorems and historical baselines:
  1. *Dynamic General Equilibrium with Productive Ownership and Endogenous Governance* (versus Arrow-Debreu 1954 dated claims and Metzler 1951 / Khan-Mirakhor 1988 equity models).
  2. *Heterogeneous Beliefs, Overlapping Claims and Productive Investment* (Stages 489, 490, 504).
  3. *Ownership Distribution, Institutional Power and Constitutional Persistence* (versus Chamley-Judd capital taxation and Barbera-Jackson 2004 self-stable constitutions).

### Core Closure 4: Open-world mixed-regime survival (`CoreSovereignTrade.lean`)
- Build on `CoreMixedRegime.lean` to couple a domestic `VInf` productive-ownership economy to outside non-ownership economies and chokepoint nodes (foreign-currency fixed debt, world input/export prices, and interruptible imported inputs with domestic fallback or stockpile capacity).
- Prove `foreign_debt_squeeze_NEGATIVE` (unhedged foreign fixed-currency debt or unbuffered essential-input cutoffs break domestic equilibrium or force charter surrender) and `sovereign_trade_loop` (exact domestic reserve, fallback, and equity-settlement conditions under which the domestic ownership economy trades for higher output in normal states and survives arbitrary external cutoffs forever without losing charter autonomy).

---

## Part II: Six-Module General Economic Theory (`GeneralOwnershipTheory`)

To remove dependence on CRRA functional forms, Cobb-Douglas production, scalar goods, and two-slider ballots, six flagship modules establish the general non-parametric theory and embed the existing 2,124-module library as its calibrated canonical instance.

### Module 1: `formal/GeneralOwnershipEconomy.lean`
**Axiomatic Multi-Good, Multi-Sector Dynamic Productive-Ownership Existence**
- **Primitives:**
  - Arbitrary finite commodity space `G` (`ℝ^G_+`), finite households `I`, finite productive sectors/assets `K`, and shock tree `S`.
  - General household period/tree utilities `U_i : (G → ℝ) → ℝ` satisfying continuity, strict monotonicity, and concavity (no CRRA functional form).
  - General sectoral production correspondences/functions `F_k` satisfying closedness, convexity/concavity, free disposal, and bounded inactivity, with general multi-stock capital depreciation operators `Δ_k` (covering Cobb-Douglas, CES, Leontief, and input-output networks).
  - Endogenous spot commodity prices `p_t ∈ Δ(G)` and productive-claim prices `q_t ∈ ℝ^K_+` paying real net productive dividends `d_{k,t}` plus capital gains `q_{k,t}`, with zero primitive interest-bearing loan contracts.
- **Headline theorems:**
  - `general_ownership_equilibrium_exists` (finite and infinite horizon via uniform compact bounds and diagonal Tychonoff limit).
  - Sharpness `NEGATIVE` suite: `nonconvex_technology_NEGATIVE`, `zero_survival_endowment_NEGATIVE`, `unbounded_closure_run_NEGATIVE`, `flat_boundary_desirability_NEGATIVE` proving each structural axiom is minimal.

### Module 2: `formal/GeneralWelfareAndDebtDichotomy.lean`
**Fundamental Theorems of Productive Ownership and the Debt Dichotomy**
- **Headline theorems:**
  - `ownership_first_welfare` and `ownership_spanning_iff`: necessary and sufficient spanning conditions under which productive-ownership claims implement Pareto-efficient allocations across uncertain states and dates without debt contracts.
  - `debt_redundancy_vs_trade_iff`: exact characterization of when a fixed non-contingent claim has zero equilibrium trade versus positive risk-sharing trade under heterogeneous marginal rates of substitution.
  - `general_debt_overhang_dichotomy`: for arbitrary concave production technologies and monotone utilities, fixed-face liabilities exceeding the worst-state productive floor eliminate all competitive equilibria (`NEGATIVE`), whereas converting the same initial claims into proportional productive ownership restores equilibrium existence (`PROVED`).

### Module 3: `formal/GeneralGovernanceAndPersistence.lean`
**Non-Parametric Endogenous Institutions and Constitutional Persistence**
- **Primitives:**
  - Compact institutional policy menu `ℳ` (covering public/institutional funding size, factor/claim incidence, public capital rules, and charter amendments) and state-dependent collective choice rule `𝒲(x_t, ℓ_t)`.
- **Headline theorems:**
  - `governed_ownership_equilibrium_exists`: existence under single-crossing or order-restricted institutional menus with general concave utilities and production.
  - `multidimensional_ballot_cycling_NEGATIVE`: general Plott-McKelvey non-existence boundary when multidimensional institutional menus lack median/condorcet structure (generalizing `CoreNoSurvivor`).
  - `nonparametric_class_persistence` and `foreseen_constitution_stability`: generalization of ownership-share ordering and foreseen multi-date constitutional lock-in beyond Cobb-Douglas and CRRA, identifying how factor elasticity of substitution governs long-run capital-levy incidence.

### Module 4: `formal/GeneralMarkovReproduction.lean`
**General State-Only Law of Motion and Viability Kernel Equivalence**
- **Headline theorems:**
  - `general_markov_ownership_equilibrium`: existence of a state-only equilibrium transition rule `Γ*(S_t)` on the natural state `S_t = (K_t, x_t, m_t, s_t)` for general concave one-dimensional-menu or symmetric-class productive-ownership economies.
  - `general_viability_iff`: exact equivalence (`iff`) between non-empty equilibrium continuation from `S_0`, membership in `OpenWorldRecursiveViabilityLib`'s greatest viability kernel `Kern`, and the reproduction formula `S(t + 1) = T(S(t), Γ*(S(t)))`.

### Module 5: `formal/GeneralOpenWorldSovereignty.lean`
**Mixed-Regime Trade and Financial Coupling with Non-Ownership Economies**
- **Primitives:**
  - Domestic `GeneralOwnershipEconomy` trading `G` commodities and settling external accounts with non-ownership partners imposing world price vectors `p*_t`, fixed foreign-currency debt service `D*_t`, and stochastic supply/export chokepoints.
- **Headline theorems:**
  - `general_sovereign_viability_iff`: exact necessary and sufficient condition (domestic input-substitution or reserve buffer above the survival threshold, paired with zero unbacked fixed foreign-currency debt above worst-state export floor) for infinite-horizon equilibrium survival and domestic constitutional non-capture.
  - `external_debt_capture_NEGATIVE` and `chokepoint_starvation_NEGATIVE`: sharpness proofs when either boundary condition is violated.

### Module 6: `formal/CanonicalCoreEmbedding.lean`
**Formal Embedding of the Calibrated Macro-Compute Core**
- **Headline theorems:**
  - `complete_loop_is_general_ownership_economy`: formal instance proof that `CompleteLoopVoteTreeJoin` and `CoreJointTuple` satisfy every structural axiom of `GeneralOwnershipEconomy` and `GeneralGovernanceAndPersistence`.
  - Connects all quantitative yearly witnesses and sector/family/borrowing results of the 2,124-module repository directly to the general axiomatic theory.

---

## Execution Rules and Verification Discipline

1. **Branch discipline:** Build and test at most two active `closure-*` branches at a time via changed-module `draft-check`. Never push unverified Lean files or missing manifest/axiom entries to `main`.
2. **Release gate before `main`:** Every merge to `main` must include `evidence/axioms/<Module>.txt`, `docs/stages/CORE_<Module>.md`, and `evidence/verification-manifest.json`, and pass `python3 scripts/verify_release.py` with zero errors, zero warnings, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
3. **Strict authorship:** Every commit, header, and document carries `Shehzad Ahmed <shehzad0002@gmail.com>` exclusively.

---

## Status, 31 December 2026

Built and audited on the standard axioms only: `CoreMixedRegime`, `CoreSovereignTrade` (Core Closure 4), `GeneralOwnershipEconomy`, `GeneralWelfareAndDebtDichotomy`, `GeneralGovernanceAndPersistence`, `GeneralMarkovReproduction` (with Core Closure 2), `GeneralOpenWorldSovereignty` and `CanonicalCoreEmbedding` (Modules 1 to 6), extended on Module 1 by `GeneralOwnershipSequential`, `GeneralOwnershipClaimTrade` and `GeneralOwnershipTreeTrade`, and the mixed-curvature extension with non-working owners `CoreBelowLogAble` and `CoreMixedLog` (Core Closure 1a). Each stage note states its limits. In particular `GeneralOwnershipEconomy` is a finite-horizon theorem; the sequential module adds a finite dated-to-sequential budget bridge and infinite blocks with supplied shares, the claim-trade module adds a root claim market on a depth-one shock tree with supplied dividend bundles, and the tree-trade module adds a depth-two strip economy, sector best response, a boxed joint excess-demand fixed point, a box-nonbinding upgrade under `jointBoxLarge`, a cap-large nonbinding round under `sectorCapLarge` with uncapped sector optimality conditional on strict cap slack, a leaf goods market with derived positive leaf prices and exact leaf clearing under `hendowLeaf_pos`, and a Kakutani leaf join with endogenous leaf prices, exact clearing of all enlarged commodities and strip price inequalities. Named hypotheses remain: `jointBoxLarge`, `jointLeafBoxLarge`, `hendowLeaf_pos`, cap affordability, `sectorCapLarge` and strict cap slack where used; strip price equality with dividend value, resale, rebalancing, intermediate-node budgets, Euler equations, profit receivers, output buyers and investment suppliers, and an infinite-horizon limit remain open.

Added on this branch: the joined self-governing loop (`CoreSelfGoverningLoop`, Core Closure 1b) and the unified flagship economy (`CoreUnifiedFlagship`, Core Closure 3). Both modules have successful draft-check builds and separate stage notes. Their results remain subject to the assumptions and limits stated in those notes; no tagged release is created by these additions.
