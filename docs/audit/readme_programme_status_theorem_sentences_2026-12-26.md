# README and PROGRAMME_STATUS sentences naming a theorem, checked against the theorem statement, 2026-12-26

Base: main `49bf9c62d12fd225103962d1f769b085b3c1f6a1`. Files: `README.md` (1,629 lines) and `docs/PROGRAMME_STATUS.md` (397 lines) at that commit. Both read whole.

## Scope and method

- A unit is a sentence (table rows split at sentence boundaries inside the row) containing a backticked name that resolves to a `theorem`/`lemma` declaration at 49bf9c62, plus one sentence whose backticked name resolves to nothing (README L189, wrong namespace). Theorem statements were read from the Lean source, unfolding the conclusion predicate where the statement is `∃ …, Complete/SectorLoop/IsEquilibrium/…` (fields checked, headers not used as evidence).
- Excluded as not naming a theorem: sentences naming only a module/file/axiom/variable. False positives removed: README L1601 `main` (branch), README L1020 and PROGRAMME_STATUS L240 `y` (variable), README L362 `H` (variable, sentence kept for its real theorem).
- EXACT = sentence (with its immediate bullet/row limits) matches the statement. LOOSE = true in direction but omits a material hypothesis/quantifier or abbreviates a defined conclusion. WRONG = asserts something the statement does not give, or the name does not exist. Every LOOSE/WRONG unit gets an exact replacement sentence.
- Not in scope, so not counted: claim sentences in a bullet whose theorem/module is named only in the bullet's first sentence, and stage-number-only claims. Those are numerous and unaudited here.

## Counts

- README.md units: 54
- docs/PROGRAMME_STATUS.md units: 29
- Total units: 83
- EXACT: 8
- LOOSE: 59
- WRONG: 16
- Check: 8+59+16 = 83 = 54+29.


## README.md


### README.md L23 — LOOSE

- Sentence: With no last date and uncertain shocks, there is an equilibrium in which households plan without borrowing, vote on who pays the institution's levy and on new compute, and every use of output is named at every date (`CompleteLoopVoteTreeJoin.complete_no_last_date`; chosen hours in `complete_hours`).

- Theorem: `CompleteLoopVoteTreeJoin.complete_no_last_date` formal/CompleteLoopVoteTreeJoin.lean:195; `CompleteLoopVoteTreeJoin.complete_hours` formal/CompleteLoopVoteTreeJoin.lean:235

- Why: VoteBase, levy≤lbar, closures≤k, hj, positive summing chances omitted; complete_hours only derives HoursAt from an assumed Complete, it does not give the equilibrium.

- New sentence: Under VoteBase, levy cost at most lbar, at most k closures in a row, positive summing chances and each household working or impatient with claims, there is a no-last-date Complete equilibrium (`CompleteLoopVoteTreeJoin.complete_no_last_date`); given such an equilibrium for the chosen-hours economy, `complete_hours` derives HoursAt at each node.


### README.md L23 — LOOSE

- Sentence: There is also one in which that vote changes how many hours people work, with no last date (`CompleteLoopHoursVoteJoin.hours_loop`) and for any finite number of dates (`CompleteLoopHoursVoteTight.split_votes_tight`).

- Theorem: `CompleteLoopHoursVoteJoin.hours_loop` formal/CompleteLoopHoursVoteJoin.lean:448; `CompleteLoopHoursVoteTight.split_votes_tight` formal/CompleteLoopHoursVoteTight.lean:403

- Why: hours_loop is at idleMarket/usedN (compute capped at demand under heaviest wage levy), SplitCore; finite version needs SplitBase, no costSurge, budget≤adminCost, 2·adminCost·u≤lbar.

- New sentence: Under SplitCore there is a no-last-date hours equilibrium with compute use capped at demand under the heaviest wage levy (`CompleteLoopHoursVoteJoin.hours_loop`), and under SplitBase with no cost surges and the stated budget/levy bounds a finite-horizon version for every T (`CompleteLoopHoursVoteTight.split_votes_tight`).


### README.md L23 — LOOSE

- Sentence: Lasting jumps in costs with no last date are covered, together with a reserve, since v2.37 (`CompleteLoopRepairLasting.lasting_no_last_date`).

- Theorem: `CompleteLoopRepairLasting.lasting_no_last_date` formal/CompleteLoopRepairLasting.lean:475

- Why: Lasting: each lasting jump doubles admin cost, passing jumps bounded by R, levy bound ((2^(N+1)·adminCost+R)·u≤lbar), VoteBase.

- New sentence: Under VoteBase and Lasting E g R N — at most N lasting jumps per history, each doubling admin cost, passing jumps at most R, with the stated levy bound — there is a no-last-date LastingComplete equilibrium with reserve R (`CompleteLoopRepairLasting.lasting_no_last_date`).


### README.md L85 — LOOSE

- Sentence: When compute is scarce at the start and wears out fast enough, all of it is in use and the rule never binds (`CompleteLoopHoursVoteCut.split_votes`).

- Theorem: `CompleteLoopHoursVoteCut.split_votes` formal/CompleteLoopHoursVoteCut.lean:1256

- Why: SplitBase/hj and W conditions (toVData, lab fixed, InfOK) omitted; conclusion is VoteEqI at market E plus cap≤demS at (1-tlo)lbar.

- New sentence: Under SplitBase and hj, for W with the split data, fixed labour and InfOK, there is a VoteEqI equilibrium at market E with cap at most demand at the heaviest wage levy (`CompleteLoopHoursVoteCut.split_votes`).


### README.md L104 — LOOSE

- Sentence: - **Named stocks of capital** (`CoreSectors.sector_loop`): sectors use each other's goods, each has its own stock, every stock has its owners, and each stock moves by its own wear and its own new capital.

- Theorem: `CoreSectors.sector_loop` formal/CoreSectors.lean:934

- Why: NetReg, lam>0, thi·lbar<sα, (1-tlo)·lbar<sω, VoteBase, levy/closure bounds omitted.

- New sentence: Under NetReg with lam>0, thi·lbar<sα N, (1-tlo)·lbar<sω N and the core VoteBase/levy/closure conditions, there is a no-last-date SectorLoop equilibrium with a named stock, owners and roll-forward for each sector (`CoreSectors.sector_loop`).


### README.md L107 — LOOSE

- Sentence: - **Stocks that wear at unlike rates** (`CoreWear.wear_loop`): use wears a stock as well as age, so each stock has its own rate at every node, borne by its own holders.

- Theorem: `CoreWear.wear_loop` formal/CoreWear.lean:210

- Why: νg<1 only (ν may be negative), plus sector_loop conditions; rate = δ + mend/stock.

- New sentence: Under the sector_loop conditions and νg<1 for each sector, there is a SectorLoop equilibrium for worn N ν in which each stock's wear rate at a node is δ plus its mending cost over its stock, borne by its holders in proportion to claims (`CoreWear.wear_loop`).


### README.md L110 — LOOSE

- Sentence: - **A shock that damages one stock** (`CoreHits.hit_loop`): a shock may damage one stock of capital and leave the others whole.

- Theorem: `CoreHits.hit_loop` formal/CoreHits.lean:250

- Why: damage x is arbitrary per stock subject to levy+Σx≤lbar, NodeData given; one-stock damage is only a special case.

- New sentence: Under the core conditions with NodeData given, for every damage pattern x≥0 with levy plus total damage at most lbar at each node there is a HitLoop equilibrium in which each stock loses and mends its own damage (`CoreHits.hit_loop`).


### README.md L114 — LOOSE

- Sentence: - **Firms that enter, leave and fail** (`CoreFirmLives.firm_loop`): each sector has many firms, and they come and go.

- Theorem: `CoreFirmLives.firm_loop` formal/CoreFirmLives.lean:475

- Why: F arbitrary finite (one firm per sector allowed); Lives requires sizes sum to 1 per sector, positive size only at skill q=1, damage≤b·size; histories are given, not derived entry/exit.

- New sentence: Under the hit_loop conditions, one equilibrium serves every given firm history satisfying Lives — sizes summing to one per sector, positive size only for best-technique firms, damage at most b times size — with FirmNode/FirmStep accounts at and between nodes (`CoreFirmLives.firm_loop`).


### README.md L114 — WRONG

- Sentence: A fixed cost, a least size or a better technique kept to one firm breaks it (`fixed_cost_NEGATIVE`, `least_size_NEGATIVE`, `better_firm_NEGATIVE`).

- Theorem: `CoreFirmLives.fixed_cost_NEGATIVE` formal/CoreFirmLives.lean:378; `CompleteLoopRepairTree.fixed_cost_NEGATIVE` formal/CompleteLoopRepairTree.lean:357; `CoreFirmLives.least_size_NEGATIVE` formal/CoreFirmLives.lean:394; `CoreFirmLives.better_firm_NEGATIVE` formal/CoreFirmLives.lean:350

- Why: fixed_cost: profit minus φ<0 at a FirmNode; least_size: only (live.card)·κ0≤stock; better_firm: only a plan with profit>B at q>1. None states the equilibrium breaks.

- New sentence: A fixed cost φ>0 makes every firm's profit net of φ negative at a FirmNode (`CoreFirmLives.fixed_cost_NEGATIVE`); a least size κ0 bounds the number of live firms by stock/κ0 (`CoreFirmLives.least_size_NEGATIVE`); and a firm with technique q>1 has a plan with profit above any given B at the stated prices (`CoreFirmLives.better_firm_NEGATIVE`).


### README.md L120 — WRONG

- Sentence: - **Growth** (`CoreGrowth.growing_loop`): skill and families grow at given steady rates, and capital passes every bound.

- Theorem: `CoreGrowth.growing_loop` formal/CoreGrowth.lean:881

- Why: GrowOK allows Γ·H=1, then capital band m0·G^t≤·≤M·G^t is bounded; also fixed hours, patience condition.

- New sentence: Under GrowOK (Γ,H>0, Γ·H≥1, growth-adjusted patience<1, fixed hours) and VoteBase, there is a growing equilibrium with capital and capacity in bands scaled by (Γ·H)^t, so capital passes every bound only when Γ·H>1 (`CoreGrowth.growing_loop`).


### README.md L122 — LOOSE

- Sentence: - **Goods that differ** (`CoreGoods.goods_loop`): households may want different baskets.

- Theorem: `CoreGoods.goods_loop` formal/CoreGoods.lean:608

- Why: GoodsReg and Mix s (tastes lean to capital goods), prod=fixedL, work=0 omitted.

- New sentence: Under VoteBase with prod=fixedL and work=0, for every GoodsReg basket system satisfying Mix s for the s in the conclusion, GoodsNode and BasketEq hold at the core equilibrium (`CoreGoods.goods_loop`).


### README.md L123 — LOOSE

- Sentence: - **Births and deaths inside families** (`CoreFamilies.families_loop`): claims pass inside the family at death.

- Theorem: `CoreFamilies.families_loop` formal/CoreFamilies.lean:598

- Why: PeopleOK, voting weights = claims, VoteBase omitted; parts are given data.

- New sentence: Under VoteBase with voting weights equal to claims, for every PeopleOK family system there is a FamilyLoop equilibrium in which each person's claims, income and consumption are its given part of its family's (`CoreFamilies.families_loop`).


### README.md L123 — EXACT

- Sentence: With no heirs, once financing has been closed for one date fewer than a life lasts, nobody holds any claim (`CoreShortLives.short_lives_NEGATIVE`).

- Theorem: `CoreShortLives.short_lives_NEGATIVE` formal/CoreShortLives.lean:113

- Why: Lives (L+1) + ClosedRow L gives sum of b over any finset not ≥m0>0, with b≥0 in Lives.


### README.md L126 — LOOSE

- Sentence: - **People who join with nothing** (`CoreNewcomers.births_loop`): somebody without a family can join with work and no claims, after any history in which financing is open at the date before.

- Theorem: `CoreNewcomers.births_loop` formal/CoreNewcomers.lean:1587

- Why: Joins A/lab are given data with shut/no-cost/no-vote/able conditions and NodeData; not any history.

- New sentence: Under VoteBase and NodeData, for given Joins data A/lab — labour summing to one, not rising after a closure, no labour/cost/vote before joining — there is a JoinLoop equilibrium (`CoreNewcomers.births_loop`).


### README.md L126 — LOOSE

- Sentence: Joining with neither work nor claims is not possible (`CoreNewcomers.born_with_nothing_NEGATIVE`).

- Theorem: `CoreNewcomers.born_with_nothing_NEGATIVE` formal/CoreNewcomers.lean:1530

- Why: requires A j n, lab j n=0, x0 j=0 at root, not present at parent; conclusion ¬∃ JoinAlloc.

- New sentence: If j is present at n, was not present at its parent (and x0 j=0 at the root) and lab j n=0, there is no JoinAlloc equilibrium (`CoreNewcomers.born_with_nothing_NEGATIVE`).


### README.md L131 — LOOSE

- Sentence: - **One economy with all three** (`CoreOneEconomy.one_economy`): one equilibrium with no last date has named stocks, steady growth, and people born and dying in families, who own a named part of every stock.

- Theorem: `CoreOneEconomy.one_economy` formal/CoreOneEconomy.lean:480

- Why: sector+growth+family conditions all omitted (NetReg, GrowOK, weights=claims, bounds).

- New sentence: Under NetReg, GrowOK, voting weights equal to claims and the core bounds, one no-last-date equilibrium satisfies Complete, GrowEq, and for every PeopleOK system OneEconomy and FamilyLoop (`CoreOneEconomy.one_economy`).


### README.md L134 — LOOSE

- Sentence: - **Labour, ballots and voting rules by place and date** (`CoreByPlace.by_place`): how much each household works, the limits of the ballot on the split and the voting rule may follow what has happened.

- Theorem: `CoreByPlace.by_place` formal/CoreByPlace.lean:97

- Why: lab/lo/hi/rl are given NodeData, nobody chooses them; VoteBase/bounds omitted.

- New sentence: Under VoteBase, for given NodeData labour, ballot limits and voting rule by node, there is a Loop equilibrium with incomes lab·wage and split in [lo,hi] at each node (`CoreByPlace.by_place`).


### README.md L134 — WRONG

- Sentence: Somebody who owns nothing and has no work at the first date can't be in the economy at that date (`CoreByPlace.no_work_yet_NEGATIVE`), but can join later with work.

- Theorem: `CoreByPlace.no_work_yet_NEGATIVE` formal/CoreByPlace.lean:152

- Why: theorem gives ¬∃c z a, placed VoteEq at all when x0 j=0 and root labour 0; joining later is not in this theorem.

- New sentence: If D.x0 j=0 and lab j at the root is 0, there is no placed VoteEq equilibrium at all (`CoreByPlace.no_work_yet_NEGATIVE`).


### README.md L144 — EXACT

- Sentence: - **The voting rule** (`CompleteLoopConstitution.charter_stands`): people make one choice, once, before the first date, from a finite list of `m` rules.

- Theorem: `CompleteLoopConstitution.charter_stands` formal/CompleteLoopConstitution.lean:365

- Why: setup sentence; quota/unbeaten conclusion is the next sentence and matches charter_stands.


### README.md L148 — LOOSE

- Sentence: - **A change that comes later** (`CompleteLoopRulePath.one_change_stands`): people vote once, in advance, on a dated change of the voting rule or the ballot, and everybody foresees it.

- Theorem: `CompleteLoopRulePath.one_change_stands` formal/CompleteLoopRulePath.lean:222

- Why: σ is an arbitrary node-by-node plan for two options, Terms.Fits, quota≥1/2; conclusion is one of two plans unbeaten, dated change is only a special case.

- New sentence: For two given node-by-node plans of Terms fitting D and a voting quota of at least 1/2, both plans have outcomes and at least one is not beaten by the other (`CompleteLoopRulePath.one_change_stands`).


### README.md L171 — LOOSE

- Sentence: - **From debt to ownership** (`CompleteLoopDebtToOwnership.path_loop`): old loans are frozen.

- Theorem: `CompleteLoopDebtToOwnership.path_loop` formal/CompleteLoopDebtToOwnership.lean:318

- Why: face≥0, g∈[0,1), given T, VoteBase/InfOK; OnPath fields omitted.

- New sentence: Under VoteBase/InfOK, for face≥0, write-off parts g∈[0,1) and a given T, there is an OnPath equilibrium: pledged claims settle first, wage parts are paid to T, nobody overpays, and core incomes/rules resume after T+k (`CompleteLoopDebtToOwnership.path_loop`).


### README.md L237 — LOOSE

- Sentence: With technical change at the given rate `g` there is a balanced growth path (Stage 1028, `productive_ownership`, Stages 984–1028).

- Theorem: `EndToEnd.productive_ownership` formal/EndToEnd.lean:301

- Why: e.Valid and lam<1 omitted; BalancedGrowth is the defined detrended-stationary + convergence conjunction.

- New sentence: For a valid economy with lam<1, BalancedGrowth holds: a detrended stationary balanced-growth path at rate g exists and every growth equilibrium converges to it in detrended units (Stage 1028, `EndToEnd.productive_ownership`).


### README.md L355 — LOOSE

- Sentence: | **Integrated ownership economy (846)** | [`formal/IntegratedOwnershipEconomy.lean`](formal/IntegratedOwnershipEconomy.lean): `OwnershipEconomy.integrated_ownership_equilibrium`, `integrated_energy_ownership_equilibrium`, `strict_monotone_clearing`, `active_economy_witness` | Finite households `I`, goods `G`, dates `D`, enterprises `J`, competing funds `F`; unbounded consumption `x i ≥ 0`, voluntary fund holdings `h i ≥ 0`, endogenous `(p, v) ∈ PFin D G J d₀`.

- Theorem: `IntegratedOwnershipEconomy.OwnershipEconomy.integrated_ownership_equilibrium` formal/IntegratedOwnershipEconomy.lean:2404; `IntegratedOwnershipEconomy.integrated_energy_ownership_equilibrium` formal/IntegratedOwnershipEconomy.lean:2778; `IntegratedOwnershipEconomy.strict_monotone_clearing` formal/IntegratedOwnershipEconomy.lean:2847; `IntegratedOwnershipEconomy.active_economy_witness` formal/IntegratedOwnershipEconomy.lean:3289

- Why: row: clearing in integrated eq is ≤; exact clearing needs strict_monotone_clearing hypotheses; semistrict quasi-concavity hss omitted.

- New sentence: Under semistrict quasi-concavity, an integrated equilibrium exists with (p,v)∈PFin, optimal enterprises/funds/households and clearing inequalities (`OwnershipEconomy.integrated_ownership_equilibrium`, `integrated_energy_ownership_equilibrium`); exact clearing is the separate `strict_monotone_clearing` under its hypotheses, with witness `active_economy_witness`.


### README.md L356 — LOOSE

- Sentence: | **Ownership vs. debt, carry-over dynamics & efficiency boundary (847)** | [`formal/DynamicIntegratedEconomy.lean`](formal/DynamicIntegratedEconomy.lean): `integrated_equilibrium_debt_comparison`, `integrated_dynamic_path`, `integrated_first_welfare`, `integrated_date_budgets_inefficient` | Any Stage 846 equilibrium; infinite horizon `t : ℕ` with arbitrary non-negative physical storage `Λ` and endogenous fund-ownership inheritance (`μ ∈ [0, 1)`).

- Theorem: `DynamicIntegratedEconomy.integrated_equilibrium_debt_comparison` formal/DynamicIntegratedEconomy.lean:213; `DynamicIntegratedEconomy.integrated_dynamic_path` formal/DynamicIntegratedEconomy.lean:475; `DynamicIntegratedEconomy.integrated_first_welfare` formal/DynamicIntegratedEconomy.lean:520; `DynamicIntegratedEconomy.integrated_date_budgets_inefficient` formal/DynamicIntegratedEconomy.lean:727

- Why: debt comparison constructs an equilibrium (not any 846 equilibrium), π≥0 on later dates; dynamic path needs SQC, hStrong, Λ≥0, μ∈[0,1).

- New sentence: The named theorems construct an integrated equilibrium for the debt comparison (`integrated_equilibrium_debt_comparison`), an infinite-horizon path under SQC/strong-endowment/storage/inheritance conditions (`integrated_dynamic_path`), a first-welfare statement (`integrated_first_welfare`) and a date-budget inefficiency example (`integrated_date_budgets_inefficient`).


### README.md L356 — LOOSE

- Sentence: At equal expected investor payout, ownership never defaults and risk-averse operators prefer ownership while risk-averse investors prefer debt; First Welfare holds under aligned intertemporal shadow prices; `ineffEconomy` proves date-by-date budgets can fail Pareto efficiency. | No cross-period perfect foresight in `integrated_dynamic_path`; ownership does not dominate debt for risk-averse investors. |

- Theorem: `DynamicIntegratedEconomy.integrated_dynamic_path` formal/DynamicIntegratedEconomy.lean:475

- Why: first welfare needs monotonicity, positive prices, single-budget optimality, exact clearing; ineffEconomy is a definition and the theorem assumes an IsIntegratedEq tuple for it.

- New sentence: Under monotonicity, positive prices, single-budget optimality and exact clearing, no feasible reallocation weakly improves all and strictly improves one (`integrated_first_welfare`); and any IsIntegratedEq tuple for the defined ineffEconomy is strictly improved for both households by ineffSwap (`integrated_date_budgets_inefficient`).


### README.md L357 — EXACT

- Sentence: | **Secondary ownership liquidity & efficiency boundary (852)** | [`formal/OwnershipLiquidityEfficiency.lean`](formal/OwnershipLiquidityEfficiency.lean): `liquid_ownership_equilibrium`, `liquid_ownership_pareto_efficient`, `capitalized_liquid_efficient_witness` | Stage 846 economy extended by direct non-negative secondary equity holdings `s i j ≥ 0` (no shorting, no debt).

- Theorem: `OwnershipLiquidityEfficiency.liquid_ownership_equilibrium` formal/OwnershipLiquidityEfficiency.lean:997; `OwnershipLiquidityEfficiency.liquid_ownership_pareto_efficient` formal/OwnershipLiquidityEfficiency.lean:1620; `OwnershipLiquidityEfficiency.capitalized_liquid_efficient_witness` formal/OwnershipLiquidityEfficiency.lean:2041

- Why: scope fragment matches IsLiquidEq extension with s≥0.


### README.md L357 — LOOSE

- Sentence: Simultaneous equilibrium with exact clearing under strict monotonicity; Pareto efficiency derived endogenously under spanning and interior equity holdings, with a capitalized witness beating autarky for both households. | Two proved failures: inalienable future income (`inalienable_income_inefficient`) and incomplete state span (`incomplete_span_inefficient`). |

- Theorem: `OwnershipLiquidityEfficiency.inalienable_income_inefficient` formal/OwnershipLiquidityEfficiency.lean:2371; `OwnershipLiquidityEfficiency.incomplete_span_inefficient` formal/OwnershipLiquidityEfficiency.lean:2666

- Why: Pareto needs lw, spanning, interior, exact clearing, local nonsatiation, lw-optimal production; failures assume IsLiquidEq of the named economies.

- New sentence: Pareto efficiency holds under spanning, interior holdings, exact clearing, local nonsatiation and the stated shadow-price production optimality (`liquid_ownership_pareto_efficient`), with `capitalized_liquid_efficient_witness` beating autarky; any liquid equilibrium of inalienableEconomy/incompleteSpanEconomy is strictly improved by the named swap (`inalienable_income_inefficient`, `incomplete_span_inefficient`).


### README.md L358 — LOOSE

- Sentence: | **Cross-period perfect-foresight ownership path (869)** | [`formal/PerfectForesightOwnershipPath.lean`](formal/PerfectForesightOwnershipPath.lean): `perfect_foresight_equilibrium_exists`, `perfect_foresight_storage_euler`, `perfect_foresight_equity_euler`, `backward_fundamental_equity_value`, `infinite_horizon_stationary_perfect_foresight` | Arbitrary finite households/enterprises/goods and finite horizon; unbounded multi-period equilibrium with zero debt and zero forward sales, storage and ownership inheritance valued at actual future prices; stationary infinite-horizon price `v* = (β μ / (1 − β μ)) D` optimal among all non-negative paths. | No general perfect-foresight uniqueness; infinite-horizon result is the stated stationary log case. |

- Theorem: `PerfectForesightOwnershipPath.PFHorizonEconomy.perfect_foresight_equilibrium_exists` formal/PerfectForesightOwnershipPath.lean:1066; `PerfectForesightOwnershipPath.perfect_foresight_storage_euler` formal/PerfectForesightOwnershipPath.lean:1373; `PerfectForesightOwnershipPath.perfect_foresight_equity_euler` formal/PerfectForesightOwnershipPath.lean:1461; `PerfectForesightOwnershipPath.backward_fundamental_equity_value` formal/PerfectForesightOwnershipPath.lean:1501; `PerfectForesightOwnershipPath.infinite_horizon_stationary_perfect_foresight` formal/PerfectForesightOwnershipPath.lean:1592

- Why: clearing/share are ≤; Euler theorems are standalone two-date optimality implications; stationary case is log with βγ≤1, θ0>0, Σθ0=1.

- New sentence: The finite-horizon equilibrium has clearing and share inequalities (`perfect_foresight_equilibrium_exists`); the storage/equity Euler inequalities are standalone implications of two-date optimality (`perfect_foresight_storage_euler`, `perfect_foresight_equity_euler`, `backward_fundamental_equity_value`); and the stationary log case with βγ≤1 has v*=(βμ/(1−βμ))D optimal among the stated feasible paths (`infinite_horizon_stationary_perfect_foresight`).


### README.md L359 — LOOSE

- Sentence: | **CES gross-substitutes boundary (870)** | [`formal/CESGrossSubstitutesBoundary.lean`](formal/CESGrossSubstitutesBoundary.lean): `cesDemand_optimal`, `cesExcess_grossSub_of_ge_one`, `ces_unique_equilibrium_on_PFin`, `ces_below_one_fails_grossSub`, `ces_below_one_three_equilibria` | Heterogeneous CES households with every `σ_i ≥ 1`: homogeneity, Walras and strict gross substitutes derived from maximisation; exact global uniqueness on `PFin`. | `σ < 1` fails for every `σ ∈ (0, 1)`; `σ = 1/3` has three distinct normalised equilibria. |

- Theorem: `CESGrossSubstitutesBoundary.cesDemand_optimal` formal/CESGrossSubstitutesBoundary.lean:177; `CESGrossSubstitutesBoundary.cesExcess_grossSub_of_ge_one` formal/CESGrossSubstitutesBoundary.lean:305; `CESGrossSubstitutesBoundary.ces_unique_equilibrium_on_PFin` formal/CESGrossSubstitutesBoundary.lean:351; `CESGrossSubstitutesBoundary.ces_below_one_fails_grossSub` formal/CESGrossSubstitutesBoundary.lean:372; `CESGrossSubstitutesBoundary.ces_below_one_three_equilibria` formal/CESGrossSubstitutesBoundary.lean:426

- Why: uniqueness only for positive pv∈PFin with zero excess, ω,α>0; σ<1 failure is existence of one-household ω,α; homogeneity/Walras not in named theorems.

- New sentence: For ω,α>0 and σi≥1, CES excess demand is gross-substitutes (`cesExcess_grossSub_of_ge_one`) and at most one positive pv∈PFin clears (`ces_unique_equilibrium_on_PFin`); for each σ∈(0,1) some one-household ω,α fail gross substitutes (`ces_below_one_fails_grossSub`), and σ=1/3 has three normalised clearing prices (`ces_below_one_three_equilibria`).


### README.md L360 — LOOSE

- Sentence: | **Produced capital, zero outside endowments and reproduction (872–877)** | [`formal/ClosedProducedPath.lean`](formal/ClosedProducedPath.lean), [`formal/SelfReproduction.lean`](formal/SelfReproduction.lean), [`formal/ReproducibleFundedEconomy.lean`](formal/ReproducibleFundedEconomy.lean): `closed_equilibrium_exists`, `reproduction_path`, `no_reproduction`, `joined_economy` | Finite households, enterprises, goods and horizon; goods made from goods by a non-negative input-output matrix `A`; outside endowments may be zero at every date given survival (some enterprise can produce every good at every date); a pass-through fund in every date budget; productive `A` (Hawkins–Simon) gives a stationary reproduction path from one initial stock, with ownership prices carrying a residual return. | The finite-horizon equilibrium path is not proved to converge to the reproduction path; the reproduction path is an infinite-horizon stationary equilibrium (878) and can grow at a positive rate (879); enterprise capacity `Y` is a primitive. |

- Theorem: `ClosedProducedPath.PFClosedEconomy.closed_equilibrium_exists` formal/ClosedProducedPath.lean:620; `SelfReproduction.reproduction_path` formal/SelfReproduction.lean:133; `ReproductionEquilibrium.reproduction_path` formal/ReproductionEquilibrium.lean:106; `SelfReproduction.no_reproduction` formal/SelfReproduction.lean:173; `ReproducibleFundedEconomy.joined_economy` formal/ReproducibleFundedEconomy.lean:139

- Why: reproduction_path has no prices/ownership (constant stock x=Ax+c); ownership prices are a different unnamed theorem; joined_economy is fund+Leontief conjunction.

- New sentence: Under semistrict quasi-concavity and survival, a closed finite-horizon equilibrium exists (`closed_equilibrium_exists`); for productive A≥0 and c≥0 a constant stock x=Ax+c exists (`reproduction_path`), no such x exists under the stated q conditions (`no_reproduction`), and `joined_economy` joins the fund equilibrium with the Leontief conclusions.


### README.md L361 — LOOSE

- Sentence: | **Multi-household, multi-firm Arrow–Debreu & sequential GE without debt (261, 839–840)** | [`formal/ArrowDebreuGeneral.lean`](formal/ArrowDebreuGeneral.lean), [`formal/DynamicEconomy.lean`](formal/DynamicEconomy.lean), [`formal/SequentialEconomy.lean`](formal/SequentialEconomy.lean): `ArrowDebreu.Economy.efficient_equilibrium`, `DynamicEconomy.general_dynamic`, `SequentialEconomy.SeqEconomy.sequential_equilibrium` | Arbitrary finite `I, J, D, G`; compact convex production sets `Y j` (`0 ∈ Y j`); continuous semistrictly quasi-concave utilities.

- Theorem: `ArrowDebreu.Economy.efficient_equilibrium` formal/ExactClearing.lean:1103; `ArrowDebreu.Economy.efficient_equilibrium` formal/ArrowDebreuGeneral.lean:676; `DynamicEconomy.general_dynamic` formal/DynamicEconomy.lean:160; `SequentialEconomy.SeqEconomy.sequential_equilibrium` formal/SequentialEconomy.lean:610

- Why: efficient_equilibrium name is duplicated in ExactClearing.lean and ArrowDebreuGeneral.lean; nonsatiation hns omitted; utilities semistrict quasi-concave, not merely continuous.

- New sentence: Under semistrict quasi-concavity and nonsatiation, an Arrow–Debreu efficient equilibrium exists (`ArrowDebreu.Economy.efficient_equilibrium`, in both ExactClearing.lean and ArrowDebreuGeneral.lean), a dated version (`DynamicEconomy.general_dynamic`), and under semistrict quasi-concavity a sequential equilibrium (`SequentialEconomy.SeqEconomy.sequential_equilibrium`).


### README.md L362 — LOOSE

- Sentence: | **Uncapped heterogeneous CRRA overlapping-payoff markets (189)** | [`formal/CRRAOwnershipLimit.lean`](formal/CRRAOwnershipLimit.lean): `OwnershipLimit.nonnegative_initial_ownership_equilibrium` | Arbitrary finite households `H`, assets `J`, states `S`, heterogeneous curvatures `γ_i > 0`, nonnegative initial shares `a0 i j ≥ 0` (including initially assetless households), full column-rank payoffs.

- Theorem: `OwnershipLimit.nonnegative_initial_ownership_equilibrium` formal/CRRAOwnershipLimit.lean:154; `LogInfinite.H` formal/LogInfinite.lean:110

- Why: full column rank is not a hypothesis of the theorem; e>0, supply>0, Σi a0=supply are.

- New sentence: For e>0, a0≥0, supply>0 with Σi a0 i j=supply j, there are positive prices q, consumption c and holdings a satisfying IsEquilibrium (`OwnershipLimit.nonnegative_initial_ownership_equilibrium`).


### README.md L363 — LOOSE

- Sentence: | **Sequential incomplete-market GEI on event trees for all `γ_i > 0` (390, 574–579)** | [`formal/LowRiskEquilibrium.lean`](formal/LowRiskEquilibrium.lean): `LowRiskEquilibrium.crra_equilibrium_exists` | Arbitrary finite households `I` with any `γ_i > 0` (`< 1`, `= 1`, `> 1`), arbitrary finite event tree `Nd`, arbitrary finite assets `J` with nonnegative dividends and node-wise non-redundant trade mask.

- Theorem: `LowRiskEquilibrium.crra_equilibrium_exists` formal/LowRiskEquilibrium.lean:522

- Why: quantitative non-redundancy hinvM, π>0, e>0, ranked tree omitted.

- New sentence: Under a ranked event tree, nonnegative dividends, the quantitative non-redundancy bound hinvM, γi>0, π>0 and e>0, there are positive traded prices and holdings with exact asset/goods clearing and global optimality (`LowRiskEquilibrium.crra_equilibrium_exists`).


### README.md L364 — LOOSE

- Sentence: | **Arbitrary-horizon equilibrium path uniqueness (586)** | [`formal/GapBAllN.lean`](formal/GapBAllN.lean): `GapBAllN.unique_all_N` | Arbitrary horizon `N ≥ 1`, arbitrary finite household classes `m` with arbitrary patience profiles `B j > 0`, curvature `p > 1`, and every issuance level `e ∈ [0, ē]`.

- Theorem: `GapBAllN.unique_all_N` formal/GapBAllN.lean:399

- Why: π≥0 with positive sum, n j>0, ē≥0 omitted; uniqueness is for positive paths with Φ=0.

- New sentence: For N≥1, p>1, B j>0, π≥0 with positive sum, n j>0 and e∈[0,ē], at most one positive path satisfies Φ=0 (`GapBAllN.unique_all_N`).


### README.md L365 — LOOSE

- Sentence: | **Continuous SMD: strict quasi-concave existence vs. concave impossibility (647–648, 763, 849)** | [`formal/StrictRevealed.lean`](formal/StrictRevealed.lean), [`formal/ConcaveRevealed.lean`](formal/ConcaveRevealed.lean), [`formal/ConcaveSMDImpossibility.lean`](formal/ConcaveSMDImpossibility.lean): `StrictRevealed.rational_strict`, `ConcaveRevealed.decomposition`, `ConcaveSMDImpossibility.non_lipschitz_no_concave_decomp` | Finite goods `S` on price cap interior `Pε`; arbitrary finite consumer count `K` in the impossibility (`Fin 2`).

- Theorem: `StrictRevealed.rational_strict` formal/StrictRevealed.lean:210; `ConcaveRevealed.decomposition` formal/ConcaveRevealed.lean:352; `ConcaveSMDImpossibility.non_lipschitz_no_concave_decomp` formal/ConcaveSMDImpossibility.lean:787

- Why: rational_strict is one Flat consumer's strict optimality; decomposition needs Walras, bound, Lipschitz, large K; impossibility is the specific zWave on Fin 2 with monotonicity/Slater side conditions.

- New sentence: One Flat consumer strictly prefers its trade to any other budget-feasible bundle (`StrictRevealed.rational_strict`); a bounded Lipschitz Walrasian excess demand on Pε decomposes into finitely many continuous concave rationalisations for K large enough (`ConcaveRevealed.decomposition`); and the specific continuous zWave on Fin 2 has no finite concave rationalisation of the stated form (`ConcaveSMDImpossibility.non_lipschitz_no_concave_decomp`).


### README.md L366 — LOOSE

- Sentence: | **Stochastic control, ergodic recurrence & uniqueness boundaries (636, 850–851)** | [`formal/KnifeAtkinson.lean`](formal/KnifeAtkinson.lean), [`formal/LogShockUnboundedR.lean`](formal/LogShockUnboundedR.lean), [`formal/UniquenessBoundaries.lean`](formal/UniquenessBoundaries.lean): `KnifeAtkinson.path_dichotomy`, `LogShockUnboundedR.optimal_stationary_policy_unbounded_R`, `UniquenessBoundaries.multi_state_bound_sharp`, `UniquenessBoundaries.logplus_overlap_unique` | Any stationary ergodic integrable process (636); every finite shock bound `R ≥ 1` and `0 < β < 1` (850); every `γ > 0, k > 1` (sharp multi-state slope bound) and every finite `LogPlusOverlap` economy with `RRA ≤ 1` (851). | `LogShock` excludes ill-posed `(1 − κ) W ≥ 2` (Stage 762); `LogPlusOverlap` uniqueness does not cover `RRA > 1`. |

- Theorem: `KnifeAtkinson.path_dichotomy` formal/KnifeAtkinson.lean:223; `LogShockUnboundedR.optimal_stationary_policy_unbounded_R` formal/LogShockUnboundedR.lean:908; `UniquenessBoundaries.multi_state_bound_sharp` formal/UniquenessBoundaries.lean:169; `UniquenessBoundaries.logplus_overlap_unique` formal/UniquenessBoundaries.lean:726

- Why: path_dichotomy is an iff on the mean; logplus uniqueness is equal wealth and equal q only where held or c=0, under Bonus/RRA conditions.

- New sentence: For an ergodic integrable process, returns of partial sums to 0 a.e. iff the mean is 0 (`KnifeAtkinson.path_dichotomy`); the LogShock stationary policy is optimal under ShockR conditions (`LogShockUnboundedR.optimal_stationary_policy_unbounded_R`); the multi-state bound is sharp for γ>0,k>1 (`UniquenessBoundaries.multi_state_bound_sharp`); and LogPlusOverlap equilibria under Bonus/RRA conditions have equal state wealth and equal prices where held or c=0 (`UniquenessBoundaries.logplus_overlap_unique`).


### README.md L367 — LOOSE

- Sentence: | **Exact integer settlement & voluntary formation (213, 226)** | [`formal/PrimaryCRRAFormation.lean`](formal/PrimaryCRRAFormation.lean), [`formal/ConnectedPayoutPrice.lean`](formal/ConnectedPayoutPrice.lean): `PrimaryCRRAFormation.voluntary_formation_exists`, `IntegerPayouts.complete_certificate` | Arbitrary finite CRRA buyers (`γ_i > 0`) and exact integer minor-unit payouts after basis-point fees: fee plus owners conserved exactly, zero ownership pays zero, error `< 1` minor unit. | Declared ordered cumulative-quota rule; SQLite runtime persistence is tested, not kernel-proved. |

- Theorem: `PrimaryCRRAFormation.voluntary_formation_exists` formal/PrimaryCRRAFormation.lean:111; `IntegerPayouts.complete_certificate` formal/ConnectedPayoutPrice.lean:185

- Why: voluntary formation needs supply≤aggregate demand at floor; integer certificate needs bps≤10000, ws.sum>0.

- New sentence: If supply is at most aggregate demand at the floor price, a formation equilibrium exists (`PrimaryCRRAFormation.voluntary_formation_exists`); for bps≤10000 and positive total weight, integer settlement conserves the gross, pays zero weight zero, and meets the stated scaled error bounds (`IntegerPayouts.complete_certificate`).


### README.md L614 — EXACT

- Sentence: - **One end-to-end theorem (1024–1028).** `EndToEnd.productive_ownership` joins ten components for a valid economy with `λ < 1` (PARTIAL: saving share, fractions and incomes are given).

- Theorem: `EndToEnd.productive_ownership` formal/EndToEnd.lean:301

- Why: ten defined components, e.Valid, lam<1.


### README.md L822 — WRONG

- Sentence: - **Certified computation and convergence engines (858–859).** Radii-polynomial certification of exact equilibrium prices in `ℝⁿ` with error bounds and local uniqueness (`certified_equilibrium_ball_of_radiiPoly`), and Boyd–Wong nonlinear contractions plus global monotone/cooperative box convergence (`existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc`) applied to forward ownership dynamics.

- Theorem: `RadiiPolynomialCertifiedGE.certified_equilibrium_ball_of_radiiPoly` formal/RadiiPolynomialCertifiedGE.lean:762; `MonotoneBoxConvergence.OrthantCore.existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc` formal/MonotoneBoxConvergence.lean:1738

- Why: second theorem assumes fixed-point uniqueness huniq (not Boyd–Wong contraction) and only on box Icc a b; first is about an arbitrary map Z, equilibrium only if Z is excess demand.

- New sentence: Under the radii-polynomial bounds, a map Z has a unique zero in the closed ball with positive coordinates (`certified_equilibrium_ball_of_radiiPoly`); and a continuous monotone self-map of a box with a unique fixed point there has iterates converging to it from every start in the box (`existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc`).


### README.md L861 — LOOSE

- Sentence: - **Secondary ownership liquidity and its exact efficiency boundary (852).** Direct non-negative secondary equity trading (`s i j ≥ 0`, no shorting, no debt) inside Stage 846 proves a simultaneous equilibrium, exact clearing under strict monotonicity, and an endogenous First Welfare Theorem under spanning and interior holdings (`liquid_ownership_pareto_efficient`), with a capitalized Pareto-efficient witness beating autarky for both households.

- Theorem: `OwnershipLiquidityEfficiency.liquid_ownership_pareto_efficient` formal/OwnershipLiquidityEfficiency.lean:1620

- Why: equilibrium existence/exact clearing are other theorems; pareto needs the full hypothesis list in row 27.

- New sentence: Under spanning, interior holdings, exact clearing, local nonsatiation and shadow-price production optimality, a liquid equilibrium is Pareto efficient (`liquid_ownership_pareto_efficient`), and the capitalized witness beats autarky for both households.


### README.md L900 — LOOSE

- Sentence: Includes exact clearing under strict monotonicity (`strict_monotone_clearing`) and a concrete 2-household CARA witness (`active_economy_witness`) with positive contributions, 100% ownership acquisition at `v > 0`, positive reserves, positive certified claims and strict IC.

- Theorem: `IntegratedOwnershipEconomy.strict_monotone_clearing` formal/IntegratedOwnershipEconomy.lean:2847; `IntegratedOwnershipEconomy.active_economy_witness` formal/IntegratedOwnershipEconomy.lean:3289

- Why: later-date exact clearing is conditional on ownership clearing =1 and falL=0; strict monotonicity plus optimality/clearing inequalities assumed.

- New sentence: Under strict monotonicity and the stated optimality and clearing inequalities, prices are positive, budgets bind, date-d0 goods clear exactly, and later goods clear exactly if ownership clears fully and leakage is zero (`strict_monotone_clearing`); `active_economy_witness` is the concrete two-household witness with A=1, H=2/3, R=1/3 and strict IC gain<0.


### README.md L906 — LOOSE

- Sentence: Efficiency is pinned down sharply: Pareto efficient under aligned intertemporal shadow prices (`integrated_first_welfare`), and proved inefficient in general under date-by-date budgets via the concrete 2-household counterexample `ineffEconomy` (`integrated_date_budgets_inefficient`).

- Theorem: `DynamicIntegratedEconomy.integrated_first_welfare` formal/DynamicIntegratedEconomy.lean:520; `DynamicIntegratedEconomy.integrated_date_budgets_inefficient` formal/DynamicIntegratedEconomy.lean:727

- Why: as row 25: aligned prices abbreviate several hypotheses; inefficiency assumes an IsIntegratedEq tuple for ineffEconomy.

- New sentence: Under monotonicity, positive prices, single-budget optimality and exact clearing, the allocation is Pareto efficient (`integrated_first_welfare`); and any IsIntegratedEq tuple for ineffEconomy is strictly improved for both households by ineffSwap (`integrated_date_budgets_inefficient`).


### README.md L930 — EXACT

- Sentence: - Not claimed: cross-period perfect foresight in `integrated_dynamic_path`; `LogPlusOverlap` uniqueness when `RRA > 1`; gross substitutes derived from arbitrary preferences; positive valuation of finite-horizon or unbacked infinite-horizon fiat money; real-world custody, attester honesty, legal title or Shariah review.

- Theorem: `DynamicIntegratedEconomy.integrated_dynamic_path` formal/DynamicIntegratedEconomy.lean:475

- Why: not-claimed statement matches integrated_dynamic_path (sequence of period equilibria, no cross-period foresight in statement).


### README.md L1038 — LOOSE

- Sentence: - `constitution_from_primitives` (823) proves all of this in one statement and connects 804, 805 and 806.

- Theorem: `ProductiveConstitution.constitution_from_primitives` formal/ProductiveConstitution.lean:47

- Why: conditional on 0<T, mean<C<I, tstar≤T and evidence/welfare hypotheses hR, hn, hcap; 'all of this'/'connects 804-806' not in statement.

- New sentence: Under the stated production, evidence and welfare hypotheses and 0<T, mean<C<I, tstar≤T, `constitution_from_primitives` proves the listed contribution, tranche, evidence, claims, reserve and reliability conclusions in one conjunction.


### README.md L1512 — WRONG

- Sentence: - **Utility-maximizing households** (`optimizing_economy_equilibrium`): a strictly concave utility induces unique, continuous, budget-feasible demand, and a clearing price exists at which the optimal allocation satisfies every market.

- Theorem: `GEOverlap.optimizing_economy_equilibrium` GEOverlap.lean:559

- Why: single consumption vector, quadratic bliss utility -(y-M)^2, box [0,M]; no demand function, uniqueness or continuity in statement.

- New sentence: For ω>0 there are a price simplex p and cstar in [0,M] maximising the quadratic bliss utility over the budget set in the box, with cstar≤ω (`optimizing_economy_equilibrium`).


### README.md L1515 — WRONG

- Sentence: - **General preferences** (`general_preferences_equilibrium`): the same, for **any** continuous strictly-concave utility, not just the quadratic case.

- Theorem: `GEOverlap.general_preferences_equilibrium` GEOverlap.lean:881

- Why: single agent, box [0,M], cstar≤ω; no unique/continuous demand.

- New sentence: For ω>0 and any continuous strictly concave U, there are p in the price simplex and cstar in [0,M] maximising U over the budget set in the box, with cstar≤ω (`general_preferences_equilibrium`).


### README.md L1517 — WRONG

- Sentence: - **Interest-free asset market** (`interest_free_asset_market_equilibrium`): a competitive equilibrium for an overlapping-payoff asset market with **no risk-free asset**: state-contingent (equity/partnership-like) claims, not fixed-interest debt.

- Theorem: `GEOverlap.interest_free_asset_market_equilibrium` GEOverlap.lean:745

- Why: no hypothesis excludes a risk-free payoff; payoff columns injective, quadratic utility, box, θstar≤endowment.

- New sentence: For positive endowment and payoff with injective columns, there are q in the price simplex and θstar in [0,M] maximising the quadratic bliss utility over the budget set in the box, with θstar≤endowment (`interest_free_asset_market_equilibrium`).


### README.md L1520 — WRONG

- Sentence: - **Incomplete markets / Radner** (`incomplete_markets_equilibrium_exists`): existence witnessed with strictly incomplete asset span (one asset, two states); the payoff needs full *column* rank, never spanning.

- Theorem: `GEOverlap.incomplete_markets_equilibrium_exists` GEOverlap.lean:1000

- Why: statement concludes only box, budget and θstar≤1 for Fin 1; no optimality, clearing, span or column-rank conclusion.

- New sentence: There exist q in the price simplex on Fin 1 and θstar in [0,1] satisfying the budget inequality and θstar≤1 (`incomplete_markets_equilibrium_exists`).


### README.md L1523 — WRONG

- Sentence: - **Multi-period / intertemporal** (`intertemporal_equilibrium_exists`): an Arrow–Debreu date-event equilibrium exists over a finite horizon.

- Theorem: `GEOverlap.intertemporal_equilibrium_exists` GEOverlap.lean:1024

- Why: statement concludes only box, budget and cstar≤ω; no optimality (quadratic instance is dropped in the conclusion).

- New sentence: For T>0 and ω>0 on Fin T×E, there exist p in the price simplex and cstar in [0,M] satisfying the budget inequality and cstar≤ω (`intertemporal_equilibrium_exists`).


### README.md L1528 — WRONG

- Sentence: - **Positive time value from impatience** (`positive_time_value_from_impatience`): a one-agent, two-date log-utility economy whose unique competitive equilibrium has **discount factor exactly `β ∈ (0,1)`**: future consumption is strictly discounted, and the discount factor is the equilibrium price ratio `p₁/p₀ = β`, with no interest rate.

- Theorem: `GEOverlap.positive_time_value_from_impatience` GEOverlap.lean:1107

- Why: no equilibrium, price, uniqueness or price ratio in statement; only log optimum at (1,1).

- New sentence: For β∈(0,1), log x+β log y≤log 1+β log 1 whenever x,y>0 and x+βy≤1+β (`positive_time_value_from_impatience`).


### README.md L1532 — WRONG

- Sentence: - **Non-uniqueness** (`equilibrium_not_unique`): an explicit continuous excess demand satisfying Walras' law exactly that clears at **two distinct prices**: the economically-relevant content of Sonnenschein–Mantel–Debreu, witnessed with a non-degenerate (non-autarky) excess demand.

- Theorem: `GEOverlap.equilibrium_not_unique` GEOverlap.lean:1054; `MarkovGovernance.equilibrium_not_unique` formal/MarkovGovernance.lean:669

- Why: z≡0 satisfies the stated conclusion, so non-degenerate/non-autarky is not proved by this statement; name also duplicated in MarkovGovernance.

- New sentence: There is a continuous excess demand on the two-good simplex satisfying Walras' law exactly and clearing at two distinct prices (`GEOverlap.equilibrium_not_unique`).


### README.md L1536 — LOOSE

- Sentence: - **Sequential (Radner) trading** (`radner_implements_arrow_debreu`): with Arrow securities, the sequential asset-trading budget set *equals* the Arrow–Debreu date-event budget set, so the intertemporal equilibrium is implementable by one-period asset trading, with no complete date-0 contingent market.

- Theorem: `GEOverlap.radner_implements_arrow_debreu` GEOverlap.lean:1129

- Why: Arrow securities θ unrestricted (complete span), q≥0; only a budget-set iff, no equilibrium implementability.

- New sentence: For q≥0, a consumption plan is financeable by unrestricted Arrow-security holdings iff it satisfies the Arrow–Debreu budget inequality (`radner_implements_arrow_debreu`).


### README.md L1540 — LOOSE

- Sentence: - **Production** (`production_equilibrium_exists`): adding constant-returns (zero-profit) firms, a clearing price still exists and consumer excess demand is met by production in every market.

- Theorem: `GEOverlap.production_equilibrium_exists` GEOverlap.lean:1155

- Why: z,η arbitrary continuous Walras/zero-profit functions; no firms or constant returns in statement; conclusion z≤η.

- New sentence: For continuous z,η on the price simplex satisfying Walras and zero-profit value conditions, there is a price p with z p≤η p in every market (`production_equilibrium_exists`).


### README.md L189 — WRONG

- Sentence: In a two-date exchange economy with supplied payoffs, a competitive equilibrium exists with positive prices, binding budgets and exact clearing (`CRRAOwnershipLimit.nonnegative_initial_ownership_equilibrium`).

- Theorem: no such name; the theorem is `OwnershipLimit.nonnegative_initial_ownership_equilibrium` formal/CRRAOwnershipLimit.lean:154 (namespace OwnershipLimit, module CRRAOwnershipLimit).

- Why: wrong namespace, and e>0/supply>0/Σi a0=supply omitted; 'two-date' is not in the statement (arbitrary finite J,S in Data).

- New sentence: For e>0, a0≥0, supply>0 with Σi a0 i j=supply j, there are positive prices, positive consumption and nonnegative holdings satisfying IsEquilibrium with exact consumption and ownership clearing (`OwnershipLimit.nonnegative_initial_ownership_equilibrium`).


## docs/PROGRAMME_STATUS.md


### docs/PROGRAMME_STATUS.md L16 — LOOSE

- Sentence: An existence theorem from primitives closes the loop from events to settlement in one economy, with no last date and uncertain shocks (`CompleteLoopVoteTreeJoin.complete_no_last_date`).

- Theorem: `CompleteLoopVoteTreeJoin.complete_no_last_date` formal/CompleteLoopVoteTreeJoin.lean:195

- Why: VoteBase/levy/closure/hj/chance conditions omitted; 'from primitives'/'events to settlement' abbreviate Complete fields.

- New sentence: Under VoteBase, levy cost at most lbar, at most k closures in a row, positive summing chances and hj, there is a no-last-date Complete equilibrium (`CompleteLoopVoteTreeJoin.complete_no_last_date`).


### docs/PROGRAMME_STATUS.md L16 — LOOSE

- Sentence: A second one covers a vote that also changes how many hours people work (`CompleteLoopHoursVoteJoin.hours_loop`).

- Theorem: `CompleteLoopHoursVoteJoin.hours_loop` formal/CompleteLoopHoursVoteJoin.lean:448

- Why: idle-market compute cap and SplitCore omitted.

- New sentence: Under SplitCore there is a no-last-date hours equilibrium with compute use capped at demand under the heaviest wage levy (`CompleteLoopHoursVoteJoin.hours_loop`).


### docs/PROGRAMME_STATUS.md L24 — LOOSE

- Sentence: - Lasting jumps in costs with a reserve and no last date, when what a shock brings may depend on the history and at most `N` jumps last along each (`CompleteLoopRepairLasting.lasting_no_last_date`).

- Theorem: `CompleteLoopRepairLasting.lasting_no_last_date` formal/CompleteLoopRepairLasting.lean:475

- Why: Lasting: each lasting jump doubles admin cost, passing jumps bounded by R, levy bound ((2^(N+1)·adminCost+R)·u≤lbar), VoteBase.

- New sentence: Under VoteBase and Lasting E g R N — at most N lasting jumps per history, each doubling admin cost, passing jumps at most R, with the stated levy bound — there is a no-last-date LastingComplete equilibrium with reserve R (`CompleteLoopRepairLasting.lasting_no_last_date`).


### docs/PROGRAMME_STATUS.md L26 — LOOSE

- Sentence: - Owners who never work in the vote that changes hours, when they start with some claims and are impatient enough (`CompleteLoopHoursVoteJoin.hours_loop`, `owner_loop`).

- Theorem: `CompleteLoopHoursVoteJoin.hours_loop` formal/CompleteLoopHoursVoteJoin.lean:448; `CompleteLoopHoursVoteJoin.owner_loop` formal/CompleteLoopHoursVoteJoin.lean:648

- Why: owner_loop is one canonical two-household economy with dc∈[0,1), not general owners; hours_loop conditions omitted.

- New sentence: Owners who never work are covered in the general hours_loop under SplitCore/hj, and in one canonical two-household economy with dc∈[0,1) the non-working household has zero hours and positive consumption at every node (`CompleteLoopHoursVoteJoin.hours_loop`, `owner_loop`).


### docs/PROGRAMME_STATUS.md L35 — WRONG

- Sentence: - The rule on idle compute can't be dropped (`CompleteLoopHoursNoRule.no_rule_NEGATIVE`): one economy has an equilibrium with the rule.

- Theorem: `CompleteLoopHoursNoRule.no_rule_NEGATIVE` formal/CompleteLoopHoursNoRule.lean:994

- Why: cited theorem is only ¬∃z a, VoteEqI (market noE) ∧ Paid; equilibrium with the rule is a different, unnamed theorem.

- New sentence: In the named economy there is no equilibrium without the idle-compute rule in which investment is paid from rent (`CompleteLoopHoursNoRule.no_rule_NEGATIVE`).


### docs/PROGRAMME_STATUS.md L49 — LOOSE

- Sentence: - **Named stocks of capital** (`CoreSectors.sector_loop`): sectors use each other's goods, each has its own stock, every stock has its owners, and each stock moves by its own wear and its own new capital.

- Theorem: `CoreSectors.sector_loop` formal/CoreSectors.lean:934

- Why: NetReg, lam>0, thi·lbar<sα, (1-tlo)·lbar<sω, VoteBase, levy/closure bounds omitted.

- New sentence: Under NetReg with lam>0, thi·lbar<sα N, (1-tlo)·lbar<sω N and the core VoteBase/levy/closure conditions, there is a no-last-date SectorLoop equilibrium with a named stock, owners and roll-forward for each sector (`CoreSectors.sector_loop`).


### docs/PROGRAMME_STATUS.md L52 — LOOSE

- Sentence: - **Stocks that wear at unlike rates** (`CoreWear.wear_loop`): use wears a stock as well as age, so each stock has its own rate at every node, borne by its own holders.

- Theorem: `CoreWear.wear_loop` formal/CoreWear.lean:210

- Why: νg<1 only (ν may be negative), plus sector_loop conditions; rate = δ + mend/stock.

- New sentence: Under the sector_loop conditions and νg<1 for each sector, there is a SectorLoop equilibrium for worn N ν in which each stock's wear rate at a node is δ plus its mending cost over its stock, borne by its holders in proportion to claims (`CoreWear.wear_loop`).


### docs/PROGRAMME_STATUS.md L55 — LOOSE

- Sentence: - **A shock that damages one stock** (`CoreHits.hit_loop`): a shock may damage one stock of capital and leave the others whole.

- Theorem: `CoreHits.hit_loop` formal/CoreHits.lean:250

- Why: damage x is arbitrary per stock subject to levy+Σx≤lbar, NodeData given; one-stock damage is only a special case.

- New sentence: Under the core conditions with NodeData given, for every damage pattern x≥0 with levy plus total damage at most lbar at each node there is a HitLoop equilibrium in which each stock loses and mends its own damage (`CoreHits.hit_loop`).


### docs/PROGRAMME_STATUS.md L59 — LOOSE

- Sentence: - **What a claim on one sector's stock is worth** (`CorePartPrices.parts_best`): if the holders of a stock bear their own stock's damage alone, claims on the stocks need unlike prices.

- Theorem: `CorePartPrices.parts_best` formal/CorePartPrices.lean:343

- Why: Setting requires alike/in-proportion, financing open (InfOK lbar 0), mild damage; hpos eatP>0; conclusion is eventual worthP≤+ε, not 'need unlike prices'.

- New sentence: Under Setting (alike households, financing open, mild damage) and positive consumption under part prices, no nonnegative damage-bearing plan beats the part-price plan in eventual worth by more than ε (`CorePartPrices.parts_best`).


### docs/PROGRAMME_STATUS.md L59 — LOOSE

- Sentence: One unit for every part is not a price (`one_price_NEGATIVE`).

- Theorem: `CorePartPrices.one_price_NEGATIVE` formal/CorePartPrices.lean:501

- Why: Setting plus damage-ratio inequality at children and split>0; conclusion is a dominating plan b.

- New sentence: Under Setting, if damage per unit stock differs between two sectors at every child and the split is positive, some plan strictly dominates holding parts at one unit each at those children (`one_price_NEGATIVE`).


### docs/PROGRAMME_STATUS.md L65 — LOOSE

- Sentence: - **Firms that enter, leave and fail** (`CoreFirmLives.firm_loop`): each sector has many firms, and they come and go.

- Theorem: `CoreFirmLives.firm_loop` formal/CoreFirmLives.lean:475

- Why: F arbitrary finite (one firm per sector allowed); Lives requires sizes sum to 1 per sector, positive size only at skill q=1, damage≤b·size; histories are given, not derived entry/exit.

- New sentence: Under the hit_loop conditions, one equilibrium serves every given firm history satisfying Lives — sizes summing to one per sector, positive size only for best-technique firms, damage at most b times size — with FirmNode/FirmStep accounts at and between nodes (`CoreFirmLives.firm_loop`).


### docs/PROGRAMME_STATUS.md L65 — WRONG

- Sentence: A fixed cost, a least size or a better technique kept to one firm breaks it (`fixed_cost_NEGATIVE`, `least_size_NEGATIVE`, `better_firm_NEGATIVE`).

- Theorem: `CoreFirmLives.fixed_cost_NEGATIVE` formal/CoreFirmLives.lean:378; `CompleteLoopRepairTree.fixed_cost_NEGATIVE` formal/CompleteLoopRepairTree.lean:357; `CoreFirmLives.least_size_NEGATIVE` formal/CoreFirmLives.lean:394; `CoreFirmLives.better_firm_NEGATIVE` formal/CoreFirmLives.lean:350

- Why: fixed_cost: profit minus φ<0 at a FirmNode; least_size: only (live.card)·κ0≤stock; better_firm: only a plan with profit>B at q>1. None states the equilibrium breaks.

- New sentence: A fixed cost φ>0 makes every firm's profit net of φ negative at a FirmNode (`CoreFirmLives.fixed_cost_NEGATIVE`); a least size κ0 bounds the number of live firms by stock/κ0 (`CoreFirmLives.least_size_NEGATIVE`); and a firm with technique q>1 has a plan with profit above any given B at the stated prices (`CoreFirmLives.better_firm_NEGATIVE`).


### docs/PROGRAMME_STATUS.md L71 — LOOSE

- Sentence: - **The rule on idle compute at yearly numbers** (`CoreIdleYearly.split_votes_slow_wear`): when compute is scarce at the start, loses a fifth a year and financing is never shut, the vote that moves hours has an equilibrium with no last date and no rule on the use of compute.

- Theorem: `CoreIdleYearly.split_votes_slow_wear` formal/CoreIdleYearly.lean:720

- Why: WearsSlow is a list of inequalities, not just 'loses a fifth'; also SplitCore, capTot≤demS, InfOK W lbar 0 (financing never shut).

- New sentence: Under SplitCore, initial scarcity capTot≤demS and WearsSlow, for W with the split data and InfOK W lbar 0 there is a VoteEqI equilibrium at market E with cap at most demand at the heaviest wage levy (`CoreIdleYearly.split_votes_slow_wear`).


### docs/PROGRAMME_STATUS.md L75 — WRONG

- Sentence: - **Growth** (`CoreGrowth.growing_loop`): skill and families grow at given steady rates, and capital passes every bound.

- Theorem: `CoreGrowth.growing_loop` formal/CoreGrowth.lean:881

- Why: GrowOK allows Γ·H=1, then capital band m0·G^t≤·≤M·G^t is bounded; also fixed hours, patience condition.

- New sentence: Under GrowOK (Γ,H>0, Γ·H≥1, growth-adjusted patience<1, fixed hours) and VoteBase, there is a growing equilibrium with capital and capacity in bands scaled by (Γ·H)^t, so capital passes every bound only when Γ·H>1 (`CoreGrowth.growing_loop`).


### docs/PROGRAMME_STATUS.md L77 — LOOSE

- Sentence: - **Goods that differ** (`CoreGoods.goods_loop`): households may want different baskets.

- Theorem: `CoreGoods.goods_loop` formal/CoreGoods.lean:608

- Why: GoodsReg and Mix s (tastes lean to capital goods), prod=fixedL, work=0 omitted.

- New sentence: Under VoteBase with prod=fixedL and work=0, for every GoodsReg basket system satisfying Mix s for the s in the conclusion, GoodsNode and BasketEq hold at the core equilibrium (`CoreGoods.goods_loop`).


### docs/PROGRAMME_STATUS.md L78 — LOOSE

- Sentence: - **Births and deaths inside families** (`CoreFamilies.families_loop`): claims pass inside the family at death.

- Theorem: `CoreFamilies.families_loop` formal/CoreFamilies.lean:598

- Why: PeopleOK, voting weights = claims, VoteBase omitted; parts are given data.

- New sentence: Under VoteBase with voting weights equal to claims, for every PeopleOK family system there is a FamilyLoop equilibrium in which each person's claims, income and consumption are its given part of its family's (`CoreFamilies.families_loop`).


### docs/PROGRAMME_STATUS.md L78 — EXACT

- Sentence: With no heirs, once financing has been closed for one date fewer than a life lasts, nobody holds any claim (`CoreShortLives.short_lives_NEGATIVE`).

- Theorem: `CoreShortLives.short_lives_NEGATIVE` formal/CoreShortLives.lean:113

- Why: Lives (L+1) + ClosedRow L gives sum of b over any finset not ≥m0>0, with b≥0 in Lives.


### docs/PROGRAMME_STATUS.md L81 — LOOSE

- Sentence: - **People who join with nothing** (`CoreNewcomers.births_loop`): somebody without a family can join with work and no claims, after any history in which financing is open at the date before.

- Theorem: `CoreNewcomers.births_loop` formal/CoreNewcomers.lean:1587

- Why: Joins A/lab are given data with shut/no-cost/no-vote/able conditions and NodeData; not any history.

- New sentence: Under VoteBase and NodeData, for given Joins data A/lab — labour summing to one, not rising after a closure, no labour/cost/vote before joining — there is a JoinLoop equilibrium (`CoreNewcomers.births_loop`).


### docs/PROGRAMME_STATUS.md L81 — LOOSE

- Sentence: Joining with neither work nor claims is not possible (`CoreNewcomers.born_with_nothing_NEGATIVE`).

- Theorem: `CoreNewcomers.born_with_nothing_NEGATIVE` formal/CoreNewcomers.lean:1530

- Why: requires A j n, lab j n=0, x0 j=0 at root, not present at parent; conclusion ¬∃ JoinAlloc.

- New sentence: If j is present at n, was not present at its parent (and x0 j=0 at the root) and lab j n=0, there is no JoinAlloc equilibrium (`CoreNewcomers.born_with_nothing_NEGATIVE`).


### docs/PROGRAMME_STATUS.md L86 — LOOSE

- Sentence: - **One economy with all three** (`CoreOneEconomy.one_economy`): one equilibrium with no last date has named stocks, steady growth, and people born and dying in families, who own a named part of every stock.

- Theorem: `CoreOneEconomy.one_economy` formal/CoreOneEconomy.lean:480

- Why: sector+growth+family conditions all omitted (NetReg, GrowOK, weights=claims, bounds).

- New sentence: Under NetReg, GrowOK, voting weights equal to claims and the core bounds, one no-last-date equilibrium satisfies Complete, GrowEq, and for every PeopleOK system OneEconomy and FamilyLoop (`CoreOneEconomy.one_economy`).


### docs/PROGRAMME_STATUS.md L89 — LOOSE

- Sentence: - **Labour, ballots and voting rules by place and date** (`CoreByPlace.by_place`): how much each household works, the limits of the ballot on the split and the voting rule may follow what has happened.

- Theorem: `CoreByPlace.by_place` formal/CoreByPlace.lean:97

- Why: lab/lo/hi/rl are given NodeData, nobody chooses them; VoteBase/bounds omitted.

- New sentence: Under VoteBase, for given NodeData labour, ballot limits and voting rule by node, there is a Loop equilibrium with incomes lab·wage and split in [lo,hi] at each node (`CoreByPlace.by_place`).


### docs/PROGRAMME_STATUS.md L89 — WRONG

- Sentence: Somebody who owns nothing and has no work at the first date can't be in the economy at that date (`CoreByPlace.no_work_yet_NEGATIVE`), but can join later with work.

- Theorem: `CoreByPlace.no_work_yet_NEGATIVE` formal/CoreByPlace.lean:152

- Why: theorem gives ¬∃c z a, placed VoteEq at all when x0 j=0 and root labour 0; joining later is not in this theorem.

- New sentence: If D.x0 j=0 and lab j at the root is 0, there is no placed VoteEq equilibrium at all (`CoreByPlace.no_work_yet_NEGATIVE`).


### docs/PROGRAMME_STATUS.md L99 — EXACT

- Sentence: - **The voting rule** (`CompleteLoopConstitution.charter_stands`): people make one choice, once, before the first date, from a finite list of `m` rules.

- Theorem: `CompleteLoopConstitution.charter_stands` formal/CompleteLoopConstitution.lean:365

- Why: setup sentence; quota/unbeaten conclusion is the next sentence and matches charter_stands.


### docs/PROGRAMME_STATUS.md L103 — LOOSE

- Sentence: - **A change that comes later** (`CompleteLoopRulePath.one_change_stands`): people vote once, in advance, on a dated change of the voting rule or the ballot, and everybody foresees it.

- Theorem: `CompleteLoopRulePath.one_change_stands` formal/CompleteLoopRulePath.lean:222

- Why: σ is an arbitrary node-by-node plan for two options, Terms.Fits, quota≥1/2; conclusion is one of two plans unbeaten, dated change is only a special case.

- New sentence: For two given node-by-node plans of Terms fitting D and a voting quota of at least 1/2, both plans have outcomes and at least one is not beaten by the other (`CompleteLoopRulePath.one_change_stands`).


### docs/PROGRAMME_STATUS.md L126 — LOOSE

- Sentence: - **From debt to ownership** (`CompleteLoopDebtToOwnership.path_loop`): old loans are frozen.

- Theorem: `CompleteLoopDebtToOwnership.path_loop` formal/CompleteLoopDebtToOwnership.lean:318

- Why: face≥0, g∈[0,1), given T, VoteBase/InfOK; OnPath fields omitted.

- New sentence: Under VoteBase/InfOK, for face≥0, write-off parts g∈[0,1) and a given T, there is an OnPath equilibrium: pledged claims settle first, wage parts are paid to T, nobody overpays, and core incomes/rules resume after T+k (`CompleteLoopDebtToOwnership.path_loop`).


### docs/PROGRAMME_STATUS.md L169 — LOOSE

- Sentence: With technical change at the given rate `g` there is a balanced growth path (Stage 1028, `productive_ownership`, Stages 984–1028).

- Theorem: `EndToEnd.productive_ownership` formal/EndToEnd.lean:301

- Why: e.Valid and lam<1 omitted; BalancedGrowth is the defined detrended-stationary + convergence conjunction.

- New sentence: For a valid economy with lam<1, BalancedGrowth holds: a detrended stationary balanced-growth path at rate g exists and every growth equilibrium converges to it in detrended units (Stage 1028, `EndToEnd.productive_ownership`).


### docs/PROGRAMME_STATUS.md L236 — LOOSE

- Sentence: A certificate that reads the state can make the gated path jump (`cert_breaks`), so valuation needs a certificate that reads only the date's evidence and shock. |

- Theorem: `LaterClose.cert_breaks` formal/LaterClose.lean:42

- Why: cert_breaks is discontinuity at 0 for the specific stepR gated path; 'needs' is not proved.

- New sentence: For the specific stepR gated path, the path as a function of the certificate threshold is discontinuous at 0 (`cert_breaks`).


### docs/PROGRAMME_STATUS.md L245 — LOOSE

- Sentence: | Integrated ownership economy, debt/efficiency/FX dynamics, and mathematical boundaries (846–851, v2.18) | One simultaneous Kakutani equilibrium couples voluntary household contributions to competing funds, enterprise production (including the 815 energy fund), fund ownership acquisition, physical claims reserves, IC evidence payouts and date-by-date clearing under one endogenous `(p, v)`, with exact clearing under strict monotonicity and an active 2-household CARA witness (846); ownership vs. debt at endogenous equilibrium revenues, infinite-horizon integrated path with physical storage and endogenous fund-ownership inheritance, and sharp Pareto-efficiency boundary including concrete counterexample `ineffEconomy` (847); foreign investor required receipt `Q` and `NetFX` at endogenous revenues, cash-in-advance nominal price levels/FX, neutrality, finite-horizon fiat worthlessness, and exact `PFin` uniqueness/stability under gross substitutes (848); unconditional impossibility of exact finite concave SMD rationalisation for continuous non-Lipschitz demand (849); Stage 746 unbounded log rewards closed for every `R ≥ 1` (850); sharpness of Stage 836's `Σ k_h < 1` bound, multi-state antitone forward uniqueness + boundary counterexample, and non-CRRA `LogPlusOverlap` uniqueness under `RRA ≤ 1` (851). | Primitives, evidence curves and cash-in-advance supplied; no cross-period perfect foresight in `integrated_dynamic_path`; date-by-date budgets can fail Pareto efficiency (847); `LogPlusOverlap` uniqueness not claimed for `RRA > 1`; gross substitutes not derived from general preferences; fiat money worthless in finite horizon. |

- Theorem: `DynamicIntegratedEconomy.integrated_dynamic_path` formal/DynamicIntegratedEconomy.lean:475

- Why: row claims many results; only theorem named is integrated_dynamic_path in the limits cell, whose statement is a sequence of period equilibria under SQC/hStrong/Λ/μ conditions.

- New sentence: No cross-period perfect foresight is claimed in `integrated_dynamic_path`, which gives a sequence of period integrated equilibria under SQC, strong-endowment, storage and inheritance conditions.


### docs/PROGRAMME_STATUS.md L265 — EXACT

- Sentence: | One end-to-end theorem (1024-1028, v2.29) | The canonical economy (1024); existence, uniqueness, stationary equilibrium, global convergence, derived output, floor and balanced growth collected (1025, PARTIAL); decentralisation and transfers (1026, PARTIAL); uniqueness, stability and signed comparative statics on the domain `λ < 1` (1027); `productive_ownership`, ten components (1028, PARTIAL).

- Theorem: `EndToEnd.productive_ownership` formal/EndToEnd.lean:301

- Why: ten components; PARTIAL is the stage label, not part of theorem.
