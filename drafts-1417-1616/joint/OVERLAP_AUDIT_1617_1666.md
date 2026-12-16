# Overlap audit — Stages 1617–1666 Joint Endogenous Equilibrium

Date: 2026-12-16. Audit only: nothing drafted, integrated, or published.

Scope checked, read-only:

- Roadmap: `ROADMAP_JOINT_EQUILIBRIUM_1617_1666.md` (50 planned stages,
  Milestones 41–45, Gates A–E after 1626/1636/1646/1656/1666, stopping
  points 1636/1646/1656 primary/1666).
- Published base through Stage 1416:
  `lean-local-check/repo/formal/` (1,261 modules), including the boundary
  theorems Stage 1028 `EndToEnd.productive_ownership`, Stage 1106
  `HouseholdSaving.saving_pinned`, Stage 1107
  `DividendHours.dividend_equilibrium`, Stage 1116
  `OwnerTransition.policy_optimal`, Stage 1117
  `OwnerSavingPath.owner_optimal`, Stage 1118
  `StochasticOptimal.policy_attains`, Stage 1119
  `ConcaveDecentral.planner_is_equilibrium`.
- Drafts 1417–1616: post-wage (47 Lean files + 3 notes), Full Formula
  (50 Lean files), TEER (100 Lean files), with their three overlap audits.

Method: every planned name and question was matched by mechanism, not by
title, against the published modules and the drafts; every qualified
theorem name cited below was verified to exist as a declaration in the
source named. One exact module-name collision was found (1619). The
larger risk is not naming: several roadmap questions were already closed
after the boundary review's stopping point — in Stages 1129–1131,
1177–1193, 1237–1257, 1270–1284 and 1317–1336 — and the roadmap's
"exact base to compose" list does not name them. Drafting against the
roadmap list alone would re-derive those stages. This audit therefore
names the later closure wherever it exists.

## Classification definitions

- **COMPOSE** — a genuinely new joint statement. Keep as a stage, but the
  headline proof must actually use the named existing theorems; a
  conjunction of subsystem conclusions, or a scalar layer beside them,
  does not count as composition.
- **BRIDGE** — an interface/identification between objects that already
  exist. Keep only as a thin bridge: the existing object is imported and
  read off, never redefined, and the cited theorem sits inside the
  headline proof, not in a token `cited_*` declaration.
- **DROP-DUPLICATE** — the question is already answered in substance, or
  the name already exists. Drop as a stage; fold any residual lemma into
  the named keeper stage. Dropped numbers stay empty; do not renumber.

## Counts

| Class | Count | Stages |
| --- | ---: | --- |
| COMPOSE | 19 | 1623, 1624, 1626, 1630, 1631, 1632, 1634, 1636, 1638, 1643, 1646, 1647, 1648, 1650, 1653, 1656, 1657, 1661, 1664 |
| BRIDGE | 22 | 1617, 1618, 1620, 1621, 1622, 1628, 1629, 1635, 1637, 1640, 1641, 1644, 1645, 1649, 1651, 1652, 1654, 1658, 1659, 1660, 1662, 1665 |
| DROP-DUPLICATE | 9 | 1619, 1625, 1627, 1633, 1639, 1642, 1655, 1663, 1666 |
| Total | 50 | 1617–1666 |

By milestone: M41 (1617–1626) 3 COMPOSE / 5 BRIDGE / 2 DROP;
M42 (1627–1636) 5 / 3 / 2; M43 (1637–1646) 3 / 5 / 2;
M44 (1647–1656) 5 / 4 / 1; M45 (1657–1666) 3 / 5 / 2.

## Systemic findings

### 1. The boundary has already moved past 1106–1119

The roadmap frames the gap from Stages 1028/1106–1119. That gap is real
for the Stage 1024 economy (`ProductiveOwnershipEconomy` with supplied
`e.s`, `e.κ`, `e.m`; `EndToEnd.productive_ownership` states in its own
scope note that the fixed point making them outcomes of household
problems at equilibrium prices "is not built"). But four later published
blocks close parts of the roadmap as written, and must be composed, not
repeated:

- **Transition household block (1129–1131, 1177–1184).**
  `WorkerCapital.worker_optimal` (1129) and
  `JointHouseholdSaving.equilibrium` (1130) already feed the Stage 1116
  rule into budgets and aggregate capital clearing (log utility, one
  discount factor, full depreciation, fixed labour).
  `PartialDepreciationHouseholdSaving.policy_optimal_partial` /
  `saving_share_partial` (1177) and
  `WorkerSavingPartialDepreciation.saving_feedback` (1180) remove full
  depreciation. `TransitionDividendLabour.hours_path` /
  `labour_transition_exists` (1179) already dates Stage 1107: dividend
  income `m i t = ρ t * (x t i * K t) / μ i` inside chosen hours along
  the transition, with the wage, return, capital and share paths
  supplied. `UnequalPatienceComputeGE.aggregate_saving_heterogeneous`
  (1181) aggregates saving under heterogeneous patience.
- **Endogenous tuple block (1237–1257).**
  `DynamicComputeEquilibriumState` (1237), the best-response
  correspondences (1239–1240), the clearing map (1242),
  `EndogenousLabourAndHours.labour_fixed_point_exists_unique` (1248),
  `EndogenousIncomeExpenditureSaving.saving_weights_not_identified`
  (1249), `EndogenousDateConsistency.derived_clearing` (1255),
  `EndogenousFiniteHorizonExistence.endogenous_equilibrium_exists`
  (1256) and `OwnershipShareMap.weights_derived_log` (1257) already
  assemble a finite-horizon endogenous equilibrium tuple in the compute
  regime, with derived context, clearing and share successor.
- **Same-tuple closure (1317–1336).**
  `CanonicalEconomicState` (1317),
  `HouseholdOptimalityBinding.binding_of_regime` /
  `equilibrium_household_binding` / `kappa_pinned` /
  `kappa_not_identified_on_path` (1318),
  `FirmOperatorJointOptimality.joint_pinned` (1319),
  `EndogenousFactorPriceClearing.clearing_price_unique` (1320),
  `DeterministicEndogenousEquilibrium.same_tuple_legs` /
  `deterministic_exists` (1321),
  `EquilibriumCorrespondenceRegularity.closedGraph_prod_assembly`
  (1325), `FiniteHorizonEndogenousExistence.finite_existence_from_kernel`
  (1326), `IntertemporalBudgetAndTVC.intertemporal_budget` (1328),
  `InfiniteReproducingEconomy.same_tuple_legs` (1331),
  `StochasticHouseholdFirmOptimality.household_clearing_exists` (1335)
  and `StochasticEndogenousEquilibrium.clearing_leg` (1336). Stage 1321
  is explicit about its own boundary: price pinned at unit cost,
  identical-technology slack regime, household KKT binding and the
  canonical state entered as named interface hypotheses. Those named
  boundaries, not the existence of a tuple, are the live gap.
- **Stochastic partial depreciation (1193, 1278–1284).**
  `StochasticWorkerOwnerGEPartialDepreciation.clearing_every_history`,
  `owner_optimal_pathwise`, `worker_euler_statewise` and
  `saving_share_state_contingent` already extend Stage 1118 beyond full
  depreciation inside a joint system. Roadmap Stage 1655 as written
  duplicates it.

Consequence: the genuinely new content of 1617–1666 is narrow and
specific — closing supplied `s`, `κ_i`, `m_i`, return paths and Euler
supergradients **in the Stage 1024/1028 economy** (many household types,
chosen hours, issuance-financed investment, partial depreciation,
heterogeneous patience) and proving the common fixed point there,
differentiated in every headline from the compute-regime tuple of
Stages 1256/1321. Any stage that does not state that differentiation
will read, correctly, as a duplicate.

### 2. Drafts 1417–1616 cannot be composed as proved economics

The three draft audits already record the pattern, and it governs reuse
here: post-wage drafts import only nine older modules and none of
Stages 1317–1416; Full Formula drafts carry 51 token `cited_*`
declarations, none used in a headline; TEER drafts 1517–1616 are
predominantly scalar margin/slack layers (`total_eq`, `slack_pos_iff`,
`*Margin_nonneg_iff`, `headline`, `witness_concrete`) beside the base.
Where this audit cites a draft (1486, 1559, 1563, 1572, 1584, 1593,
1604, 1615, 1616 and similar), it cites a **name and a question**, never
a proved leg. Every COMPOSE/BRIDGE stage below must import the named
published theorem; citing the draft scalar headline in its place is a
duplicate in disguise.

### 3. Redefinition bans

No stage may redefine: the canonical state (1317
`CanonicalEconomicState`, 1237 `DynamicComputeEquilibriumState`), the
viability kernel (1324 `WholeDomainSuccessorClosure.kernel_good` /
`kernel_maximal`, 1326 `kernelAt_mono`), the household/firm
best-response correspondences (1240/1239), the share successor (1257
`OwnershipShareMap`), ESC settlement (1252 `ESCBookBudgetDynamics`,
1342–1346), or the Stage 1024 economy itself. New objects are
projections, residuals, or identifications over these.

### 4. Name collisions and near-collisions

- **Exact collision:** 1619 `HouseholdBestResponseCorrespondence` is
  Stage 1240's published module name. The planned stage must not be
  created under this name.
- Near-collisions to rename or explicitly differentiate in the header:
  1627 vs published `TransitionDividendLabour` (1179); 1642 vs draft
  1559 `SupplierMaintenanceParticipation`; 1655 vs published
  `StochasticWorkerOwnerGEPartialDepreciation` (1193); 1660 vs draft
  1597 `MultiSectorReproductiveEconomy` and published
  `MultiSectorProductionNetwork` (1347); 1662 vs drafts 1441
  `PostWageGeneralEquilibrium`, 1446
  `PostWageDynamicEquilibriumCapstone`, 1604
  `PostWageDistributionalReproduction`; 1665 vs draft 1615
  `EndogenousEconomicReproductionFlagshipPaper` and published
  `FinalCapstone.final_capstone` (1290); 1666 vs published
  `GeneralProductiveOwnershipTheoryRelease` (1416) and draft 1616.
  All other 41 planned names are unused in the published base and the
  drafts.

## Per-stage audit

### Milestone 41 — Joint correspondence and fixed-point setup (1617–1626)

| Stage | Module | Class | Exact existing module/theorem reused | Disposition |
| ---: | --- | --- | --- | --- |
| 1617 | `JointEquilibriumTuple` | BRIDGE | `CanonicalEconomicState.accessors_eq_fields` (1317); `DynamicComputeEquilibriumState.state_not_equilibrium` (1237); Stage 1256 equilibrium tuple via `EndogenousFiniteHorizonExistence.endogenous_equilibrium_exists` | Projection `(S,a,p)` read off the canonical/endogenous state only. A rival state type is a redefinition and fails Gate A. The new content is naming which fields are actions/prices in the Stage 1024 economy. |
| 1618 | `SuppliedPrimitiveAudit1028` | BRIDGE | `EndToEnd.productive_ownership` (1028) and its scope note; `SuppliedConsistencyAudit.hcons_unsatisfiable` (1247); `DomainAtlas` boundary cases (1027) | Bookkeeping bridge: unfold where `e.s`, `e.κ`, `e.m`, `λ`, `g` enter each of the ten components. No new economics; value is the supplied-vs-derived table every later gate is checked against. |
| 1619 | `HouseholdBestResponseCorrespondence` | DROP-DUPLICATE | Published Stage 1240 `HouseholdBestResponseCorrespondence.crraDemandBR_membership`, `savingBR_continuous`, `portfolioBR_interval`; draft 1557 already flagged duplicate of it | **Exact name collision and duplicate mechanism.** Drop. Residual (labour inside the same correspondence) folds into 1632; do not create the file. |
| 1620 | `FirmBestResponseCorrespondence` | BRIDGE | `OperatorBestResponseCorrespondence.supplyBR_characterisation` (1239); `FirmOperatorJointOptimality.joint_pinned` (1319); `FirmSupply.firm_supply_continuous` (248) | Firm/operator correspondence exists. Bridge only: identify production, factor demand, investment and retained earnings as coordinates of the 1617 tuple. Investment choice itself is 1637. |
| 1621 | `IssuanceAndOwnershipCorrespondence` | BRIDGE | `IssuanceSettlement.settlement_derived` (1121); `OwnershipShareMap.weights_derived_log` / `successor_simplex_floor` (1257); `EquilibriumIssuance.post_trade_share` (253); draft 1543 (name only) | Share successor and settlement are proved. Bridge: present them as one correspondence over the tuple; supply generated by derived saving is the new leg, at 1638, not here. |
| 1622 | `MarketClearingResidualMap` | BRIDGE | `ComputeMarketClearingMap.excessDemand_nonempty_convex_closed` (1242); `JointGoodsLabourComputeClearing.joint_clearing_consistent` (1174); `EndogenousDateConsistency.derived_clearing` (1255) | Residual-vector interface over existing clearing. Must state which residuals are new in the Stage 1024 economy (claim/issuance) and which are read off; a fresh excess-demand map duplicates 1242. |
| 1623 | `FinanceInstitutionConsistencyMap` | COMPOSE | `ESCBookBudgetDynamics.solvency_preserved` / `budget_lines_derived` (1252); `ContractGovernanceCorrespondence.fixed_rule_esc_determinate` (1241); drafts 1567/1574/1586 (names only) | Genuinely new join: stock-flow, solvency, recognition, enforcement and governance residuals evaluated at the same tuple as 1622. Headline must use the ESC book theorems, not scalar margins. |
| 1624 | `JointDomainCompactConvex` | COMPOSE | `ViabilityAndDomainBounds.stock_path_bounds` (1323); `EconomicallyAdmissibleDomain.inDomain_iff_admissible_and_caps` (1322); `ComputeFeasibleStateInvariant.feasible_nonempty_compact_convex` (1238); `InvariantDomainAndTruncation.truncation_derived` (1254) | Earned bounds are the hard, new part: existing domains are explicitly capped/truncated (1322 caps, 1254 truncation). Deriving compactness from viability/reproduction rather than assuming caps is COMPOSE; restating the capped domain is DROP. Expect PARTIAL; label honestly. |
| 1625 | `JointCorrespondenceRegularity` | DROP-DUPLICATE | `EquilibriumCorrespondenceRegularity.closedGraph_prod_assembly`, `economicBR_values_regular`, `kakutani_ready_of_supplied_identification` (1325); `FixedPointToolkit.kakutani_interface` / `closedGraph_not_hemicontinuity` (1277); draft 1565 already flagged duplicate | Nonempty/convex/closed-graph regularity and its failure boundaries (empty governed menu, full-taste household) are already assembled. Drop; instantiate inside 1647 where the fixed point is actually invoked. |
| 1626 | `SubsystemSolutionsNeedNotCompose` | COMPOSE | `JointFailure.no_eq_joint` (698) as ancestor only; draft 1566 `individually_feasible_jointly_not_NEGATIVE` (scalar, name only) | New NEGATIVE capstone for Gate A: household, firm and issuance solutions existing with no common fixed point in this economy is not in the base. Must be a concrete economy, not a scalar feasibility gap. |

Gate A readiness: **ready after the two drops.** 1619 and 1625 are
removed, 1617/1618/1620/1621/1622 are thin bridges, and the gate's real
content is 1623 + 1624 + 1626. Gate A fails if 1624 merely restates the
capped domain of 1322/1254 while claiming earned compactness.

### Milestone 42 — Household transition closure (1627–1636)

| Stage | Module | Class | Exact existing module/theorem reused | Disposition |
| ---: | --- | --- | --- | --- |
| 1627 | `DividendLabourTransition` | DROP-DUPLICATE | `TransitionDividendLabour.hours_path`, `labour_transition_exists`, `dividend_income_effect`, `stationary_recovers_A1` (1179), dating `DividendHours.dividend_equilibrium` (1107) | **Already proved.** Stage 1107 was extended to the transition at 1179, with wage/return/capital/share paths supplied. The residual — endogenising those paths — is 1636/1650, not a new stage. Drop. |
| 1628 | `EndogenousNonLabourIncome` | BRIDGE | `TransitionDividendLabour.hours_path` dividend definition `m i t = ρ t * (x t i * K t) / μ i` (1179); `EndogenousLabourAndHours.dividendIncome_aggregate` (1248); `DividendHours.dividend_equilibrium` (1107) | Identification bridge: `m_i,t` in the tuple **is** the 1179 dated dividend (plus named transfers). Do not redefine non-labour income; the derivation is complete once 1636 endogenises `ρ, x, K`. |
| 1629 | `TransitionSavingRule1117Bridge` | BRIDGE | `OwnerSavingPath.owner_optimal` / `saving_share` / `constant_share_negative` (1117); `OwnerTransition.policy_optimal` (1116); `WorkerCapital.worker_optimal` (1129); `JointHouseholdSaving.equilibrium` (1130) | Correctly named a bridge. Note 1129/1130 already feed the rule into budget and aggregate clearing (full depreciation, fixed labour); the bridge's only new work is the partial-depreciation, chosen-hours, many-type reading via 1177. |
| 1630 | `DerivedHouseholdSavingFractions` | COMPOSE | `HouseholdOptimalityBinding.kappa_pinned` and NEGATIVE `kappa_not_identified_on_path` (1318); `OwnershipShareMap.weights_derived_log` / `weights_derived_crra` (1257); `EndogenousIncomeExpenditureSaving.saving_weights_not_identified` (1249) | Core open leg. `κ` is currently pinned only under the named identification `par.κ = weightsOf par` (a hypothesis in 1318), and successor shares identify `κ` at most up to scale. Deriving `κ_i,t` from optimisation/wealth/patience/constraints — or proving the exact non-identification boundary — is new. Expect PARTIAL with the scale NEGATIVE carried in the headline. |
| 1631 | `DerivedAggregateSavingShare` | COMPOSE | `OwnerSavingPath.saving_share` / `share_eq_sstar_iff` (1117); `PartialDepreciationHouseholdSaving.saving_share_partial` / `stationary_share` (1177); `UnequalPatienceComputeGE.aggregate_saving_heterogeneous` (1181); `HouseholdSaving.saving_pinned` (1106) | New join: aggregate `s_t` from heterogeneous household rules along the transition, with 1106's stationary pin recovered as limit/special case. The pieces exist at separate tuples; the aggregation at the joint tuple does not. |
| 1632 | `JointConsumptionLabourPortfolio` | COMPOSE | `HouseholdOptimalityBinding.binding_of_regime` / `equilibrium_household_binding` (1318); `HouseholdBestResponseCorrespondence.crraDemandBR_membership` (1240); `HouseholdPortfolioComputeEquilibrium.portfolio_optimal` (1182) | New only if it proves joint choice (one argmax over consumption, hours, saving, portfolio) rather than re-reading the 1318 binding package, which is a read-off at a regime tuple. If drafted as a package restatement it becomes DROP-DUPLICATE of 1318. |
| 1633 | `EndogenousTransversality` | DROP-DUPLICATE | `TransversalityNoBubble.tvc_derived` / `bubble_without_tvc` (1272); `LucasTransversality` derived terminal term (297); `IntertemporalBudgetAndTVC.intertemporal_budget` (1328); `StochasticCRRAInfinite.transversality_leg` (1280) | Transversality derived from bounded holdings/prices, with the bubble NEGATIVE, already exists. Drop; cite `tvc_derived` inside 1648 and carry `bubble_without_tvc` as the boundary. |
| 1634 | `EulerSupergradientExistence` | COMPOSE | `ConcaveDecentral.planner_is_equilibrium` / `equilibrium_is_optimum` (1119, conditional); `LucasTransversality.crra_supergradient` / `log_sg` (297, specific utilities only) | Genuinely open: Stage 1119 states existence of Euler supergradients for the Class B optimum is not proved. Proving it, or bounding it to interior/smooth cases with a kink NEGATIVE, is new and hard. The 1119 conditional must not be quoted as unconditional before this stage closes. |
| 1635 | `HeterogeneousPatienceHouseholdClosure` | BRIDGE | `UnequalPatienceComputeGE.aggregate_saving_heterogeneous` (1181); `UnequalPatienceLimit.sharePath_eq_jointPath` (1259); `HeterogeneousCRRA.hetero_unique` (478); draft 1598 (name only) | Heterogeneous-patience dynamics exist. Bridge: transport them into the household block without representative collapse; closure itself is 1636. |
| 1636 | `HouseholdClosureFixedPoint` | COMPOSE | `HouseholdOptimalityBinding.equilibrium_household_binding` (1318); `DeterministicEndogenousEquilibrium.same_tuple_legs` (1321) as the compute-regime contrast; 1628–1635 above | Gate B capstone and first stopping point. New iff dividends, wages, returns and ownership are consistent at one tuple **with `s_t`, `κ_i,t`, `m_i,t` derived** in the Stage 1024 economy. Restating 1321's household leg is a duplicate. |

Gate B readiness: **conditional, and the condition is named.** The path
`s` (1631), `m_i` (1628) and returns (1629) can close by composition.
`κ_i` (1630) closes at best up to scale/identification, and
supergradients (1634) may close only on an interior subclass. Stopping
at 1636 is therefore a legitimate PARTIAL stopping point: household
transition closure with the exact remaining supplied/identified objects
named. It is not ready to be labelled PROVED in advance.

### Milestone 43 — Firm, issuance and ownership closure (1637–1646)

| Stage | Module | Class | Exact existing module/theorem reused | Disposition |
| ---: | --- | --- | --- | --- |
| 1637 | `EndogenousInvestmentDemand` | BRIDGE | `FirmOptimalComputeDemand.demand_derived` (1169); `OperatorCapacityInvestment.best_response_iff` (1161); `FirmComputeInvestmentFunding.derived_investment_terms` (1173); draft 1558 (name only) | Investment demand derived from prices/finance terms exists in the compute regime. Bridge into the joint tuple; do not re-derive the demand function. |
| 1638 | `IssuanceSupplyFromSaving` | COMPOSE | `IssuanceSettlement.settled_is_invest` / `settlement_derived` (1121); `ComputeEquityIssueClearing.issue_clears_at_pstar` (1208); `EquilibriumIssuance.equilibrium_price` (253); 1631 derived `s_t` | New link: issuance supply generated by the **derived** household saving of 1631, replacing the supplied issuance rule (`λ`, `γ` mechanics of Stages 1013–1014). The grant/transfer boundary at `λ < 1` from 1028 must be carried, not hidden. |
| 1639 | `InvestmentFinanceIdentityJoint` | DROP-DUPLICATE | `FirmComputeInvestmentFunding.funding_identity` (1173); `FundingPortfolioAndGoodsClosure.funding_by_construction` (1251); `DeterministicEndogenousEquilibrium.settlement_eq_investment_of_funding` (1321) | The identity issuance + retained earnings = investment at one tuple is already proved, including settlement = investment in 1321. Drop; cite inside 1646. |
| 1640 | `OwnershipTransitionJoint` | BRIDGE | `OwnershipShareMap.successor_simplex_floor` (1257); `OwnershipDynamicsRegimes.transferStep_simplex` (1297); `LeviesAndInheritance.levySuccessor_simplex_floor` (1261); drafts 1542/1544 (names only) | Successor, transfer and inheritance steps exist separately. Bridge: one next-distribution map over the tuple. No new share dynamics. |
| 1641 | `DividendWageDerivationJoint` | BRIDGE | `FactorPrices` rent/wage via `JointHouseholdSaving.rent_eq` / `wage_eq` (1130); `EndogenousLabourAndHours.wage_rent_consistency` (1248); `TransitionDividendLabour.hours_path` (1179) | Dividends and wages from one production/ownership state is an identification over existing factor prices. Bridge only. |
| 1642 | `SupplierParticipationJoint` | DROP-DUPLICATE | `SupplierFee.fee_exists` (720); draft 1559 `SupplierMaintenanceParticipation.participates_iff` (scalar); `StrictPrimaryParticipation` participation characterisations | Participation iff recognised payment covers cost is already characterised, twice. Drop; fold the participation residual into 1623/1646. Near-name collision with draft 1559. |
| 1643 | `EndogenousPriceClearingJoint` | COMPOSE | `JointGoodsLabourComputeClearing.joint_clearing_consistent` / `price_unique_slack` (1174); `EndogenousFactorPriceClearing.clearing_price_unique` (1320); `EndogenousPriceDiscovery.clearing_existence_uniqueness` (1388); drafts 1560/1563 (names only) | New joint content: goods, labour, capital-service and claim prices clearing simultaneously at the derived-saving tuple, beyond 1321's unit-cost price pin. The pin boundary must be stated; claiming genuine price formation from the pin alone overclaims. |
| 1644 | `StockFlowSolvencyJoint` | BRIDGE | `ESCBookBudgetDynamics.budget_lines_derived` / `solvency_preserved` (1252); `PathwiseSolvencyAndRiskSharing.pathwise_solvency_and_risk_sharing` (1334); drafts 1567/1575 (names only) | Balance-sheet/no-double-counting interface over the ESC book. Bridge; solvency machinery is not rebuilt. |
| 1645 | `RetainedEarningsDistributionJoint` | BRIDGE | `OptimalComputeRetentionPayout.optimal_retention_exists` / `payout_crowds_investment` (1212); `FundingPortfolioAndGoodsClosure.retained_distribution_split` (1251); draft 1573 (name only) | Retention/distribution choice exists. Bridge into ownership value at the tuple. |
| 1646 | `FirmIssuanceOwnershipFixedPoint` | COMPOSE | 1637–1645 above; `DeterministicEndogenousEquilibrium.same_tuple_legs` (1321) as contrast; `IssuanceSettlement.settlement_derived` (1121) | Gate C capstone and second stopping point. New iff investment is financed by derived saving/issuance (1638) and ownership reproduces (1640) at the same tuple with clearing prices (1643). |

Gate C readiness: **ready.** This is the strongest milestone: two drops
are pure duplicates, five bridges are thin, and the three COMPOSE
stages (1638, 1643, 1646) are well-posed joins of proved legs. Stopping
at 1646 gives firm/issuance/ownership closure conditional only on
Gate B's named residuals.

### Milestone 44 — Joint dynamic equilibrium theorem (1647–1656)

| Stage | Module | Class | Exact existing module/theorem reused | Disposition |
| ---: | --- | --- | --- | --- |
| 1647 | `FiniteHorizonJointEquilibrium` | COMPOSE | `EndogenousFiniteHorizonExistence.endogenous_equilibrium_exists` (1256); `FiniteHorizonEndogenousExistence.finite_existence_from_kernel` (1326); `DeterministicEndogenousEquilibrium.deterministic_exists` (1321); `EquilibriumCorrespondenceRegularity.kakutani_ready_of_supplied_identification` (1325, folded from dropped 1625) | **Highest duplicate risk in the programme.** Finite-horizon endogenous existence at a same-legs tuple is proved in the compute regime. This stage is COMPOSE only with derived `s_t/κ_i,t/m_i,t` (Gate B) and derived issuance/prices (Gate C) in the Stage 1024 economy, stated in the headline. Without that differentiation it is DROP-DUPLICATE of 1256/1321. |
| 1648 | `InfiniteHorizonJointLimit` | COMPOSE | `InfiniteReproducingEconomy.same_tuple_legs` / `viability_criterion` (1331); `FiniteToInfinite.finite_to_infinite_limit` (1271); `UniformFiniteHorizonBounds.truncated_diagonal_limit` (1327); `TransversalityNoBubble.tvc_derived` (1272, folded from dropped 1633) | New join: the limit must preserve derived household/firm objects, transversality and viability together. Diagonal-limit machinery exists; preservation of the derived objects does not. |
| 1649 | `StationaryJointEndogenousEquilibrium` | BRIDGE | `StationaryDividendEquilibrium.equilibrium_exists_unique` / `household_optimal` / `saving_share_unique`; `EndogenousStationaryGE` (1131); `StationaryIntegratedPath.stationary_integrated_exists` (1273); draft 1593 (name only) | Stationary joint equilibrium with derived saving and dividend income already exists (single patience, supplied `κ` split). Bridge: recover 1028/1106/1107 as special cases and insert 1630's derived `κ`. Not a new existence theorem. |
| 1650 | `TransitionJointEquilibriumPath` | COMPOSE | `NonStationaryEquilibrium.exists_nonstationary` (1038); `OwnerSavingPath.constant_share_negative` (1117); `TransitionDividendLabour.labour_transition_exists` (1179, paths supplied there, derived here) | Core new theorem of the milestone: the non-stationary path itself is the equilibrium object, with the paths 1179 supplied now derived. This, not 1649, is where transition closure is earned. |
| 1651 | `JointEquilibriumUniquenessConditions` | BRIDGE | `JointUnique.unique` (977); path-uniqueness family (`PathUniquenessSharp`, `PathUniquenessHetero`); `IntegratedStability.contract_tendsto` (1016) | Contraction/monotonicity uniqueness machinery exists. Bridge: state the conditions on the joint map and the exact failure boundary; do not re-prove contraction. |
| 1652 | `JointEquilibriumMultiplicityNegative` | BRIDGE | `CRRAMultiplicity.multiplicity_exhibit` (1283); `OverlapMultipleEquilibria` exact budgets/clearing; `CoordinationLockIn.two_equilibria` (1305); `ComputeEquilibriumMultiplicityBoundaries.fibre_characterisation` (1245) | Multiplicity exhibits exist. Bridge: map named parameter/institution regimes onto the joint tuple. A fresh scalar multiplicity example is a duplicate. |
| 1653 | `EquilibriumSelectionViabilityKernel` | COMPOSE | `WholeDomainSuccessorClosure.kernel_good` / `kernel_maximal` (1324); `ComputeEquilibriumViability.viable_equilibrium_exists_iff_cumulative` (1246); drafts 1587–1591 (names only, themselves duplicates of 1324/1326) | New selection theorem: which joint equilibria lie inside the reproductive kernel. Kernel is imported, never redefined. |
| 1654 | `JointEquilibriumStability` | BRIDGE | `IntegratedStability.step_tendsto` (1016); `EndogenousStationaryConvergence.endogenous_stationary_converges` (1330); `ComputeTransitionStability.convergence` (1185); draft 1594 (name only) | Transport existing stability to the joint fixed point. Global basin claims exceed the base; expect local stability PROVED, global PARTIAL. |
| 1655 | `StochasticJointEquilibriumPartialDepreciation` | DROP-DUPLICATE | `StochasticWorkerOwnerGEPartialDepreciation.clearing_every_history`, `owner_optimal_pathwise`, `worker_euler_statewise`, `saving_share_state_contingent` (1193); `StochasticEndogenousEquilibrium.clearing_leg` (1336); `StochasticHouseholdFirmOptimality.household_clearing_exists` (1335) | **Already proved.** The roadmap premise — extend Stage 1118 beyond full depreciation inside the joint system — was closed at 1193. Drop; cite 1193 as the stochastic leg inside 1656. |
| 1656 | `JointEndogenousEquilibriumCapstone` | COMPOSE | 1636 + 1646 + 1647–1655 above; `FinalCapstone.final_capstone` (1290) and `InfiniteCapstone` (1276) as conjunction-format contrasts; draft 1596 (name only) | Primary theorem and primary stopping point, Gate D. Accepted only as a common-fixed-point statement with the supplied-vs-derived table from 1618 updated leg by leg. A conjunction of subsystem theorems — the format of earlier capstones — is explicitly not closure, per the roadmap's own Gate D. |

Gate D readiness: **conditional on differentiation.** 1656 is earnable
exactly to the extent that 1630/1634 (Gate B) and 1647's differentiation
from Stages 1256/1321 are honestly closed. If `κ` remains
identified-only-up-to-scale or supergradients remain interior-only,
1656 is PARTIAL with those hypotheses in the statement — still the
correct primary stopping point, but not a PROVED capstone. Drafting
1647–1656 before Gate B residuals are named would bake the supplied
objects into the capstone.

### Milestone 45 — Institutions, generality and release (1657–1666)

| Stage | Module | Class | Exact existing module/theorem reused | Disposition |
| ---: | --- | --- | --- | --- |
| 1657 | `GovernanceInsideJointEquilibrium` | COMPOSE | `GovernedEconomyFinite.governed_equilibrium_exists` (1270); `MarkovPerfectGovernanceExistence.admissible_equilibrium_exists` (1337); `GovernanceProductionFeedback.governed_equilibrium_of_feedback_closure` (1339); drafts 1501/1581 (names only) | Governed equilibrium exists; governance inside the **same** fixed point as derived saving/issuance/prices is the new join. |
| 1658 | `ClaimConversionPowerJoint` | BRIDGE | Draft 1486 `ClaimConversionPower.headline` (scalar interface, name only); `CaptureConcentration.herfindahl_ge` (1083); draft 1582 (name only) | P9 productive/institutional/constitutional reading at equilibrium. Bridge over concentration/power measures; the draft scalar gaps are not a proved leg. |
| 1659 | `ContestabilityEquilibriumBoundary` | BRIDGE | Drafts 1477/1510 contestability interfaces (names only); `Entrenchment.entrenchment_headline` (1289); draft 1584 (name only) | Contestability/capture boundary transported to the joint equilibrium. Bridge; capture NEGATIVE cited from 1289, not re-derived. |
| 1660 | `MultiSectorJointEquilibrium` | BRIDGE | `MultiSectorProductionNetwork.gross_exists_unique` (1347); `JointGoodsLabourComputeClearing.joint_clearing_consistent` (1174); drafts 1527/1563/1597 (names only) | Multi-sector gross-output existence/uniqueness is proved. Bridge: sector-index the tuple without redefining it, per the roadmap's own constraint. |
| 1661 | `HeterogeneousJointEquilibrium` | COMPOSE | `HeterogeneousIssuance.clearing_exists` (356); `HeterogeneousFirmTechnology.active_iff_cutoff` (1368); `HeterogeneousHouseholdWelfare.pareto_trans` (1353); 1635 bridge; draft 1598 (name only) | Full heterogeneity (households, firms, owners, institutions) at one joint fixed point is a new composition; the separate heterogeneity layers exist. |
| 1662 | `PostWageJointEquilibriumRegime` | BRIDGE | Post-wage drafts 1441/1446 (flagged duplicate capstones in their audit), 1498, 1604 (names only); `HouseholdIncomeWithoutWages.income_zero_wage` (draft) | Special-case identification only: post-wage regime as a restriction of the joint tuple. No new post-wage economics; near-name collisions listed above. |
| 1663 | `ComparativeDebtOwnershipJointEquilibrium` | DROP-DUPLICATE | `OwnershipDebtCapstone.ownership_debt_capstone` (1302); `ComparativeFinancialArchitecture.investment_comparison` (1410); `RegimeComparisonFrame.restriction_recovers_r0` (1293); drafts 1572/1605 (names only) | Matched ownership-vs-debt/grant comparison is already proved under matched assumptions. Drop; fold the joint-equilibrium reading into 1665's boundary table. |
| 1664 | `JointEquilibriumIdentification` | COMPOSE | `ObservableImplicationsOfOwnershipEconomies.ownership_income_implication` (1407); `IdentificationLimits.observables_pair` (1313); `StructuralIdentificationAndCalibration.observational_equivalence_boundary` (1408); drafts 1462/1489/1610 (names only) | New falsifier content: observable implications distinguishing joint equilibrium from mere viable-path existence. Must state a prediction that can fail, not an identification margin. |
| 1665 | `JointEquilibriumFlagshipTheorem` | BRIDGE | `FinalCapstone.final_capstone` (1290); 1656 capstone; draft 1615 (name only) | Paper-ready assembly of 1656 + 1657–1664 with negative atlas. Bridge only; any theorem content beyond 1656 belongs in 1656, not here. |
| 1666 | `JointEndogenousEquilibriumRelease` | DROP-DUPLICATE | `GeneralProductiveOwnershipTheoryRelease.general_productive_ownership_theory_release` (1416); `EndogenousReproducingEconomyRelease.release_ready_iff` (1366); drafts 1515/1616 scalar gates (names only) | Release is a process gate (full build, zero warnings, axiom audit, manifest/docs, identity, DOI), not a theorem stage; scalar release-gate formalisations already exist three times. Drop as a Lean stage; keep Gate E as the roadmap checklist it already is. |

Gate E readiness: **not ready, and not a drafting question.** Gate E
opens only after Gate D closes with its label earned, the full build is
green with zero warnings, and the manifest/docs/identity checks pass.
1666 adds no formal content toward that.

## Supplied-vs-derived closure path

Each object supplied at the boundary, where it is already partially
closed, the stage that must close it, and the residual that survives if
that stage only partially succeeds.

| Object | Supplied in | Already closed (published) | Closing stage(s) | Residual risk |
| --- | --- | --- | --- | --- |
| Aggregate saving share `s` | Stage 1024 economy field `e.s`; constant along every 1028 path | Stationary pin `HouseholdSaving.saving_pinned` (1106); nonconstant owner share `OwnerSavingPath.saving_share` (1117); partial-depreciation share (1177); heterogeneous aggregate (1181) | 1631 derives `s_t`; 1636/1650 feed it into the tuple/path | Limit `s_t → s*` needs 1654 stability; without it 1106 is recovered only as a special case, not a limit |
| Household fractions `κ_i` | Economy field `e.κ`; stationary split is the `stepK γ λ κ` fixed point | Patience weights `OwnershipShareMap.weights_derived_log/crra` (1257); `HouseholdOptimalityBinding.kappa_pinned` (1318) **under a named identification hypothesis**; NEGATIVE `kappa_not_identified_on_path` (1318), `saving_weights_not_identified` (1249) | 1630 derives `κ_i,t`; 1636 closes the block | **Highest residual risk.** Successor shares identify `κ` at most up to scale; 1630 may prove derivation only modulo scale/identification, keeping 1636/1656 PARTIAL |
| Non-labour incomes `m_i` | Economy field `e.m` in the hours decision | Stationary dividends `DividendHours.dividend_equilibrium` (1107); dated dividends `m i t = ρ t * (x t i * K t) / μ i` with paths supplied (1179); aggregate `dividendIncome_aggregate` (1248) | 1628 identification; 1636 endogenises `ρ, x, K`; 1641 dividend/wage joint derivation | Transfers beyond dividends must be named in 1628 or they re-enter as supplied income |
| Return path `R_t` | Any positive sequence in `OwnerTransition.policy_optimal` (1116) | Generated return `OwnerSavingPath.rk`/`Rk` with optimality along it (1117), but not fed into issuance/ownership/clearing; partial depreciation (1177); state-contingent (1193) | 1629 bridge; 1641/1643 derive returns from clearing prices; 1646/1650 common fixed point | Circularity is the point of the fixed point: returns derived from prices that clear given saving at those returns. Existence is 1647, not 1629 |
| Euler supergradients `d_t` + transversality | Supplied in `ConcaveDecentral.planner_is_equilibrium` (1119): supergradients and `β^T d_T a_{T+1} → 0` are hypotheses | Specific utilities only: `LucasTransversality.crra_supergradient`/`log_sg` (297); transversality itself derived `TransversalityNoBubble.tvc_derived` (1272) | 1634 existence/bounds; transversality cited from 1272 inside 1648 (1633 dropped) | Kink/interiority: Class B optimum may have no supergradient at a corner. 1634 may close only on an interior subclass, capping 1656's label |
| Prices `w, r, p` and issuance rule `λ, γ` | Factor prices derived in 1028, but issuance mechanics supplied; unit price `(1-δ)K_t`, grant transfer at `λ < 1` | Clearing `JointGoodsLabourComputeClearing` (1174), factor-price clearing (1320), settlement `IssuanceSettlement.settlement_derived` (1121); price pinned at unit cost in 1321 | 1638 issuance from derived saving; 1643 simultaneous clearing; 1646 block fixed point | Claiming price formation beyond the unit-cost pin without new content overclaims; `λ < 1` grant transfer must stay visible in 1638/1656 |
| Patience heterogeneity `β_i` | Single `β` in 1106/1107/1116–1119 and the stationary dividend equilibrium | Unequal patience dynamics and aggregate saving (1181), limit identification (1259), heterogeneous CRRA (478) | 1635 bridge; 1630/1631 use it; 1661 full heterogeneity | Representative-household collapse must be excluded by a NEGATIVE/witness, not asserted |

Stage-by-stage verdict on the closure path: 1618 names every supplied
object; 1628–1629 close `m_i` and returns as identifications; 1630–1631
are the only stages that can derive `κ_i,t` and `s_t`; 1634 is the only
stage that can discharge 1119's supergradients; 1636 is the first point
at which `s`, `κ`, `m` can be claimed derived together, and only to the
extent 1630 succeeded; 1638/1643 close issuance and prices; 1646 closes
the firm block; 1647–1650 lift closure to finite/infinite/transition
equilibrium; 1656 may claim exactly what 1636 + 1646 earned, no more.
No later stage (1657–1665) closes a supplied object; they generalise a
closure already earned or they generalise a PARTIAL.

## Flagged duplicates (summary)

Drop as stages, fold residuals into the keeper named:

1. **1619** — exact name collision with published Stage 1240; mechanism
   duplicate. Keeper: 1632.
2. **1625** — regularity assembled at Stage 1325. Keeper: 1647.
3. **1627** — transition dividend-labour proved at Stage 1179.
   Keeper: 1636/1650 (endogenising the supplied paths).
4. **1633** — transversality derived at Stages 297/1272. Keeper: 1648.
5. **1639** — funding identity proved at Stages 1173/1251/1321.
   Keeper: 1646.
6. **1642** — supplier participation characterised at Stage 720 and
   draft 1559. Keeper: 1623/1646.
7. **1655** — stochastic partial-depreciation joint equilibrium proved
   at Stage 1193. Keeper: 1656 (cite as stochastic leg).
8. **1663** — matched debt/ownership comparison proved at Stages
   1293/1302/1410. Keeper: 1665 boundary table.
9. **1666** — release gate is process, scalar versions exist at
   1366/1416 and drafts 1515/1616. Keeper: Gate E checklist.

Conditional duplicates — COMPOSE only under the stated differentiation,
otherwise drop: **1632** (vs 1318 binding read-off), **1647** (vs
1256/1321 compute-regime existence), **1624** (vs capped domains
1322/1254), **1656** (vs conjunction capstones 1276/1290).

## Gate and stopping-point readiness

| Gate / stop | Readiness | Condition |
| --- | --- | --- |
| Gate A (1626) | Ready after drops | 1619/1625 dropped; 1624 earns bounds or is labelled PARTIAL; 1626 is a concrete-economy NEGATIVE |
| Gate B / stop 1636 | Conditional PARTIAL stop | `s_t`, `m_i,t`, returns close by composition; `κ_i,t` up to scale (1630) and supergradients interior-only (1634) are the named residuals. Legitimate stopping point with honest label |
| Gate C / stop 1646 | Ready | Strongest milestone; closure conditional only on Gate B residuals carried explicitly |
| Gate D / stop 1656 (primary) | Conditional | Earnable exactly as far as 1630/1634 closed and 1647 is differentiated from 1256/1321 in the headline. Conjunction format fails the gate by the roadmap's own rule |
| Gate E / stop 1666 | Not ready | Process gate after Gate D: green full build, zero warnings, axiom audit, manifest/docs sync, identity. No Lean stage required |

Recommended drafting order implied by the audit: bridges and Gate A
COMPOSE stages first (1617–1626 minus drops), then 1628–1632, with
1630 and 1634 started early because they are the long poles for every
later label; Gate C in parallel; M44 only after Gate B residuals are
named in writing; M45 last, minus 1663/1666. Every stage: NEGATIVE,
non-vacuity witness, supplied-vs-derived table updated from 1618,
honest label, qualified `#print axioms`, and the named published
theorem inside the headline proof — token citations and scalar margin
layers are the failure mode the draft audits already documented, and
repeating them here would duplicate 1417–1616 rather than close
1028/1106–1119.
