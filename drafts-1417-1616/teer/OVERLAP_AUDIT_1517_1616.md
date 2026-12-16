# Overlap audit — TEER Stages 1517–1616 vs existing programme

Date: 2026-12-16. Separate drafts only; no integration, push, or status change.
Scope checked: `~/workspace/lean-local-check/repo/formal/` (1,261 modules),
post-wage drafts `~/workspace/drafts-1417-1466/`, Full Formula drafts
`~/workspace/drafts-1467-1516/`, and `ROADMAP_TEER_1517_1616.md`.
Method: each roadmap stage matched by mechanism to the nearest existing
module; theorem names verified by grep in the formal source (draft theorem
names verified in the draft files). Classification: **NEW** = no existing
module proves the mechanism in substance; **EXTENDS** = real new scalar/join
content specialising existing machinery; **DUPLICATE-bridge** = headline
already proved in substance, so the stage may only be a bridge/interface
corollary citing it, or be dropped. No stage may redefine the canonical
state, viability kernel, ESC settlement, organs, or Gamma: those are
imported/cited whole (`CanonicalEconomicState`,
`FiniteHorizonEndogenousExistence`/`WholeDomainSuccessorClosure`,
`RecognisedReceipts`/`EscPrimitives`, Full Formula drafts 1467–1516).

Counts: NEW 8 · EXTENDS 49 · DUPLICATE-bridge 43 · total 100.

| Stage | Module | Class | Exact existing module/theorem reused | Disposition |
| ---: | --- | --- | --- | --- |
| 1517 | `EconomicActorOntology` | NEW | HouseholdState / EnterpriseOwnership: `HouseholdState.wealth_sum` | Typed actor kinds are not in base; scalar typing layer only, wealth accounting cited, not redefined. |
| 1518 | `ProductiveAssetOntology` | EXTENDS | ComputeAssetRegister / NaturalCapitalAndClimateTransition: `ComputeAssetRegister.idle_degraded_bounds` | Asset taxonomy extends register/natural-capital stocks; no new stock dynamics. |
| 1519 | `CanonicalEconomicStateTEEROntology` | DUPLICATE-bridge | CanonicalEconomicState (1317) / draft 1467: `CanonicalEconomicState.witness_coherent_and_values` | Bridge only: read-off projection of imported State; redefining state forbidden. |
| 1520 | `EconomicActionAndEventSeparation` | NEW | EventsToStates / EvidenceInterface: `EvidenceInterface.false_reports_settle` | Decision/action/event/record separation is new typing; recognition machinery cited. |
| 1521 | `OwnershipRightsOntology` | EXTENDS | ControlRights / RightsObligations: `ControlRights.aligned_iff` | Rights taxonomy extends control/income wedge; no rival rights object. |
| 1522 | `ContractualClaimOntology` | EXTENDS | RightsObligations / EscPrimitives: `RightsObligations.no_recognition_no_duty` | Claim typing over existing Obligation/Contract; ESC not redefined. |
| 1523 | `InstitutionalRuleOntology` | EXTENDS | ConstitutionTransition / GovernanceFeedbackAndAmendment: `ConstitutionTransition.d_le_sum` | Rule/amendment typing extends constitution layer. |
| 1524 | `FinancialStockOntology` | EXTENDS | EscPrimitives / PaymentMediaAndSettlementEquilibrium: `EscPrimitives.price_not_probability` | Stock typing extends existing instruments; settlement cited. |
| 1525 | `EconomicTransitionSemantics` | EXTENDS | TransitionPath / CanonicalEconomicState: `TransitionPath.path_pos` | Admissibility scalar layer over existing paths; transition T not redefined. |
| 1526 | `TwoSectorTwoOwnerReferenceEconomy` | EXTENDS | SectorInvestment / CanonicalEconomicState: `SectorInvestment.log_shares_feasible` | Reference instance joins sector shares to canonical witness; Gate A scalar only. |
| 1527 | `TwoSectorProductionTechnology` | EXTENDS | JointProduction / MultiSectorProductionNetwork: `JointProduction.supply_optimal` | Two-sector specialisation of joint/multi-sector production. |
| 1528 | `InputOutputRequirementMatrix` | DUPLICATE-bridge | HawkinsSimon / MultiSectorProductionNetwork: `HawkinsSimon.productive_iff_solution` | Bridge: coefficient matrix already Leontief/network; add TEER reading only. |
| 1529 | `ProductiveCapacityConstraints` | EXTENDS | CapacityReplacement / FirmSupply: `CapacityReplacement.no_replacement_decays` | Capacity/utilisation bounds extend replacement decay. |
| 1530 | `MaterialBalanceEquilibrium` | DUPLICATE-bridge | MultiSectorProductionNetwork / SelfReproduction: `SelfReproduction.one_good_stock` | Bridge: material balance is net_eq_final/one-good stock; scalar balance only. |
| 1531 | `EndogenousCapitalDepreciation` | EXTENDS | DepreciationGolden / CapacityReplacement: `DepreciationGolden.D_pos` | Heterogeneous depreciation scalar extension; stationary stock cited. |
| 1532 | `MaintenanceAndReplacementProduction` | EXTENDS | EscReplacementAndDistribution: `EscReplacementAndDistribution.topUp_bounds` | Maintenance funding extends ESC top-up; ESC not redefined. |
| 1533 | `InvestmentGoodsConversion` | EXTENDS | InstalledCapital / ComputeAssetRegister: `InstalledCapital.capacity_law` | Conversion lag scalar layer over capacity law. |
| 1534 | `JointCapitalReplacementEquilibrium` | EXTENDS | CapacityReplacement: `CapacityReplacement.gap_closed` | Two-sector joint replacement from one-sector gap closure. |
| 1535 | `PhysicalReproductionExistence` | DUPLICATE-bridge | SelfReproduction / HawkinsSimon: `SelfReproduction.one_good_stock` | Bridge: existence already Leontief; state TEER sufficient scalar condition. |
| 1536 | `PhysicalViabilityCharacterisation` | EXTENDS | ViabilityForever / FiniteHorizonEndogenousExistence: `ViabilityForever.reserve_criterion` | Physical slice of viability; kernel not redefined. |
| 1537 | `ProductiveOwnershipMatrix` | EXTENDS | OwnershipComposition / ClaimantHouseholds: `OwnershipComposition.vec_sum` | Owner-by-asset matrix extends share-vector conservation. |
| 1538 | `OwnershipRightsBundle` | EXTENDS | ControlRights: `ControlRights.outside_loss` | Bundle compatibility extends control/income wedge. |
| 1539 | `ResidualControlAllocation` | EXTENDS | ControlRights / VotingPower: `ControlRights.aligned_iff` | Legal vs effective control scalar wedge. |
| 1540 | `ProductiveIncomeEntitlement` | DUPLICATE-bridge | OwnershipDistribution: `OwnershipDistribution.capital_income_share` | Bridge: entitlement share already proved; TEER reading only. |
| 1541 | `OwnershipLiabilityAndRiskIncidence` | EXTENDS | LimitedLiability / LossIncidenceRegimes: `LimitedLiability.split` | Liability cap/incidence extends loss splitting. |
| 1542 | `OwnershipTransferAndInheritance` | EXTENDS | Inheritance / OwnerTransition: `Inheritance.division_closed` | Transfer/succession extends division/levy dynamics. |
| 1543 | `EndogenousOwnershipIssuance` | DUPLICATE-bridge | EquilibriumIssuance / OwnershipShareMap: `EquilibriumIssuance.post_trade_share` | Bridge: issuance already derived; join to capital formation only. |
| 1544 | `OwnershipTransitionFromEconomicEvents` | EXTENDS | StatesToRights / RecognisedReceipts: `StatesToRights.rights_balance` | Event-to-rights join; recognition cited, not rebuilt. |
| 1545 | `OwnershipClaimConsistency` | DUPLICATE-bridge | RightsObligations / EnterpriseOwnership: `RightsObligations.duty_eq_right` | Bridge: no-overissue is duty=right/no-double-count. |
| 1546 | `OwnershipReproductionProposition` | EXTENDS | OwnershipComposition / IntergenerationalOwnershipReproduction: `OwnershipComposition.vec_sum` | Gate B proposition composing share conservation; PARTIAL. |
| 1547 | `ProductiveEventGeneration` | DUPLICATE-bridge | EconomicEventRecognition / EventsToStates: `EconomicEventRecognition.package_nothing_unrecognised` | Bridge only; event generation already in ESC layer. |
| 1548 | `EvidenceRecordAndProvenance` | DUPLICATE-bridge | EvidenceInterface / AdversarialEvidenceAndTruth: `EvidenceInterface.honest_accepts` | Bridge: evidence/quorum already formalised. |
| 1549 | `InstitutionalEventRecognition` | DUPLICATE-bridge | RecognisedReceipts / EconomicEventRecognition: `RecognisedReceipts.unrecognised_unpaid` | Bridge: recognition-to-payment already proved. |
| 1550 | `RecognitionErrorAndContestation` | EXTENDS | DisputeAppealAndResolution / AppealsCorrection: `AppealsCorrection.appeal_helps` | Error/contestation taxonomy over appeal machinery. |
| 1551 | `EventStateTransitionConsistency` | DUPLICATE-bridge | EventsToStates: `EventsToStates.state_valid` | Bridge: paid/finalised/recognised inclusions already proved. |
| 1552 | `StateContingentContractFormation` | DUPLICATE-bridge | StateContingentContractFormation (formal): `StateContingentContractFormation.obligations_form_claims` | Bridge: same-named formal module exists; do not duplicate. |
| 1553 | `ContractualClaimFulfilment` | EXTENDS | StatesToRights / ContractLifecycle: `StatesToRights.settled_mono` | Fulfilment states extend settled monotonicity. |
| 1554 | `ClaimPriorityAndAssetEncumbrance` | DUPLICATE-bridge | CreditorPriority / PriorityWaterfall: `CreditorPriority.absolute_priority` | Bridge: priority waterfall already proved. |
| 1555 | `DisputeAppealAndEconomicResolution` | DUPLICATE-bridge | DisputeAppealAndResolution (formal): `DisputeAppealAndResolution.standing_leg` | Bridge: same-named formal module exists. |
| 1556 | `ESCClaimReconciliation` | DUPLICATE-bridge | ESCIntegratedSettlementEquilibrium / RecognisedReceipts: `RecognisedReceipts.receipts_telescope` | Bridge: reconciliation is receipts telescope; ESC not redefined. |
| 1557 | `HouseholdDecisionCorrespondence` | DUPLICATE-bridge | HouseholdBestResponseCorrespondence: `HouseholdBestResponseCorrespondence.crraDemandBR_membership` | Bridge: household BR correspondence already derived. |
| 1558 | `FirmProductionAndInvestmentChoice` | EXTENDS | FirmSupply / OperatorCapacityInvestment: `OperatorCapacityInvestment.best_response_iff` | Firm choice joins supply and capacity investment. |
| 1559 | `SupplierMaintenanceParticipation` | EXTENDS | SupplierFee / EscReplacementAndDistribution: `SupplierFee.fee_exists` | Participation derived from fee vs cost; not supplied. |
| 1560 | `DecentralisedPriceCoordination` | DUPLICATE-bridge | DecentralisedEquilibriumImplementation: `DecentralisedEquilibriumImplementation.price_alignment_iff_and_gap` | Bridge: price alignment/gap already characterised. |
| 1561 | `ContractualCoordinationEquilibrium` | EXTENDS | ContractGovernanceCorrespondence: `ContractGovernanceCorrespondence.fixed_rule_esc_determinate` | Contract coordination extends fixed-rule determinacy. |
| 1562 | `CooperativeAllocationEquilibrium` | EXTENDS | IncentiveCompatibleAllocation / AllocationVote: `IncentiveCompatibleAllocation.allocation_exhaustion_and_exclusivity` | Cooperative allocation over exhaustion/exclusivity. |
| 1563 | `MultiSectorMarketClearing` | DUPLICATE-bridge | JointGoodsLabourComputeClearing: `JointGoodsLabourComputeClearing.joint_clearing_consistent` | Bridge: joint clearing already proved. |
| 1564 | `InformationAndIncentiveCompatibility` | DUPLICATE-bridge | IncentiveCompatibleAllocation: `IncentiveCompatibleAllocation.truthful_efficiency` | Bridge: revelation/DSIC already proved. |
| 1565 | `EconomicEquilibriumCorrespondence` | DUPLICATE-bridge | EquilibriumCorrespondenceRegularity: `EquilibriumCorrespondenceRegularity.closedGraph_prod_assembly` | Bridge: closed-graph regularity already assembled. |
| 1566 | `CoordinationCompatibilityTheorem` | EXTENDS | DecentralisedEquilibriumImplementation / JointGoodsLabourComputeClearing: `DecentralisedEquilibriumImplementation.implementation_conditions` | Gate C composition; compatibility not supplied. |
| 1567 | `IntegratedStockFlowAccounts` | EXTENDS | ESCBookBudgetDynamics / CanonicalEconomicState: `ESCBookBudgetDynamics.budget_lines_derived` | Stock-flow join over derived budget lines. |
| 1568 | `FinancialAssetLiabilityCounterparts` | DUPLICATE-bridge | RightsObligations / EnterpriseOwnership: `EnterpriseOwnership.no_double_count` | Bridge: counterpart identity is no-double-count. |
| 1569 | `PaymentInstrumentAndSettlementEquilibrium` | DUPLICATE-bridge | PaymentMediaAndSettlementEquilibrium (formal): `PaymentMediaAndSettlementEquilibrium.settlement_equilibrium_bundle` | Bridge: same-named formal module exists. |
| 1570 | `EndogenousLiquidityAndReserves` | DUPLICATE-bridge | EndogenousLiquidityDemand: `EndogenousLiquidityDemand.optimal_balance` | Bridge: liquidity demand already derived. |
| 1571 | `IntertemporalBudgetConsistency` | DUPLICATE-bridge | IntertemporalBudgetAndTVC: `IntertemporalBudgetAndTVC.intertemporal_budget` | Bridge: dated budgets already joined. |
| 1572 | `OwnershipDebtAndGrantFinancing` | EXTENDS | OwnershipDebtCapstone / ComparativeFinancialArchitecture: `OwnershipDebtCapstone.channels_exact` | Matched comparison extends channel accounting. |
| 1573 | `RetainedEarningsAndDistributionChoice` | EXTENDS | EscReplacementAndDistribution: `EscReplacementAndDistribution.distributions_only_free` | Surplus split extends distributions-only-from-free-cash. |
| 1574 | `FinancialClaimNoDoubleCounting` | DUPLICATE-bridge | EnterpriseOwnership / ComputeAssetRegister: `ComputeAssetRegister.no_double_count` | Bridge: no-double-count already proved twice. |
| 1575 | `FinancialSolvencyAndEnterpriseResolution` | EXTENDS | SolvencyByConstruction / LossIncidenceRegimes: `SolvencyByConstruction.default_iff` | Solvency/resolution extends default characterisation. |
| 1576 | `FinancialViabilityCharacterisation` | EXTENDS | ViabilityForever / ESCBookBudgetDynamics: `ESCBookBudgetDynamics.solvency_preserved` | Financial slice joined to physical slice; kernel cited. |
| 1577 | `InstitutionalStateTransition` | EXTENDS | ConstitutionTransition / MarkovGovernance: `MarkovGovernance.stationary_value_exists_unique` | Institutional transition extends governance Markov layer. |
| 1578 | `InstitutionalMaintenanceAndCost` | NEW | GovernanceFeedbackAndAmendment: `GovernanceFeedbackAndAmendment.audit_attest_feedback` | Upkeep cost of institutions as productive claim is new scalar layer. |
| 1579 | `EnforcementCapacityAndCompliance` | EXTENDS | SeparationOfComputePowers / EvidenceInterface: `SeparationOfComputePowers.separation_blocks_single_actor` | Compliance from capacity/incentives, not supplied. |
| 1580 | `CollectiveDecisionAndAmendment` | DUPLICATE-bridge | VotingRulesOnMenu / GovernanceFeedbackAndAmendment: `VotingRulesOnMenu.majority_beats_characterisation` | Bridge: voting/amendment already characterised. |
| 1581 | `GovernancePreferenceAndPayoffEquilibrium` | EXTENDS | MarkovGovernance / AllocationVote: `MarkovGovernance.mixed_stationary_equilibrium_exists` | Governance choice derived from payoffs. |
| 1582 | `OwnershipPowerAndInfluence` | EXTENDS | CaptureConcentration / PowerConcentration: `CaptureConcentration.herfindahl_ge` | Ownership-to-power (P9) scalar extension; organs/Gamma not redefined. |
| 1583 | `EndogenousInstitutionalRuleEvolution` | EXTENDS | GovernanceFeedbackAndAmendment / draft 1486: `GovernanceFeedbackAndAmendment.menu_successor_valid` | Rule evolution composing feedback; claim-conversion cited in prose. |
| 1584 | `InstitutionalCaptureAndEntrenchment` | DUPLICATE-bridge | Entrenchment / CaptureConcentration: `Entrenchment.entrenchment_headline` | Bridge: capture/entrenchment already proved. |
| 1585 | `InstitutionalSuccessionAndRecovery` | EXTENDS | ConstitutionTransition: `ConstitutionTransition.phase_in` | Succession/recovery extends phase-in transition. |
| 1586 | `InstitutionalReproductionProposition` | EXTENDS | UnifiedConstitution / GovernanceFeedbackAndAmendment: `UnifiedConstitution.unified_constitution` | Gate D composition; PARTIAL until upkeep derived. |
| 1587 | `UnifiedReproductiveViabilitySet` | DUPLICATE-bridge | FiniteHorizonEndogenousExistence / draft 1499: `FiniteHorizonEndogenousExistence.kernelAt_mono` | Bridge: V* is kernel intersection; do not redefine kernel. |
| 1588 | `EndogenousTransitionCorrespondence` | DUPLICATE-bridge | WholeDomainSuccessorClosure / draft 1469: `WholeDomainSuccessorClosure.mem_kernel_iff_successor` | Bridge: successor correspondence already kernel-characterised. |
| 1589 | `JointViabilityInvariance` | DUPLICATE-bridge | WholeDomainSuccessorClosure: `WholeDomainSuccessorClosure.kernel_good` | Bridge: invariance is kernel_good. |
| 1590 | `MaximalReproductiveViabilityKernel` | DUPLICATE-bridge | WholeDomainSuccessorClosure: `WholeDomainSuccessorClosure.kernel_maximal` | Bridge: maximality already proved. |
| 1591 | `ReproductiveKernelExistence` | DUPLICATE-bridge | FiniteHorizonEndogenousExistence / draft 1470: `FiniteHorizonEndogenousExistence.finite_existence_from_kernel` | Bridge: existence from kernel already proved; non-vacuity witness required. |
| 1592 | `InfiniteReproductiveTrajectory` | DUPLICATE-bridge | InfiniteReproducingEconomy / ViabilityForever: `InfiniteReproducingEconomy.viability_criterion` | Bridge: infinite path criterion already proved. |
| 1593 | `StationaryReproductiveEquilibrium` | DUPLICATE-bridge | StationaryOwnershipEquilibrium / EndogenousStationaryGE: `StationaryOwnershipEquilibrium.stationary_ownership_equilibrium` | Bridge: stationary equilibrium already exists in base. |
| 1594 | `ReproductiveEquilibriumStability` | EXTENDS | AsymptoticStability / TatonnementStability: `AsymptoticStability.tatonnement_distance_antitone` | Stability limits extend Lyapunov/tatonnement layer. |
| 1595 | `ReproductiveFeasibilityGapTheorem` | NEW | ViabilityForever / draft 1504: `ViabilityForever.shock_below_upkeep_kills_forever` | Gap G=V_P minus V* non-empty by construction is genuinely new join. |
| 1596 | `GeneralReproductiveViabilityCapstone` | EXTENDS | EndogenousReproducingEconomy / draft 1499: `EndogenousReproducingEconomy.endogenous_reproduction` | Gate E capstone composition of P1-P8; not a redefinition. |
| 1597 | `MultiSectorReproductiveEconomy` | DUPLICATE-bridge | MultiSectorProductionNetwork: `MultiSectorProductionNetwork.gross_exists_unique` | Bridge: multi-sector gross output already unique/exists. |
| 1598 | `HeterogeneousOwnershipAgents` | EXTENDS | HeterogeneousHouseholdWelfare / HeterogeneousCRRA: `HeterogeneousHouseholdWelfare.pareto_trans` | Heterogeneity extends welfare/CRRA layers. |
| 1599 | `HumanCapitalAndDemographicReproduction` | EXTENDS | DemographyAndMigration / EndogenousHumanCapital: `DemographyAndMigration.replacement_threshold` | Demographic reproduction extends replacement threshold. |
| 1600 | `GeneralProductionTechnologyClasses` | DUPLICATE-bridge | GeneralProductionTechnology (formal): `GeneralProductionTechnology.euler_general` | Bridge: general technology/Euler already formalised. |
| 1601 | `StochasticReproductiveViability` | DUPLICATE-bridge | StochasticEndogenousEquilibrium / draft 1500: `StochasticEndogenousEquilibrium.ownership_next_simplex` | Bridge: stochastic viability already in base/drafts. |
| 1602 | `EcologicalAndNaturalCapitalViability` | DUPLICATE-bridge | NaturalCapitalAndClimateTransition (formal): `NaturalCapitalAndClimateTransition.regeneration_and_extraction_balance` | Bridge: natural-capital balance already proved. |
| 1603 | `AutonomousAndAIProductiveCapital` | DUPLICATE-bridge | AutomationOwnership / post-wage drafts 1417-1466: `AutomationOwnership.income_floor` | Bridge: autonomous capital covered by post-wage drafts; join only. |
| 1604 | `PostWageDistributionalReproduction` | DUPLICATE-bridge | post-wage drafts 1417-1466 (HouseholdIncomeWithoutWages): `HouseholdIncomeWithoutWages.income_zero_wage` | Bridge: zero-wage income already drafted; TEER reading only. |
| 1605 | `ComparativeOwnershipAndFinancialRegimes` | EXTENDS | ComparativeFinancialArchitecture / RegimeComparisonFrame: `ComparativeFinancialArchitecture.broad_ownership_comparison` | Regime comparison under matched assumptions. |
| 1606 | `GeneralTEERComparativeTheorem` | EXTENDS | RegimeComparisonFrame / draft 1472: `RegimeComparisonFrame.restriction_recovers_r0` | Boundary map across regimes; PARTIAL. |
| 1607 | `TEERPropositionDependencyMap` | NEW | CanonicalModelArchitecture: `CanonicalModelArchitecture.canonical_no_duplicate` | P1-P8 dependency map is new bookkeeping over architecture audit. |
| 1608 | `ComparativeTheoryAndLiteratureAudit` | NEW | BenchmarkEconomicModels: `BenchmarkEconomicModels` | Literature comparison has no formal counterpart; note, not theorem claim. |
| 1609 | `ReproductiveEconomyCalibration` | EXTENDS | EmpiricalIdentificationAndCalibration: `EmpiricalIdentificationAndCalibration.calibration_bounds` | Calibration bounds extend identification fibres; no data claim. |
| 1610 | `InstitutionalReproductionIdentification` | NEW | ObservableImplicationsOfOwnershipEconomies / IdentificationLimits: `ObservableImplicationsOfOwnershipEconomies.ownership_income_implication` | Observable implications for institutional reproduction are new join. |
| 1611 | `TEERCadCADExperimentalSystem` | EXTENDS | ReproducibleEconomicExperiments: `ReproducibleEconomicExperiments.trace_length` | Simulation spec extends reproducible-experiment traces; not proof. |
| 1612 | `TEERSensitivityAndRobustness` | DUPLICATE-bridge | ParameterRobustness / ComparativeStaticsAndSensitivity: `ParameterRobustness.output_robust` | Bridge: robustness already proved for output. |
| 1613 | `TEERFailureAndBoundaryAtlas` | DUPLICATE-bridge | UnifiedBoundaryAndFailureAtlas / draft 1513: `UnifiedBoundaryAndFailureAtlas.someFail_iff_not_allHold` | Bridge: failure atlas already catalogued. |
| 1614 | `IndependentFormalAndEmpiricalAudit` | EXTENDS | FullFormalVerificationFreeze / ValidationSuite: `FullFormalVerificationFreeze.freeze_ready_iff` | Audit gate extends freeze criteria; independence not claimed. |
| 1615 | `EndogenousEconomicReproductionFlagshipPaper` | NEW | EndogenousReproducingEconomyRelease: `EndogenousReproducingEconomyRelease.release_ready_iff` | Paper is new exposition; theorems cited, none re-proved. |
| 1616 | `GeneralTheoryOfEndogenousEconomicReproductionRelease` | DUPLICATE-bridge | EndogenousReproducingEconomyRelease / GeneralProductiveOwnershipTheoryRelease: `EndogenousReproducingEconomyRelease.release_all_milestones_covered` | Bridge: release gates already formalised; Gate F checklist only. |

Batch A (1517–1541) drafted as scalar PARTIAL layer: each file imports
the named formal module, proves its scalar criterion/NEGATIVE/witness, and
`headline` joins the scalar result with `cited_leg`, where `cited_leg` is
the exact existing theorem above instantiated. Stages 1542–1616 are
audited only in this batch, not drafted.
