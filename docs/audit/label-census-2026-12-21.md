# Label census, 2026-12-21

Docs only. No Lean edits.

## Scope

- Main commit is 3c4c37441c475232ef33cb5d842d4eb7e3523dd1.
- Short form is 3c4c374.
- Manifest module count is 1890.
- Manifest audited declarations are 16336.
- Manifest latest stage is 2040.
- Formal files in scope are 1889.
- Root file GEOverlap.lean is the 1890th module.
- Root file is excluded here. It is not in formal/.

## Method

- Remote tree came from the GitHub API helper.
- Helper path is ~/workspace/lean-owner-tools/gh.py.
- Local git object for main matched the remote tree.
- Blob count matched at 5950. Blob differences were 0.
- Snapshot files came from that local git object.
- Manifest source hashes matched all 1889 formal files.
- Hash mismatches were 0.
- File label uses the first header block only.
- File label pattern is Status, Label, or Result, then a label.
- Labels are PROVED, PARTIAL, OPEN, and NEGATIVE.
- Header title label is the fallback. It filled 1 row.
- No other file label is inferred.
- Compilation alone does not count as PROVED.
- Stage note match uses exact module name suffix.
- Stage note label uses Status, Label, or Result, then a label.
- Stage note title label is the fallback.
- README label is fallback only. Stage note label wins.
- README patterns are narrow and explicit only.
- README pattern one is a stage list, then a label, in brackets.
- README pattern two is a label, then a stage list, in brackets.
- README pattern three is stages named, then are, then a label.
- Manifest has no per-stage label field.
- Manifest label is not stated in every row.
- Manifest fields are stage, source, hashes, declarations, and notes.
- Title and compiled fields exist on some manifest rows.
- Neither field is a label field.
- Headline H1 is a theorem with headline in its docstring.
- Headline H2 is the first theorem ending in _PARTIAL.
- Headline H3 is the first manifest audited declaration.
- H3 is a proxy only. Source does not call it headline.
- MISMATCH means file and note labels differ. Both must be stated.
- Missing labels are flagged separately. They are not mismatches.
- Manifest missing label is not counted as a mismatch.
- README-DIFFERS-FROM-NOTE is a separate flag.
- It does not change the file versus note flag.
- README fallback filled 0 rows.

## Counts

| Item | Count |
| --- | ---: |
| Formal rows | 1889 |
| Stage notes matched by exact module name | 1780 |
| Formal rows with no matched stage note | 109 |
| Matched stage notes with a stated label | 1779 |
| README fallback rows | 0 |
| README explicit stage labels found | 46 stages |
| Formal rows covered by a README label | 46 |
| README internal label conflicts | 0 |
| README label differs from stage note | 9 rows |
| README label differs from file label | 8 rows |
| File label PROVED | 135 |
| File label PARTIAL | 1036 |
| File label OPEN | 1 |
| File label NEGATIVE | 5 |
| File label not stated | 712 |
| Note label PROVED | 660 |
| Note label PARTIAL | 1083 |
| Note label OPEN | 1 |
| Note label NEGATIVE | 35 |
| Note label not stated | 110 |
| Manifest label not stated | 1889 |
| Flag OK | 1074 |
| Flag MISMATCH | 96 |
| Flag FILE-NOT-STATED | 609 |
| Flag NOTE-NOT-STATED | 7 |
| Flag BOTH-NOT-STATED | 103 |
| Headline basis H1 | 704 |
| Headline basis H2 | 3 |
| Headline basis H3 | 1182 |

## Mismatch list

Mismatch count is 96.
Each row below also appears in the census table.

| Stage | File | File label | Note label |
| --- | --- | --- | --- |
| 534 | formal/ForeseenMedian.lean | PROVED | PARTIAL |
| 580 | formal/IssuanceContinuation.lean | PROVED | PARTIAL |
| 595 | formal/CorrelatedFailure.lean | PARTIAL | PROVED |
| 596 | formal/WealthSplit.lean | PARTIAL | PROVED |
| 597 | formal/BeliefComplete.lean | PARTIAL | PROVED |
| 598 | formal/CorrelatedCRRA.lean | PARTIAL | PROVED |
| 599 | formal/CRRASplit.lean | PARTIAL | PROVED |
| 600 | formal/StorageCycle.lean | PARTIAL | PROVED |
| 601 | formal/StorageSetup.lean | PARTIAL | PROVED |
| 602 | formal/HeteroFailurePricing.lean | PARTIAL | PROVED |
| 604 | formal/KnifeLattice.lean | PROVED | PARTIAL |
| 605 | formal/RandomShares.lean | PARTIAL | PROVED |
| 606 | formal/RevealedUtility.lean | PARTIAL | PROVED |
| 610 | formal/IntermittentContrib.lean | PARTIAL | PROVED |
| 611 | formal/ShareForgetting.lean | PARTIAL | PROVED |
| 612 | formal/StationaryShares.lean | PROVED | PARTIAL |
| 613 | formal/StationaryLaw.lean | PARTIAL | PROVED |
| 614 | formal/StationaryUnique.lean | PARTIAL | PROVED |
| 615 | formal/ShareLawConvergence.lean | PARTIAL | PROVED |
| 618 | formal/LetacGeneral.lean | PARTIAL | PROVED |
| 619 | formal/WindowStationary.lean | PARTIAL | PROVED |
| 620 | formal/LetacAe.lean | PARTIAL | PROVED |
| 621 | formal/GapStationary.lean | PARTIAL | PROVED |
| 623 | formal/PathwiseShares.lean | PARTIAL | PROVED |
| 624 | formal/BirkhoffBounded.lean | PARTIAL | PROVED |
| 625 | formal/BirkhoffNonErgodic.lean | PARTIAL | PROVED |
| 626 | formal/IntegrableGap.lean | PARTIAL | PROVED |
| 627 | formal/KnifeRecurrence.lean | PARTIAL | PROVED |
| 628 | formal/KnifeBounded.lean | PARTIAL | PROVED |
| 629 | formal/KnifeGeneral.lean | PARTIAL | PROVED |
| 630 | formal/KnifeDichotomy.lean | PARTIAL | PROVED |
| 631 | formal/KnifeSum.lean | PARTIAL | PROVED |
| 632 | formal/KnifeCount.lean | PARTIAL | PROVED |
| 633 | formal/KnifeChungFuchs.lean | PARTIAL | PROVED |
| 637 | formal/ContinuousRevealed.lean | PARTIAL | PROVED |
| 639 | formal/UnboundedGaps.lean | PARTIAL | PROVED |
| 640 | formal/StationaryDependent.lean | PARTIAL | PROVED |
| 642 | formal/RandomGrowthRate.lean | PARTIAL | PROVED |
| 643 | formal/IncompleteStatePrices.lean | PARTIAL | PROVED |
| 648 | formal/FlatExists.lean | PARTIAL | PROVED |
| 650 | formal/WindDownFull.lean | PARTIAL | PROVED |
| 653 | formal/ForeseenUndefeated.lean | PARTIAL | PROVED |
| 656 | formal/SurplusUnique.lean | PARTIAL | PROVED |
| 658 | formal/UndefeatedUnique.lean | PARTIAL | PROVED |
| 659 | formal/RiskNeutralStep.lean | PARTIAL | PROVED |
| 664 | formal/SavingPositive.lean | PARTIAL | PROVED |
| 665 | formal/StepUnique.lean | PARTIAL | PROVED |
| 666 | formal/PortfolioUnique.lean | PARTIAL | PROVED |
| 667 | formal/TieRule.lean | PARTIAL | PROVED |
| 669 | formal/EISPlan.lean | PARTIAL | PROVED |
| 670 | formal/LogHorizon.lean | PARTIAL | PROVED |
| 671 | formal/LogHorizonHist.lean | PARTIAL | PROVED |
| 678 | formal/InstalledCapital.lean | PARTIAL | PROVED |
| 679 | formal/JointLoop.lean | PARTIAL | PROVED |
| 680 | formal/PooledLoop.lean | PARTIAL | PROVED |
| 682 | formal/EndogenousMenu.lean | PARTIAL | PROVED |
| 689 | formal/Reserves.lean | PARTIAL | PROVED |
| 690 | formal/OperatingCost.lean | PARTIAL | PROVED |
| 692 | formal/EZLimit.lean | PARTIAL | PROVED |
| 693 | formal/EZBest.lean | PARTIAL | PROVED |
| 694 | formal/EZPlan.lean | PARTIAL | PROVED |
| 696 | formal/NonLogLoop.lean | PROVED | PARTIAL |
| 697 | formal/ProfileUnique.lean | PARTIAL | NEGATIVE |
| 699 | formal/LimitedLiability.lean | PARTIAL | PROVED |
| 700 | formal/OutsideClaims.lean | PARTIAL | PROVED |
| 702 | formal/CombinedLoop.lean | PARTIAL | PROVED |
| 707 | formal/SelectProfile.lean | PROVED | PARTIAL |
| 708 | formal/LargeHousehold.lean | PROVED | NEGATIVE |
| 711 | formal/NetMaster.lean | PARTIAL | PROVED |
| 713 | formal/ReserveCover.lean | PROVED | PARTIAL |
| 715 | formal/ImpactBound.lean | PARTIAL | PROVED |
| 716 | formal/Lemons.lean | PARTIAL | NEGATIVE |
| 718 | formal/NegRhoMulti.lean | PARTIAL | NEGATIVE |
| 719 | formal/ValueCoeff.lean | PARTIAL | PROVED |
| 720 | formal/SupplierFee.lean | PARTIAL | PROVED |
| 721 | formal/GreatestProfile.lean | PARTIAL | PROVED |
| 722 | formal/KellyClosed.lean | PARTIAL | PROVED |
| 723 | formal/RetentionIdeal.lean | PARTIAL | PROVED |
| 724 | formal/EqFloors.lean | PARTIAL | PROVED |
| 725 | formal/ValueCoeffDated.lean | PARTIAL | PROVED |
| 726 | formal/FiniteHorizonOpt.lean | PARTIAL | PROVED |
| 728 | formal/IncomeMultiplier.lean | PARTIAL | NEGATIVE |
| 729 | formal/EqContinuity.lean | PARTIAL | PROVED |
| 730 | formal/StochasticOpt.lean | PARTIAL | PROVED |
| 732 | formal/LogMarkov.lean | PARTIAL | PROVED |
| 734 | formal/ResaleBoundary.lean | PARTIAL | PROVED |
| 735 | formal/LogNoTruncation.lean | PARTIAL | PROVED |
| 736 | formal/InfiniteHorizon.lean | PARTIAL | PROVED |
| 742 | formal/NegishiPrice.lean | PROVED | PARTIAL |
| 747 | formal/NegishiFace.lean | PROVED | PARTIAL |
| 750 | formal/EffortLinear.lean | PROVED | NEGATIVE |
| 760 | formal/LemonsLoop.lean | PROVED | PARTIAL |
| 762 | formal/ShockRange.lean | PROVED | PARTIAL |
| 1024 | formal/ProductiveOwnershipEconomy.lean | PROVED | PARTIAL |
| 1039 | formal/BoundaryAtlas.lean | PROVED | PARTIAL |
| 754b | formal/ReserveNetMaster.lean | PROVED | PARTIAL |

## Census

Rows sort by manifest stage, then file.
Non-numeric stages sort after numeric stages.

| Stage | File | Headline | Basis | File label | Manifest label | README/stage note label | Note source | Flag |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 183 | formal/BridgeControls.lean | BridgeControls.box_convex | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 183 | formal/HeterogeneousOverlapBridge.lean | OwnershipBridge.exists_continuous_optimal_demand | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 184 | formal/CRRAOwnershipObjective.lean | OwnershipCRRA.curvature_pos | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 184 | formal/CRRAScalar.lean | OwnershipCRRA.utility_hasDerivAt | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 184 | formal/ObjectiveControls.lean | ObjectiveControls.risky_CRRA_two_household_equilibrium | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 184 | formal/SlackBoundTransfer.lean | OwnershipBounds.short_segment_in_box | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 185 | formal/CRRAOverlapMarginalBounds.lean | OwnershipMarginal.income_le_consumption | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 185 | formal/CRRAUnflooredDomain.lean | OwnershipUnfloored.box_subset_economicDomain | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 185 | formal/DomainBoundsControls.lean | DomainBoundsControls.below_floor_is_economic_not_box | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 186 | formal/CRRAFeasibleTrades.lean | OwnershipTrade.ray_zero | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 186 | formal/CRRAFloorExclusion.lean | OwnershipFloor.scale_negative_power | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 186 | formal/FeasibleRayCalculus.lean | OwnershipTrade.right_derivative_nonpos | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 187 | formal/AutomaticFloorChoice.lean | OwnershipFloorChoice.finite_positive_minorant | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 187 | formal/CRRAPositiveOwnershipExistence.lean | OwnershipPositive.refloor_economicValue | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 188 | formal/CRRAUniformEquilibriumBounds.lean | OwnershipUniform.budget_exhausted | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 189 | formal/CRRAOwnershipLimit.lean | OwnershipLimit.within_iff_interval | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 189 | formal/OwnershipLimitTools.lean | OwnershipLimit.epsilon_pos | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 191 | formal/OverlapMultipleEquilibria.lean | OwnershipMultiplicity.payoff_injective | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 191 | formal/OwnershipKKTSufficiency.lean | OwnershipSufficiency.utility_tangent_le | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 192 | formal/OwnershipStrictSupport.lean | OwnershipStrictSupport.utility_tangent_lt | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 192 | formal/SupportedOwnershipUniqueness.lean | OwnershipSupported.reference_equilibrium | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 193 | formal/OverlapEulerDerivative.lean | OverlapLocal.budget_reference | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 193 | formal/OverlapLocalWeightFamily.lean | OverlapLocal.affineResidual_zero | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 193 | formal/OverlapReferenceLinearization.lean | OverlapLocal.pair_add_right | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 194 | formal/OverlapAllocationStability.lean | OverlapStability.economic_midpoint | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 194 | formal/OverlapGlobalWeightUniqueness.lean | OverlapStability.all_equilibrium_allocation_box | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 195 | formal/OverlapJointWeightFamily.lean | OverlapJoint.jointResidual_zero | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 195 | formal/OverlapJointWeightGlobal.lean | OverlapJoint.joint_value_tendsto | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 196 | formal/OverlapResourceFamily.lean | OverlapResource.resourceResidual_zero | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 196 | formal/OverlapResourceGlobal.lean | OverlapResource.resource_budget_identity | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 197 | formal/OverlapPayoffDomain.lean | OverlapPayoff.linearIndependent_columns_iff | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 197 | formal/OverlapPayoffFamily.lean | OverlapPayoff.payoffResidual_zero | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 197 | formal/OverlapPayoffGlobal.lean | OverlapPayoff.endowment_tendsto | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 198 | formal/JointPrimitiveEconomy.lean | OverlapPrimitive.inventory_consistency | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 198 | formal/NormalizedCRRAPreferences.lean | OwnershipNormalized.exp_dslope_continuous | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 199 | formal/OverlapBoundaryExistence.lean | OverlapBoundary.supply_positive_near_zero | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 199 | formal/OverlapBoundaryStability.lean | OverlapBoundary.positive_reference_owner | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 199 | formal/OverlapBoundaryTangent.lean | OverlapBoundaryTangent.corner_difference_nonpositive | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 200 | formal/TangentMarketExistence.lean | TangentMarketExistence.unit_aggregate | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 200 | formal/TangentProjection.lean | TangentProjection.pair_add_left | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 201 | formal/NonlinearPhysicalBoundary.lean | NonlinearComplementarityBridge.actual_equilibrium_response | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 201 | formal/TangentSolverStability.lean | TangentSolverStability.force_norm_bound | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 203 | formal/OwnershipCertificates.lean | OwnershipCertificates.decode_encode | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 204 | formal/FundedProtection.lean | FundedProtection.total_nonneg | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 205 | formal/EnergyComputeOwnership.lean | EnergyComputeOwnership.output_nonnegative | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 207 | formal/FormationLedgerBridge.lean | FormationLedgerBridge.compute_plan_dated_safe | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 207 | formal/FormationLedgerCore.lean | FormationLedgerCore.buffer_nonnegative | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 209 | formal/EscrowFundingBridge.lean | PrimaryEscrow.step_preserves_valid | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 209 | formal/PrimaryEscrow.lean | PrimaryEscrow.settle_total | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 211 | formal/FormationEscrowConnection.lean | FormationEscrowConnection.physical_normalization | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 211 | formal/PrimaryLogDemand.lean | PrimaryLogDemand.alpha_pos | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 211 | formal/VoluntaryPrimaryMarket.lean | VoluntaryPrimaryMarket.supply_pos | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 212 | formal/ManyBuyerEscrow.lean | ManyBuyerEscrow.receiptId_injective | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 212 | formal/OptimalLotsExecution.lean | OptimalLotsExecution.initial_cash_nonnegative | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 213 | formal/PrimaryCRRADemand.lean | PrimaryCRRA.rootCash_positive | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 213 | formal/PrimaryCRRAFormation.lean | PrimaryCRRAFormation.common_asset_future | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 213 | formal/PrimaryCRRAObjective.lean | PrimaryCRRA.future_pos | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 214 | formal/CRRALotsExecution.lean | CRRALotsExecution.initial_cash_nonnegative | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 215 | formal/IntegerEscrowCore.lean | IntegerEscrow.amount_nonnegative | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 215 | formal/IntegerEscrowRefinement.lean | IntegerEscrow.amount_eq_iff | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 216 | formal/EscrowDispatcher.lean | EscrowDispatcher.guarded_step | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 217 | formal/EscrowSnapshot.lean | EscrowSnapshot.values_ofFn | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 218 | formal/AtomicEscrow.lean | AtomicEscrow.gateCode_eq | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 219 | formal/PersistentWire.lean | PersistentWire.readGate_code | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 220 | formal/ConnectedEnterpriseDemo.lean | ConnectedEnterpriseDemo.fixture_risky | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 222 | formal/FinanceabilityFrontier.lean | FinanceabilityFrontier.transfer | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 224 | formal/StrictPrimaryParticipation.lean | StrictPrimaryParticipation.issuer_strict_iff_cost | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 226 | formal/ConnectedPayoutPrice.lean | StrictExecutedFormation.actual_strict_formation | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 226 | formal/PriceCornerCertificates.lean | PrimaryPriceCorners.lower_certificate | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 228 | formal/EndogenousProfitEquilibrium.lean | EndogenousProfit.exists_profit_max | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 229 | formal/SimultaneousFormation.lean | SimultaneousFormation.simultaneous_formation_exists | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 230 | formal/ProductionProfitEquilibrium.lean | ProductionProfit.production_equilibrium_with_profit | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 231 | formal/InteractingFormation.lean | InteractingFormation.interacting_funded_formation | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 232 | formal/NewFrontier.lean | NewFrontier.dr_profit_max | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 233 | formal/SMDRealization.lean | SMDRealization.realizes_excess | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 234 | formal/MultiHouseholdEquilibrium.lean | MultiHousehold.utility_demand | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 235 | formal/FrontierResults.lean | Welfare.first_welfare_theorem | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 237 | formal/SecondWelfare.lean | SecondWelfare.supporting_prices_of_separation | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 239 | formal/BudgetLHCGeneral.lean | ProfitCapstone.budget_lhc_general | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 240 | formal/AggregateSets.lean | AggregateSets.convex_finsetSum | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 241 | formal/WalrasLNS.lean | WalrasLNS.budget_binds_of_lns | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 242 | formal/SetValuedGND.lean | SetValuedGND.setValued_gnd | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 243 | formal/BergeArgmax.lean | BergeArgmax.berge_argmax | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 244 | formal/PriceSeparation.lean | PriceSeparation.exists_price_repr | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 245 | formal/ProductionEconomy.lean | ProductionEconomy.equilibrium_exists | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 246 | formal/SecondWelfareWrapper.lean | SecondWelfareWrapper.second_welfare_from_preferences | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 247 | formal/NashBargaining.lean | NashBargaining.nash_bargaining_solution | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 248 | formal/FirmSupply.lean | FirmSupply.firm_supply_continuous | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 249 | formal/ExpenditureMin.lean | ExpenditureMin.expenditure_min_exists | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 250 | formal/OwnershipDistribution.lean | OwnershipDistribution.total_wealth | H3 | not stated | not stated | PARTIAL | docs/stages/250_OwnershipDistribution.md | FILE-NOT-STATED |
| 251 | formal/AutomationOwnership.lean | AutomationOwnership.income_total | H3 | not stated | not stated | PROVED | docs/stages/251_AutomationOwnership.md | FILE-NOT-STATED |
| 252 | formal/CobbDouglasDemand.lean | CobbDouglasDemand.term_le | H3 | not stated | not stated | PROVED | docs/stages/252_CobbDouglasDemand.md | FILE-NOT-STATED |
| 253 | formal/EquilibriumIssuance.lean | EquilibriumIssuance.saver_optimal | H3 | not stated | not stated | PROVED | docs/stages/253_EquilibriumIssuance.md | FILE-NOT-STATED |
| 254 | formal/ConvexValuedProduction.lean | SetValuedGND.setValued_gnd | H3 | not stated | not stated | PARTIAL | docs/stages/254_ConvexValuedProduction.md | FILE-NOT-STATED |
| 255 | formal/TatonnementStability.lean | TatonnementStability.warp_value_pos | H3 | OPEN | not stated | OPEN | docs/stages/255_TatonnementStability.md | OK |
| 256 | formal/DebreuDecomposition.lean | DebreuDecomposition.nsq_pos | H3 | not stated | not stated | PARTIAL | docs/stages/256_DebreuDecomposition.md | FILE-NOT-STATED |
| 257 | formal/MaximumTheorem.lean | MaximumTheorem.argmax_closedGraph | H3 | not stated | not stated | PROVED | docs/stages/257_MaximumTheorem.md | FILE-NOT-STATED |
| 258 | formal/BellmanContraction.lean | BellmanContraction.blackwell | H3 | not stated | not stated | PARTIAL | docs/stages/258_BellmanContraction.md | FILE-NOT-STATED |
| 259 | formal/AsymptoticStability.lean | TatonnementStability.tatonnement_distance_antitone | H3 | PARTIAL | not stated | PARTIAL | docs/stages/259_AsymptoticStability.md | OK |
| 260 | formal/ArrowDebreuCapstone.lean | ArrowDebreu.retr_continuous | H3 | not stated | not stated | PARTIAL | docs/stages/260_ArrowDebreuCapstone.md | FILE-NOT-STATED |
| 261 | formal/ArrowDebreuGeneral.lean | ArrowDebreu.semistrict_of_concave | H3 | not stated | not stated | PROVED | docs/stages/261_ArrowDebreuGeneral.md | FILE-NOT-STATED |
| 262 | formal/MantelRationalizable.lean | Mantel.rp_level | H3 | not stated | not stated | NEGATIVE | docs/stages/262_MantelRationalizable.md | FILE-NOT-STATED |
| 263 | formal/InfiniteHorizonIssuance.lean | InfiniteHorizonIssuance.clearing_cap | H3 | not stated | not stated | PARTIAL | docs/stages/263_InfiniteHorizonIssuance.md | FILE-NOT-STATED |
| 264 | formal/SaverOptimality.lean | SaverOptimality.truncated_le | H3 | not stated | not stated | PARTIAL | docs/stages/264_SaverOptimality.md | FILE-NOT-STATED |
| 265 | formal/EquilibriumCore.lean | EquilibriumCore.cost_strict | H3 | not stated | not stated | PROVED | docs/stages/265_EquilibriumCore.md | FILE-NOT-STATED |
| 266 | formal/EquityImplementsAD.lean | EquityImplementsAD.equity_budget | H3 | not stated | not stated | PROVED | docs/stages/266_EquityImplementsAD.md | FILE-NOT-STATED |
| 267 | formal/FixedClaimCost.lean | FixedClaimCost.equity_strictly_optimal | H3 | not stated | not stated | PROVED | docs/stages/267_FixedClaimCost.md | FILE-NOT-STATED |
| 268 | formal/HomotheticOwnership.lean | HomotheticOwnership.share_optimal | H3 | not stated | not stated | PROVED | docs/stages/268_HomotheticOwnership.md | FILE-NOT-STATED |
| 269 | formal/OwnershipEfficiency.lean | OwnershipEfficiency.share_gap | H3 | not stated | not stated | PROVED | docs/stages/269_OwnershipEfficiency.md | FILE-NOT-STATED |
| 270 | formal/HomotheticFixedClaim.lean | HomotheticFixedClaim.share_strictly_optimal | H3 | not stated | not stated | PROVED | docs/stages/270_HomotheticFixedClaim.md | FILE-NOT-STATED |
| 271 | formal/EquityPremium.lean | EquityPremium.inv_tangent | H3 | not stated | not stated | PROVED | docs/stages/271_EquityPremium.md | FILE-NOT-STATED |
| 272 | formal/SolvencyByConstruction.lean | SolvencyByConstruction.share_solvent | H3 | not stated | not stated | PROVED | docs/stages/272_SolvencyByConstruction.md | FILE-NOT-STATED |
| 273 | formal/OwnershipUnique.lean | OwnershipUnique.optimal_is_share | H3 | not stated | not stated | PROVED | docs/stages/273_OwnershipUnique.md | FILE-NOT-STATED |
| 274 | formal/PowerUtility.lean | PowerUtility.inv_supergradient | H3 | not stated | not stated | PROVED | docs/stages/274_PowerUtility.md | FILE-NOT-STATED |
| 275 | formal/EfficientIsOwnership.lean | EfficientIsOwnership.efficient_is_ownership | H3 | not stated | not stated | PROVED | docs/stages/275_EfficientIsOwnership.md | FILE-NOT-STATED |
| 276 | formal/PriceUniqueness.lean | PriceUniqueness.foc | H3 | not stated | not stated | PROVED | docs/stages/276_PriceUniqueness.md | FILE-NOT-STATED |
| 277 | formal/SaverOptimalityAll.lean | SaverOptimalityAll.step_bound | H3 | not stated | not stated | PROVED | docs/stages/277_SaverOptimalityAll.md | FILE-NOT-STATED |
| 278 | formal/ExactClearing.lean | ArrowDebreu.Economy.exact_equilibrium | H3 | not stated | not stated | PROVED | docs/stages/278_ExactClearing.md | FILE-NOT-STATED |
| 279 | formal/GeneralCRRA.lean | GeneralCRRA.bernoulli_neg | H3 | not stated | not stated | PROVED | docs/stages/279_GeneralCRRA.md | FILE-NOT-STATED |
| 280 | formal/EquilibriumIsOwnership.lean | EquilibriumIsOwnership.equilibrium_is_ownership | H3 | not stated | not stated | PROVED | docs/stages/280_EquilibriumIsOwnership.md | FILE-NOT-STATED |
| 281 | formal/CRRAUnique.lean | CRRAUnique.bernoulli_pos_strict | H3 | not stated | not stated | PROVED | docs/stages/281_CRRAUnique.md | FILE-NOT-STATED |
| 282 | formal/HeterogeneousSharing.lean | HeterogeneousSharing.hara_optimal | H3 | not stated | not stated | PARTIAL | docs/stages/282_HeterogeneousSharing.md | FILE-NOT-STATED |
| 283 | formal/CARASharing.lean | CARASharing.cara_supergradient | H3 | not stated | not stated | PARTIAL | docs/stages/283_CARASharing.md | FILE-NOT-STATED |
| 284 | formal/BeliefSharing.lean | BeliefSharing.belief_optimal | H3 | not stated | not stated | PROVED | docs/stages/284_BeliefSharing.md | FILE-NOT-STATED |
| 285 | formal/EquityDebt.lean | EquityDebt.equity_debt_optimal | H3 | not stated | not stated | PARTIAL | docs/stages/285_EquityDebt.md | FILE-NOT-STATED |
| 286 | formal/LucasTree.lean | LucasTree.tree_price_euler | H3 | not stated | not stated | PARTIAL | docs/stages/286_LucasTree.md | FILE-NOT-STATED |
| 287 | formal/MantelClassical.lean | Mantel.level_nonneg | H3 | not stated | not stated | PARTIAL | docs/stages/287_MantelClassical.md | FILE-NOT-STATED |
| 288 | formal/BoundaryInterior.lean | BoundaryInterior.boundary_improvable | H3 | not stated | not stated | PROVED | docs/stages/288_BoundaryInterior.md | FILE-NOT-STATED |
| 289 | formal/LucasCRRA.lean | LucasCRRA.lin_fixed | H3 | not stated | not stated | PARTIAL | docs/stages/289_LucasCRRA.md | FILE-NOT-STATED |
| 290 | formal/WilsonConverse.lean | WilsonConverse.foc_deriv | H3 | not stated | not stated | PROVED | docs/stages/290_WilsonConverse.md | FILE-NOT-STATED |
| 291 | formal/BoundaryPower.lean | BoundaryPower.power_inada | H3 | not stated | not stated | PROVED | docs/stages/291_BoundaryPower.md | FILE-NOT-STATED |
| 292 | formal/MantelDiscontinuous.lean | Mantel.util_unaffordable | H3 | not stated | not stated | NEGATIVE | docs/stages/292_MantelDiscontinuous.md | FILE-NOT-STATED |
| 293 | formal/LucasAssets.lean | LucasAssets.power_sg_nonneg | H3 | not stated | not stated | PARTIAL | docs/stages/293_LucasAssets.md | FILE-NOT-STATED |
| 294 | formal/WilsonMany.lean | WilsonMany.wilson_converse_all | H3 | not stated | not stated | PROVED | docs/stages/294_WilsonMany.md | FILE-NOT-STATED |
| 295 | formal/BoundaryExtended.lean | BoundaryExtended.log_blowup | H3 | not stated | not stated | PARTIAL | docs/stages/295_BoundaryExtended.md | FILE-NOT-STATED |
| 296 | formal/MantelFinite.lean | MantelFinite.dot_affine | H3 | not stated | not stated | PROVED | docs/stages/296_MantelFinite.md | FILE-NOT-STATED |
| 297 | formal/LucasTransversality.lean | LucasTransversality.Fv_bound | H3 | not stated | not stated | PROVED | docs/stages/297_LucasTransversality.md | FILE-NOT-STATED |
| 298 | formal/CRRAOptimum.lean | CRRAOptimum.crra_supergradient | H3 | not stated | not stated | PROVED | docs/stages/298_CRRAOptimum.md | FILE-NOT-STATED |
| 299 | formal/HeteroLucas.lean | HeteroLucas.Fv_bound | H3 | not stated | not stated | PARTIAL | docs/stages/299_HeteroLucas.md | FILE-NOT-STATED |
| 300 | formal/MantelStrict.lean | MantelStrict.psi_strict | H3 | not stated | not stated | PROVED | docs/stages/300_MantelStrict.md | FILE-NOT-STATED |
| 301 | formal/CostlyVerification.lean | CostlyVerification.ic_debt_form | H3 | not stated | not stated | PROVED | docs/stages/301_CostlyVerification.md | FILE-NOT-STATED |
| 302 | formal/MantelFull.lean | MantelFull.dot_dir | H3 | not stated | not stated | PARTIAL | docs/stages/302_MantelFull.md | FILE-NOT-STATED |
| 303 | formal/ProfitSharingCost.lean | ProfitSharingCost.ic_debt_form | H3 | not stated | not stated | PROVED | docs/stages/303_ProfitSharingCost.md | FILE-NOT-STATED |
| 304 | formal/Pooling.lean | Pooling.E_avg | H3 | not stated | not stated | PROVED | docs/stages/304_Pooling.md | FILE-NOT-STATED |
| 305 | formal/LolrHaircut.lean | LolrHaircut.safe_zero_loss | H3 | not stated | not stated | PROVED | docs/stages/305_LolrHaircut.md | FILE-NOT-STATED |
| 306 | formal/MantelUnique.lean | MantelUnique.decomposition | H3 | not stated | not stated | PARTIAL | docs/stages/306_MantelUnique.md | FILE-NOT-STATED |
| 307 | formal/MantelTidy.lean | MantelTidy.decomposition | H3 | not stated | not stated | PARTIAL | docs/stages/307_MantelTidy.md | FILE-NOT-STATED |
| 308 | formal/RandomAudit.lean | RandomAudit.ic_pair_iff | H3 | not stated | not stated | PARTIAL | docs/stages/308_RandomAudit.md | FILE-NOT-STATED |
| 309 | formal/MoralHazard.lean | MoralHazard.gain_eq | H3 | not stated | not stated | PARTIAL | docs/stages/309_MoralHazard.md | FILE-NOT-STATED |
| 310 | formal/PoolingLimit.lean | PoolingLimit.pv_tendsto | H3 | not stated | not stated | PROVED | docs/stages/310_PoolingLimit.md | FILE-NOT-STATED |
| 311 | formal/IntermediationStack.lean | IntermediationStack.receipts_le | H3 | not stated | not stated | PARTIAL | docs/stages/311_IntermediationStack.md | FILE-NOT-STATED |
| 312 | formal/MantelEndow.lean | MantelEndow.decomposition | H3 | not stated | not stated | PROVED | docs/stages/312_MantelEndow.md | FILE-NOT-STATED |
| 313 | formal/BoundedPenalty.lean | BoundedPenalty.ic_iff | H3 | not stated | not stated | PROVED | docs/stages/313_BoundedPenalty.md | FILE-NOT-STATED |
| 314 | formal/Screening.lean | Screening.debt_borrower_ge | H3 | not stated | not stated | PROVED | docs/stages/314_Screening.md | FILE-NOT-STATED |
| 315 | formal/BorderSobel.lean | BorderSobel.g_nonneg | H3 | not stated | not stated | PROVED | docs/stages/315_BorderSobel.md | FILE-NOT-STATED |
| 316 | formal/MantelUSC.lean | MantelUSC.decomposition | H3 | not stated | not stated | PROVED | docs/stages/316_MantelUSC.md | FILE-NOT-STATED |
| 317 | formal/TailBound.lean | TailBound.chernoff | H3 | not stated | not stated | PROVED | docs/stages/317_TailBound.md | FILE-NOT-STATED |
| 318 | formal/MeanSelection.lean | MeanSelection.subsidy_eq | H3 | not stated | not stated | PROVED | docs/stages/318_MeanSelection.md | FILE-NOT-STATED |
| 319 | formal/BorderSobelJoint.lean | BorderSobelJoint.g_nonneg | H3 | not stated | not stated | PARTIAL | docs/stages/319_BorderSobelJoint.md | FILE-NOT-STATED |
| 320 | formal/InterestFreeImplementation.lean | InterestFreeImpl.cost_eq | H3 | not stated | not stated | PARTIAL | docs/stages/320_InterestFreeImplementation.md | FILE-NOT-STATED |
| 321 | formal/MoralHazardLL.lean | MoralHazardLL.ic_iff | H3 | not stated | not stated | PARTIAL | docs/stages/321_MoralHazardLL.md | FILE-NOT-STATED |
| 322 | formal/CorrelatedPooling.lean | CorrelatedPooling.ex_tot | H3 | not stated | not stated | PROVED | docs/stages/322_CorrelatedPooling.md | FILE-NOT-STATED |
| 323 | formal/MantelAnyEndow.lean | MantelEndow.decomposition | H3 | not stated | not stated | PARTIAL | docs/stages/323_MantelAnyEndow.md | FILE-NOT-STATED |
| 324 | formal/MantelNotLSC.lean | MantelUSC.decomposition | H3 | not stated | not stated | NEGATIVE | docs/stages/324_MantelNotLSC.md | FILE-NOT-STATED |
| 325 | formal/RescaleNecessary.lean | RescaleNecessary.excess_lower | H3 | not stated | not stated | NEGATIVE | docs/stages/325_RescaleNecessary.md | FILE-NOT-STATED |
| 326 | formal/MantelFiniteUnique.lean | MantelFiniteUnique.dot_affine | H3 | not stated | not stated | PROVED | docs/stages/326_MantelFiniteUnique.md | FILE-NOT-STATED |
| 327 | formal/InnesDebt.lean | InnesDebt.single_crossing | H3 | not stated | not stated | PROVED | docs/stages/327_InnesDebt.md | FILE-NOT-STATED |
| 328 | formal/MantelNotLSCAll.lean | MantelNotLSCAll.decomposition | H3 | not stated | not stated | NEGATIVE | docs/stages/328_MantelNotLSCAll.md | FILE-NOT-STATED |
| 329 | formal/MantelFiniteEndow.lean | MantelFiniteEndow.dot_affine | H3 | not stated | not stated | PARTIAL | docs/stages/329_MantelFiniteEndow.md | FILE-NOT-STATED |
| 330 | formal/ContinuumAfriat.lean | ContinuumAfriat.g_sub | H3 | not stated | not stated | PARTIAL | docs/stages/330_ContinuumAfriat.md | FILE-NOT-STATED |
| 331 | formal/ContinuumUnique.lean | ContinuumUnique.g_sub | H3 | not stated | not stated | PARTIAL | docs/stages/331_ContinuumUnique.md | FILE-NOT-STATED |
| 332 | formal/MantelExplicitBound.lean | MantelExplicitBound.dot_affine | H3 | not stated | not stated | PROVED | docs/stages/332_MantelExplicitBound.md | FILE-NOT-STATED |
| 334 | formal/PiecewiseWeights.lean | PiecewiseWeights.g_sub | H3 | not stated | not stated | PARTIAL | docs/stages/334_PiecewiseWeights.md | FILE-NOT-STATED |
| 335 | formal/VariableWeightUnique.lean | VariableWeightUnique.g_sub | H3 | not stated | not stated | PARTIAL | docs/stages/335_VariableWeightUnique.md | FILE-NOT-STATED |
| 336 | formal/WeightPkReduction.lean | WeightPkReduction.g_sub | H3 | not stated | not stated | PARTIAL | docs/stages/336_WeightPkReduction.md | FILE-NOT-STATED |
| 337 | formal/MantelExactFloor.lean | MantelExactFloor.dot_affine | H3 | not stated | not stated | PROVED | docs/stages/337_MantelExactFloor.md | FILE-NOT-STATED |
| 338 | formal/SinglePriceExact.lean | SinglePriceExact.kink_le | H3 | not stated | not stated | PARTIAL | docs/stages/338_SinglePriceExact.md | FILE-NOT-STATED |
| 339 | formal/WeightPkExplicit.lean | WeightPkExplicit.g_continuous | H3 | not stated | not stated | PROVED | docs/stages/339_WeightPkExplicit.md | FILE-NOT-STATED |
| 340 | formal/DecompositionOvershoot.lean | DecompositionOvershoot.p2_unit | H3 | not stated | not stated | NEGATIVE | docs/stages/340_DecompositionOvershoot.md | FILE-NOT-STATED |
| 341 | formal/BoundaryUnique.lean | BoundaryUnique.g_sub | H3 | not stated | not stated | PARTIAL | docs/stages/341_BoundaryUnique.md | FILE-NOT-STATED |
| 342 | formal/PerturbedWeight.lean | PerturbedWeight.perturb_afriat | H3 | not stated | not stated | PARTIAL | docs/stages/342_PerturbedWeight.md | FILE-NOT-STATED |
| 343 | formal/GridLimit.lean | GridLimit.dot_continuous | H3 | not stated | not stated | PARTIAL | docs/stages/343_GridLimit.md | FILE-NOT-STATED |
| 344 | formal/WeightPkGlued.lean | WeightPkReduction.g_sub | H3 | not stated | not stated | PROVED | docs/stages/344_WeightPkGlued.md | FILE-NOT-STATED |
| 345 | formal/BoundaryResolved.lean | BoundaryResolved.g_sub | H3 | not stated | not stated | PARTIAL | docs/stages/345_BoundaryResolved.md | FILE-NOT-STATED |
| 346 | formal/MarginLemma.lean | MarginLemma.g_continuous | H3 | not stated | not stated | PROVED | docs/stages/346_MarginLemma.md | FILE-NOT-STATED |
| 347 | formal/WeightPkUnique.lean | WeightPkUnique.g_sub | H3 | not stated | not stated | PARTIAL | docs/stages/347_WeightPkUnique.md | FILE-NOT-STATED |
| 348 | formal/WeightPkClosedCap.lean | WeightPkUnique.g_sub | H3 | not stated | not stated | PROVED | docs/stages/348_WeightPkClosedCap.md | FILE-NOT-STATED |
| 349 | formal/GridCompact.lean | GridCompact.lip_small | H3 | not stated | not stated | PARTIAL | docs/stages/349_GridCompact.md | FILE-NOT-STATED |
| 350 | formal/ShapeInterest.lean | ShapeInterest.surplus_split | H3 | not stated | not stated | PARTIAL | docs/stages/350_ShapeInterest.md | FILE-NOT-STATED |
| 351 | formal/OwnershipStability.lean | OwnershipStability.dist2_continuous | H3 | not stated | not stated | PARTIAL | docs/stages/351_OwnershipStability.md | FILE-NOT-STATED |
| 352 | formal/DerivedNeutrality.lean | DerivedNeutrality.total_wealth | H3 | not stated | not stated | PROVED | docs/stages/352_DerivedNeutrality.md | FILE-NOT-STATED |
| 353 | formal/DebreuAssembly.lean | WeightPkReduction.continuum_afriat | H3 | not stated | not stated | PARTIAL | docs/stages/353_DebreuAssembly.md | FILE-NOT-STATED |
| 354 | formal/HeteroCRRADebt.lean | HeteroCRRADebt.euler_necessary | H3 | not stated | not stated | PARTIAL | docs/stages/354_HeteroCRRADebt.md | FILE-NOT-STATED |
| 355 | formal/LipschitzObstruction.lean | LipschitzObstruction.lipschitz_of_tendsto | H3 | not stated | not stated | NEGATIVE | docs/stages/355_LipschitzObstruction.md | FILE-NOT-STATED |
| 356 | formal/HeterogeneousIssuance.lean | HeterogeneousIssuance.aggregate_demand | H3 | not stated | not stated | PROVED | docs/stages/356_HeterogeneousIssuance.md | FILE-NOT-STATED |
| 357 | formal/LongRunOwnership.lean | LongRunOwnership.step_full | H3 | not stated | not stated | PARTIAL | docs/stages/357_LongRunOwnership.md | FILE-NOT-STATED |
| 358 | formal/RamseyOwnership.lean | RamseyOwnership.ramsey_log | H3 | not stated | not stated | PROVED | docs/stages/358_RamseyOwnership.md | FILE-NOT-STATED |
| 359 | formal/ControlInheritance.lean | ControlInheritance.coalition_next | H3 | not stated | not stated | PROVED | docs/stages/359_ControlInheritance.md | FILE-NOT-STATED |
| 360 | formal/CapacityDistribution.lean | CapacityDistribution.capacity_path | H3 | not stated | not stated | PROVED | docs/stages/360_CapacityDistribution.md | FILE-NOT-STATED |
| 361 | formal/ShockSharing.lean | ShockSharing.equity_conserves | H3 | not stated | not stated | PROVED | docs/stages/361_ShockSharing.md | FILE-NOT-STATED |
| 362 | formal/DiminishingWelfare.lean | DiminishingWelfare.pigou_dalton | H3 | not stated | not stated | PROVED | docs/stages/362_DiminishingWelfare.md | FILE-NOT-STATED |
| 363 | formal/OwnershipDynamics.lean | OwnershipDynamics.pair_bound | H3 | not stated | not stated | PARTIAL | docs/stages/363_OwnershipDynamics.md | FILE-NOT-STATED |
| 364 | formal/FiniteHorizonPath.lean | FiniteHorizonPath.euler | H3 | not stated | not stated | PARTIAL | docs/stages/364_FiniteHorizonPath.md | FILE-NOT-STATED |
| 365 | formal/EndogenousRest.lean | EndogenousRest.convex_Simp | H3 | not stated | not stated | PROVED | docs/stages/365_EndogenousRest.md | FILE-NOT-STATED |
| 366 | formal/IncompleteExistence.lean | IncompleteExistence.g_anti | H3 | not stated | not stated | PROVED | docs/stages/366_IncompleteExistence.md | FILE-NOT-STATED |
| 367 | formal/RestConvergence.lean | RestConvergence.iterate_rate | H3 | not stated | not stated | PROVED | docs/stages/367_RestConvergence.md | FILE-NOT-STATED |
| 368 | formal/ThresholdRest.lean | ThresholdRest.fixed_greatest | H3 | not stated | not stated | PARTIAL | docs/stages/368_ThresholdRest.md | FILE-NOT-STATED |
| 369 | formal/OLGMoney.lean | OLGMoney.price_clears | H3 | not stated | not stated | PROVED | docs/stages/369_OLGMoney.md | FILE-NOT-STATED |
| 370 | formal/PathUniqueness.lean | PathUniqueness.qs_eq | H3 | not stated | not stated | PARTIAL | docs/stages/370_PathUniqueness.md | FILE-NOT-STATED |
| 371 | formal/MultiAssetGEI.lean | MultiAssetGEI.concave_lt | H3 | not stated | not stated | PARTIAL | docs/stages/371_MultiAssetGEI.md | FILE-NOT-STATED |
| 372 | formal/ContinuousMantel.lean | uniform_interior_bound_vacuous_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/372_ContinuousMantel.md | OK |
| 373 | formal/PathUniquenessHetero.lean | PathUniquenessHetero.I_lower | H3 | not stated | not stated | PARTIAL | docs/stages/373_PathUniquenessHetero.md | FILE-NOT-STATED |
| 374 | formal/ContinuousRationalisation.lean | ContinuousRationalisation.decomp | H3 | not stated | not stated | PARTIAL | docs/stages/374_ContinuousRationalisation.md | FILE-NOT-STATED |
| 375 | formal/MultiAssetHetero.lean | MultiAssetHetero.F_lt | H3 | not stated | not stated | PROVED | docs/stages/375_MultiAssetHetero.md | FILE-NOT-STATED |
| 376 | formal/WealthSavingContraction.lean | WealthSavingContraction.step_eq | H3 | not stated | not stated | PROVED | docs/stages/376_WealthSavingContraction.md | FILE-NOT-STATED |
| 377 | formal/EndogenousMoney.lean | EndogenousMoney.young_balances | H3 | not stated | not stated | PROVED | docs/stages/377_EndogenousMoney.md | FILE-NOT-STATED |
| 378 | formal/PathUniquenessN.lean | PathUniquenessN.F_ratio | H3 | not stated | not stated | PARTIAL | docs/stages/378_PathUniquenessN.md | FILE-NOT-STATED |
| 379 | formal/ContinuousUtility.lean | ContinuousUtility.decomp | H3 | not stated | not stated | PROVED | docs/stages/379_ContinuousUtility.md | FILE-NOT-STATED |
| 380 | formal/IncompleteMultiAsset.lean | IncompleteMultiAsset.concave_lt | H3 | not stated | not stated | PROVED | docs/stages/380_IncompleteMultiAsset.md | FILE-NOT-STATED |
| 381 | formal/MoneyTransition.lean | MoneyTransition.Bv_strictMono | H3 | not stated | not stated | PARTIAL | docs/stages/381_MoneyTransition.md | FILE-NOT-STATED |
| 382 | formal/IncompleteMarketsExistence.lean | IncompleteMarketsExistence.exists_optimum | H3 | not stated | not stated | PARTIAL | docs/stages/382_IncompleteMarketsExistence.md | FILE-NOT-STATED |
| 383 | formal/PathUniquenessGS.lean | PathUniquenessGS.ex_nonneg | H3 | not stated | not stated | PARTIAL | docs/stages/383_PathUniquenessGS.md | FILE-NOT-STATED |
| 384 | formal/MoneyDynamics.lean | MoneyDynamics.Bv_unbounded | H3 | not stated | not stated | PARTIAL | docs/stages/384_MoneyDynamics.md | FILE-NOT-STATED |
| 385 | formal/MoneyCycles.lean | MoneyCycles.stat_unique | H3 | not stated | not stated | PROVED | docs/stages/385_MoneyCycles.md | FILE-NOT-STATED |
| 386 | formal/IncompleteNegishi.lean | IncompleteNegishi.planner_foc | H3 | not stated | not stated | PROVED | docs/stages/386_IncompleteNegishi.md | FILE-NOT-STATED |
| 387 | formal/PathUniquenessH2.lean | PathUniquenessH2.slope_pos | H3 | not stated | not stated | PROVED | docs/stages/387_PathUniquenessH2.md | FILE-NOT-STATED |
| 388 | formal/TwoDateIncomplete.lean | TwoDateIncomplete.planner_foc | H3 | not stated | not stated | PROVED | docs/stages/388_TwoDateIncomplete.md | FILE-NOT-STATED |
| 389 | formal/PathUniquenessNoIssuance.lean | PathUniquenessNoIssuance.unique_fix | H3 | not stated | not stated | PARTIAL | docs/stages/389_PathUniquenessNoIssuance.md | FILE-NOT-STATED |
| 390 | formal/ConsumptionFloor.lean | ConsumptionFloor.floor | H3 | not stated | not stated | PARTIAL | docs/stages/390_ConsumptionFloor.md | FILE-NOT-STATED |
| 391 | formal/StrictRationalisation.lean | StrictRationalisation.attain | H3 | not stated | not stated | PARTIAL | docs/stages/391_StrictRationalisation.md | FILE-NOT-STATED |
| 392 | formal/PathUniquenessIssuanceCommon.lean | PathUniquenessIssuanceCommon.unique_fixC | H3 | not stated | not stated | PARTIAL | docs/stages/392_PathUniquenessIssuanceCommon.md | FILE-NOT-STATED |
| 393 | formal/PathUniquenessSpread.lean | PathUniquenessSpread.two_weight | H3 | not stated | not stated | PARTIAL | docs/stages/393_PathUniquenessSpread.md | FILE-NOT-STATED |
| 394 | formal/PathUniquenessSharp.lean | PathUniquenessSharp.one_d | H3 | not stated | not stated | PARTIAL | docs/stages/394_PathUniquenessSharp.md | FILE-NOT-STATED |
| 395 | formal/StrictPotentials.lean | StrictPotentials.F_strictAnti | H3 | not stated | not stated | PARTIAL | docs/stages/395_StrictPotentials.md | FILE-NOT-STATED |
| 396 | formal/PathUniquenessTwoClass.lean | PathUniquenessTwoClass.back_nonneg | H3 | not stated | not stated | PROVED | docs/stages/396_PathUniquenessTwoClass.md | FILE-NOT-STATED |
| 397 | formal/PathUniquenessGeneral.lean | PathUniquenessGeneral.end_adjust | H3 | not stated | not stated | PROVED | docs/stages/397_PathUniquenessGeneral.md | FILE-NOT-STATED |
| 398 | formal/LinearNondegenerate.lean | LinearNondegenerate.lin_kernel_zero | H3 | not stated | not stated | PARTIAL | docs/stages/398_LinearNondegenerate.md | FILE-NOT-STATED |
| 399 | formal/CycleHandoff.lean | CycleHandoff.resources_pos | H3 | not stated | not stated | PROVED | docs/stages/399_CycleHandoff.md | FILE-NOT-STATED |
| 400 | formal/CycleIterate.lean | CycleIterate.next_admissible | H3 | not stated | not stated | PROVED | docs/stages/400_CycleIterate.md | FILE-NOT-STATED |
| 401 | formal/CycleWaterfall.lean | CycleWaterfall.loss_accounting | H3 | not stated | not stated | PROVED | docs/stages/401_CycleWaterfall.md | FILE-NOT-STATED |
| 402 | formal/CycleResolution.lean | CycleResolution.limited_split | H3 | not stated | not stated | PROVED | docs/stages/402_CycleResolution.md | FILE-NOT-STATED |
| 403 | formal/CycleReinvest.lean | CycleReinvest.demand_mono_cash | H3 | not stated | not stated | PROVED | docs/stages/403_CycleReinvest.md | FILE-NOT-STATED |
| 404 | formal/IntegratedCycle.lean | IntegratedCycle.first_accounting | H3 | PARTIAL | not stated | PARTIAL | docs/stages/404_IntegratedCycle.md | OK |
| 405 | formal/IntegratedExample.lean | IntegratedExample.formation | H3 | not stated | not stated | PROVED | docs/stages/405_IntegratedExample.md | FILE-NOT-STATED |
| 406 | formal/CycleGovernance.lean | CycleGovernance.share_sum | H3 | not stated | not stated | PROVED | docs/stages/406_CycleGovernance.md | FILE-NOT-STATED |
| 407 | formal/CycleProduction.lean | CycleProduction.optimal_exists | H3 | PROVED | not stated | PROVED | docs/stages/407_CycleProduction.md | OK |
| 408 | formal/JointProduction.lean | JointProduction.supply_optimal | H3 | not stated | not stated | PROVED | docs/stages/408_JointProduction.md | FILE-NOT-STATED |
| 409 | formal/CanonicalState.lean | CanonicalState.step_equilibrium | H3 | not stated | not stated | PROVED | docs/stages/409_CanonicalState.md | FILE-NOT-STATED |
| 410 | formal/ControlledProduction.lean | ControlledProduction.chosen_exists | H3 | not stated | not stated | PROVED | docs/stages/410_ControlledProduction.md | FILE-NOT-STATED |
| 411 | formal/ProtectionIncentives.lean | ProtectionIncentives.full_coverage_moral_hazard | H3 | not stated | not stated | PROVED | docs/stages/411_ProtectionIncentives.md | FILE-NOT-STATED |
| 412 | formal/WriteOffIncidence.lean | WriteOffIncidence.price_exists | H3 | not stated | not stated | PROVED | docs/stages/412_WriteOffIncidence.md | FILE-NOT-STATED |
| 413 | formal/DisputeAudit.lean | DisputeAudit.conservation | H3 | not stated | not stated | PROVED | docs/stages/413_DisputeAudit.md | FILE-NOT-STATED |
| 414 | formal/MultiIssueEquilibrium.lean | MultiIssueEquilibrium.zero_exists | H3 | not stated | not stated | PARTIAL | docs/stages/414_MultiIssueEquilibrium.md | FILE-NOT-STATED |
| 415 | formal/SecondaryJoint.lean | SecondaryJoint.general_exists | H3 | not stated | not stated | PARTIAL | docs/stages/415_SecondaryJoint.md | FILE-NOT-STATED |
| 416 | formal/CreditorPriority.lean | CreditorPriority.total_paid | H3 | not stated | not stated | PROVED | docs/stages/416_CreditorPriority.md | FILE-NOT-STATED |
| 417 | formal/RiskAverseProtection.lean | RiskAverseProtection.gap | H3 | not stated | not stated | PROVED | docs/stages/417_RiskAverseProtection.md | FILE-NOT-STATED |
| 418 | formal/ArbiterIncentives.lean | ArbiterIncentives.flat_fee_corruptible | H3 | not stated | not stated | PROVED | docs/stages/418_ArbiterIncentives.md | FILE-NOT-STATED |
| 419 | formal/PriorityWaterfall.lean | PriorityWaterfall.total_priority | H3 | not stated | not stated | PROVED | docs/stages/419_PriorityWaterfall.md | FILE-NOT-STATED |
| 420 | formal/CorrelatedPool.lean | CorrelatedPool.cov_diag | H3 | not stated | not stated | PROVED | docs/stages/420_CorrelatedPool.md | FILE-NOT-STATED |
| 421 | formal/LogUniqueness.lean | LogUniqueness.revenue_strictMono | H3 | not stated | not stated | PROVED | docs/stages/421_LogUniqueness.md | FILE-NOT-STATED |
| 422 | formal/CycleOwnershipDynamics.lean | CycleOwnershipDynamics.proportional_returns_preserve_shares | H3 | not stated | not stated | PROVED | docs/stages/422_CycleOwnershipDynamics.md | FILE-NOT-STATED |
| 423 | formal/MultiPeriodTrace.lean | MultiPeriodTrace.dist_total | H3 | not stated | not stated | PROVED | docs/stages/423_MultiPeriodTrace.md | FILE-NOT-STATED |
| 424 | formal/AssetPriceDemand.lean | AssetPriceDemand.budget_eq | H3 | not stated | not stated | PROVED | docs/stages/424_AssetPriceDemand.md | FILE-NOT-STATED |
| 425 | formal/BeyondLogUniqueness.lean | BeyondLogUniqueness.separable_unique_strict | H3 | not stated | not stated | PROVED | docs/stages/425_BeyondLogUniqueness.md | FILE-NOT-STATED |
| 426 | formal/CRRAMultiIssue.lean | CRRAMultiIssue.crra_optimal | H3 | not stated | not stated | PROVED | docs/stages/426_CRRAMultiIssue.md | FILE-NOT-STATED |
| 427 | formal/UncertainRun.lean | UncertainRun.run_congr | H3 | not stated | not stated | PROVED | docs/stages/427_UncertainRun.md | FILE-NOT-STATED |
| 428 | formal/EvidenceGate.lean | EvidenceGate.gated_executed_certified | H3 | not stated | not stated | PROVED | docs/stages/428_EvidenceGate.md | FILE-NOT-STATED |
| 429 | formal/CrossPriceUniqueness.lean | CrossPriceUniqueness.no_rise | H3 | not stated | not stated | PROVED | docs/stages/429_CrossPriceUniqueness.md | FILE-NOT-STATED |
| 430 | formal/EndToEndRun.lean | EndToEndRun.e2e_eq_gated | H3 | not stated | not stated | PROVED | docs/stages/430_EndToEndRun.md | FILE-NOT-STATED |
| 431 | formal/CESExistence.lean | CESExistence.ces_exists | H3 | not stated | not stated | PROVED | docs/stages/431_CESExistence.md | FILE-NOT-STATED |
| 432 | formal/GovernanceWelfare.lean | GovernanceWelfare.proRata_sum | H3 | not stated | not stated | PROVED | docs/stages/432_GovernanceWelfare.md | FILE-NOT-STATED |
| 433 | formal/IntegratedEconomy.lean | IntegratedEconomy.integrated_economy | H3 | not stated | not stated | PARTIAL | docs/stages/433_IntegratedEconomy.md | FILE-NOT-STATED |
| 434 | formal/UncertainExample.lean | UncertainExample.good_net | H3 | not stated | not stated | PROVED | docs/stages/434_UncertainExample.md | FILE-NOT-STATED |
| 435 | formal/ShareConvergence.lean | ShareConvergence.step_dev | H3 | not stated | not stated | PROVED | docs/stages/435_ShareConvergence.md | FILE-NOT-STATED |
| 436 | formal/StochasticOwnership.lean | StochasticOwnership.equal_rule | H3 | not stated | not stated | PROVED | docs/stages/436_StochasticOwnership.md | FILE-NOT-STATED |
| 437 | formal/OwnershipComposition.lean | OwnershipComposition.vec_sum | H3 | not stated | not stated | PARTIAL | docs/stages/437_OwnershipComposition.md | FILE-NOT-STATED |
| 438 | formal/ConcreteIntegrated.lean | ConcreteIntegrated.concrete_run | H3 | not stated | not stated | PROVED | docs/stages/438_ConcreteIntegrated.md | FILE-NOT-STATED |
| 439 | formal/GrowingState.lean | GrowingState.alloc_sum | H3 | not stated | not stated | PROVED | docs/stages/439_GrowingState.md | FILE-NOT-STATED |
| 440 | formal/FundedIssuance.lean | FundedIssuance.fissue_share | H3 | not stated | not stated | PROVED | docs/stages/440_FundedIssuance.md | FILE-NOT-STATED |
| 441 | formal/TradeConvergence.lean | TradeConvergence.perturbed_bound | H3 | not stated | not stated | PROVED | docs/stages/441_TradeConvergence.md | FILE-NOT-STATED |
| 442 | formal/EndogenousContribution.lean | EndogenousContribution.pay_eq | H3 | not stated | not stated | PROVED | docs/stages/442_EndogenousContribution.md | FILE-NOT-STATED |
| 443 | formal/StochasticGrowth.lean | StochasticGrowth.stoch_equilibrium | H3 | not stated | not stated | PROVED | docs/stages/443_StochasticGrowth.md | FILE-NOT-STATED |
| 444 | formal/GatedGrowth.lean | GatedGrowth.g_provenance | H3 | not stated | not stated | PROVED | docs/stages/444_GatedGrowth.md | FILE-NOT-STATED |
| 445 | formal/ExpectedGrowth.lean | ExpectedGrowth.prob_total | H3 | not stated | not stated | PROVED | docs/stages/445_ExpectedGrowth.md | FILE-NOT-STATED |
| 446 | formal/CESComplements.lean | CESComplements.ces_exists_complements | H3 | not stated | not stated | PROVED | docs/stages/446_CESComplements.md | FILE-NOT-STATED |
| 447 | formal/DisputedGrowth.lean | DisputedGrowth.d_provenance | H3 | not stated | not stated | PARTIAL | docs/stages/447_DisputedGrowth.md | FILE-NOT-STATED |
| 449 | formal/MarkovGrowth.lean | MarkovGrowth.sum_cons | H3 | not stated | not stated | PROVED | docs/stages/449_MarkovGrowth.md | FILE-NOT-STATED |
| 450 | formal/ExpectedWelfare.lean | ExpectedWelfare.expected_rule_bound | H3 | not stated | not stated | PROVED | docs/stages/450_ExpectedWelfare.md | FILE-NOT-STATED |
| 451 | formal/DiscountedWelfare.lean | DiscountedWelfare.discounted_bound | H3 | not stated | not stated | PROVED | docs/stages/451_DiscountedWelfare.md | FILE-NOT-STATED |
| 452 | formal/ConvexContribution.lean | ConvexContribution.best_response | H3 | not stated | not stated | PROVED | docs/stages/452_ConvexContribution.md | FILE-NOT-STATED |
| 453 | formal/StateContingentIssues.lean | StateContingentIssues.contingent_optimal | H3 | not stated | not stated | PROVED | docs/stages/453_StateContingentIssues.md | FILE-NOT-STATED |
| 454 | formal/RiskAverseContribution.lean | RiskAverseContribution.ra_best_response | H3 | not stated | not stated | PROVED | docs/stages/454_RiskAverseContribution.md | FILE-NOT-STATED |
| 455 | formal/DynamicContribution.lean | DynamicContribution.total_eq | H3 | not stated | not stated | PROVED | docs/stages/455_DynamicContribution.md | FILE-NOT-STATED |
| 456 | formal/ReinvestmentRules.lean | ReinvestmentRules.common_neutral | H3 | not stated | not stated | PROVED | docs/stages/456_ReinvestmentRules.md | FILE-NOT-STATED |
| 457 | formal/ValidationSuite.lean | ValidationSuite.validation | H3 | not stated | not stated | PROVED | docs/stages/457_ValidationSuite.md | FILE-NOT-STATED |
| 458 | formal/HoldingsContribution.lean | HoldingsContribution.closed_form | H3 | not stated | not stated | PROVED | docs/stages/458_HoldingsContribution.md | FILE-NOT-STATED |
| 459 | formal/PricedIssuance.lean | PricedIssuance.total_eq | H3 | not stated | not stated | PROVED | docs/stages/459_PricedIssuance.md | FILE-NOT-STATED |
| 460 | formal/RuleProductivity.lean | RuleProductivity.surplus_at_best | H3 | not stated | not stated | PROVED | docs/stages/460_RuleProductivity.md | FILE-NOT-STATED |
| 461 | formal/RiskAdjustedProductivity.lean | RiskAdjustedProductivity.rs_closed | H3 | not stated | not stated | PROVED | docs/stages/461_RiskAdjustedProductivity.md | FILE-NOT-STATED |
| 462 | formal/HoldingsFeedback.lean | HoldingsFeedback.step_eq | H3 | not stated | not stated | PROVED | docs/stages/462_HoldingsFeedback.md | FILE-NOT-STATED |
| 463 | formal/MixedPayoutFeedback.lean | MixedPayoutFeedback.total_step | H3 | not stated | not stated | PROVED | docs/stages/463_MixedPayoutFeedback.md | FILE-NOT-STATED |
| 464 | formal/MixedWelfarePath.lean | MixedWelfarePath.msurplus_formula | H3 | not stated | not stated | PROVED | docs/stages/464_MixedWelfarePath.md | FILE-NOT-STATED |
| 465 | formal/IndividualWelfarePath.lean | IndividualWelfarePath.isurplus_eq | H3 | not stated | not stated | PROVED | docs/stages/465_IndividualWelfarePath.md | FILE-NOT-STATED |
| 466 | formal/PayoutPath.lean | PayoutPath.payout_total | H3 | not stated | not stated | PROVED | docs/stages/466_PayoutPath.md | FILE-NOT-STATED |
| 467 | formal/RiskAverseFeedback.lean | RiskAverseFeedback.rstep_eq | H3 | not stated | not stated | PROVED | docs/stages/467_RiskAverseFeedback.md | FILE-NOT-STATED |
| 468 | formal/PowerCostFeedback.lean | PowerCostFeedback.power_best | H3 | not stated | not stated | PROVED | docs/stages/468_PowerCostFeedback.md | FILE-NOT-STATED |
| 469 | formal/DiscountedMixedWelfare.lean | DiscountedMixedWelfare.AD_facts | H3 | not stated | not stated | PROVED | docs/stages/469_DiscountedMixedWelfare.md | FILE-NOT-STATED |
| 470 | formal/NavPricedIssuance.lean | NavPricedIssuance.N_eq_S | H3 | not stated | not stated | PROVED | docs/stages/470_NavPricedIssuance.md | FILE-NOT-STATED |
| 471 | formal/CESComplementsUnique.lean | CESComplementsUnique.G_strictMono | H3 | not stated | not stated | PROVED | docs/stages/471_CESComplementsUnique.md | FILE-NOT-STATED |
| 472 | formal/TradeLimit.lean | TradeLimit.vanishing_trade | H3 | not stated | not stated | PROVED | docs/stages/472_TradeLimit.md | FILE-NOT-STATED |
| 473 | formal/RiskAverseLimit.lean | RiskAverseLimit.core | H3 | not stated | not stated | PROVED | docs/stages/473_RiskAverseLimit.md | FILE-NOT-STATED |
| 474 | formal/PowerCostLimit.lean | PowerCostLimit.step_contract | H3 | not stated | not stated | PROVED | docs/stages/474_PowerCostLimit.md | FILE-NOT-STATED |
| 475 | formal/MixedRate.lean | MixedRate.fac_lower | H3 | not stated | not stated | PROVED | docs/stages/475_MixedRate.md | FILE-NOT-STATED |
| 476 | formal/MixedGeneralLimit.lean | MixedGeneralLimit.k_ratio | H3 | not stated | not stated | PROVED | docs/stages/476_MixedGeneralLimit.md | FILE-NOT-STATED |
| 477 | formal/StateContingentCRRA.lean | StateContingentCRRA.key_ineq | H3 | not stated | not stated | PROVED | docs/stages/477_StateContingentCRRA.md | FILE-NOT-STATED |
| 478 | formal/HeterogeneousCRRA.lean | HeterogeneousCRRA.grossSubst_sum | H3 | not stated | not stated | PARTIAL | docs/stages/478_HeterogeneousCRRA.md | FILE-NOT-STATED |
| 479 | formal/BoundedMixedLimit.lean | BoundedMixedLimit.max_contract_tendsto | H3 | not stated | not stated | PROVED | docs/stages/479_BoundedMixedLimit.md | FILE-NOT-STATED |
| 480 | formal/OverlappingPayoffs.lean | OverlappingPayoffs.W_sub | H3 | not stated | not stated | PROVED | docs/stages/480_OverlappingPayoffs.md | FILE-NOT-STATED |
| 481 | formal/PowerConcentration.lean | PowerConcentration.ratio_step_eq | H3 | not stated | not stated | PROVED | docs/stages/481_PowerConcentration.md | FILE-NOT-STATED |
| 482 | formal/ComplementUniqueness.lean | ComplementUniqueness.cheb_id | H3 | not stated | not stated | PROVED | docs/stages/482_ComplementUniqueness.md | FILE-NOT-STATED |
| 483 | formal/OverlapUniqueness.lean | OverlapUniqueness.resv_congr | H3 | not stated | not stated | PROVED | docs/stages/483_OverlapUniqueness.md | FILE-NOT-STATED |
| 484 | formal/HighRiskLimit.lean | HighRiskLimit.pair_step | H3 | not stated | not stated | PROVED | docs/stages/484_HighRiskLimit.md | FILE-NOT-STATED |
| 485 | formal/PowerTrap.lean | PowerTrap.ratio_invariant | H3 | not stated | not stated | NEGATIVE | docs/stages/485_PowerTrap.md | FILE-NOT-STATED |
| 486 | formal/TradeFeedback.lean | TradeFeedback.dev_step | H3 | not stated | not stated | PROVED | docs/stages/486_TradeFeedback.md | FILE-NOT-STATED |
| 487 | formal/GammaRate.lean | GammaRate.ratio_tendsto | H3 | not stated | not stated | PROVED | docs/stages/487_GammaRate.md | FILE-NOT-STATED |
| 488 | formal/KellyExistence.lean | KellyExistence.wealth_le | H3 | not stated | not stated | PROVED | docs/stages/488_KellyExistence.md | FILE-NOT-STATED |
| 489 | formal/OverlapExistence.lean | OverlapExistence.overlap_exists | H3 | not stated | not stated | PROVED | docs/stages/489_OverlapExistence.md | FILE-NOT-STATED |
| 490 | formal/OverlapHeteroExistence.lean | OverlapHeteroExistence.wealth_floor | H3 | not stated | not stated | PROVED | docs/stages/490_OverlapHeteroExistence.md | FILE-NOT-STATED |
| 491 | formal/EndogenousCycle.lean | EndogenousCycle.surplus_nonneg | H3 | not stated | not stated | PROVED | docs/stages/491_EndogenousCycle.md | FILE-NOT-STATED |
| 492 | formal/ProtectionFunding.lean | ProtectionFunding.issue_covers_cost | H3 | not stated | not stated | PROVED | docs/stages/492_ProtectionFunding.md | FILE-NOT-STATED |
| 493 | formal/SavingChoice.lean | SavingChoice.joint_optimal | H3 | not stated | not stated | PROVED | docs/stages/493_SavingChoice.md | FILE-NOT-STATED |
| 494 | formal/PoolVote.lean | PoolVote.weighted_median | H3 | not stated | not stated | PROVED | docs/stages/494_PoolVote.md | FILE-NOT-STATED |
| 495 | formal/EffortContract.lean | EffortContract.effort_optimal | H3 | not stated | not stated | PROVED | docs/stages/495_EffortContract.md | FILE-NOT-STATED |
| 496 | formal/OwnerControl.lean | OwnerControl.share_vote | H3 | not stated | not stated | PROVED | docs/stages/496_OwnerControl.md | FILE-NOT-STATED |
| 497 | formal/VotedCycle.lean | VotedCycle.loss_neutral | H3 | not stated | not stated | PROVED | docs/stages/497_VotedCycle.md | FILE-NOT-STATED |
| 498 | formal/InvestmentGrowth.lean | InvestmentGrowth.scale_eqm | H3 | not stated | not stated | PROVED | docs/stages/498_InvestmentGrowth.md | FILE-NOT-STATED |
| 499 | formal/EffortCycle.lean | EffortCycle.output_split | H3 | not stated | not stated | PROVED | docs/stages/499_EffortCycle.md | FILE-NOT-STATED |
| 500 | formal/HonestPool.lean | HonestPool.hide_gain | H3 | not stated | not stated | PROVED | docs/stages/500_HonestPool.md | FILE-NOT-STATED |
| 501 | formal/ControlCycle.lean | ControlCycle.wundef_exists | H3 | not stated | not stated | PROVED | docs/stages/501_ControlCycle.md | FILE-NOT-STATED |
| 502 | formal/ClaimsCycle.lean | ClaimsCycle.net_split | H3 | not stated | not stated | PROVED | docs/stages/502_ClaimsCycle.md | FILE-NOT-STATED |
| 503 | formal/ForeseenPool.lean | ForeseenPool.proportional_eqm | H3 | not stated | not stated | PARTIAL | docs/stages/503_ForeseenPool.md | FILE-NOT-STATED |
| 504 | formal/CrraOverlap.lean | CrraOverlap.pw_rpow | H3 | not stated | not stated | PROVED | docs/stages/504_CrraOverlap.md | FILE-NOT-STATED |
| 505 | formal/MultiGrowth.lean | MultiGrowth.slack | H3 | not stated | not stated | PROVED | docs/stages/505_MultiGrowth.md | FILE-NOT-STATED |
| 507 | formal/FullCycle.lean | FullCycle.setup_exists | H3 | not stated | not stated | PROVED | docs/stages/507_FullCycle.md | FILE-NOT-STATED |
| 508 | formal/CrraCycle.lean | CrraCycle.path_of | H3 | not stated | not stated | PROVED | docs/stages/508_CrraCycle.md | FILE-NOT-STATED |
| 509 | formal/UnequalSaving.lean | UnequalSaving.kkt_iff | H3 | not stated | not stated | PROVED | docs/stages/509_UnequalSaving.md | FILE-NOT-STATED |
| 510 | formal/ForeseenCycle.lean | ForeseenCycle.shares_clear | H3 | not stated | not stated | PROVED | docs/stages/510_ForeseenCycle.md | FILE-NOT-STATED |
| 511 | formal/ExactGrowth.lean | ExactGrowth.unit_exists | H3 | not stated | not stated | PROVED | docs/stages/511_ExactGrowth.md | FILE-NOT-STATED |
| 512 | formal/CrraLow.lean | CrraLow.grad_low | H3 | not stated | not stated | PROVED | docs/stages/512_CrraLow.md | FILE-NOT-STATED |
| 513 | formal/HonestClaims.lean | HonestClaims.frac_anti | H3 | not stated | not stated | PROVED | docs/stages/513_HonestClaims.md | FILE-NOT-STATED |
| 514 | formal/AnticipatedControl.lean | AnticipatedControl.planner | H3 | not stated | not stated | PROVED | docs/stages/514_AnticipatedControl.md | FILE-NOT-STATED |
| 515 | formal/CostlyGrowth.lean | CostlyGrowth.surplus_le | H3 | not stated | not stated | PROVED | docs/stages/515_CostlyGrowth.md | FILE-NOT-STATED |
| 516 | formal/MixedCrra.lean | MixedCrra.grad_any | H3 | not stated | not stated | PROVED | docs/stages/516_MixedCrra.md | FILE-NOT-STATED |
| 517 | formal/MixedCycle.lean | MixedCycle.joint_optimal | H3 | not stated | not stated | PROVED | docs/stages/517_MixedCycle.md | FILE-NOT-STATED |
| 518 | formal/ExactClaims.lean | ExactClaims.profitable | H3 | not stated | not stated | PARTIAL | docs/stages/518_ExactClaims.md | FILE-NOT-STATED |
| 519 | formal/FalseLosses.lean | FalseLosses.underclaim | H3 | not stated | not stated | PROVED | docs/stages/519_FalseLosses.md | FILE-NOT-STATED |
| 520 | formal/ForeseenVote.lean | ForeseenVote.value_order | H3 | not stated | not stated | PROVED | docs/stages/520_ForeseenVote.md | FILE-NOT-STATED |
| 521 | formal/DesignCycle.lean | DesignCycle.two_designs | H3 | not stated | not stated | NEGATIVE | docs/stages/521_DesignCycle.md | FILE-NOT-STATED |
| 522 | formal/UnequalGrowth.lean | UnequalGrowth.step_formula | H3 | not stated | not stated | PARTIAL | docs/stages/522_UnequalGrowth.md | FILE-NOT-STATED |
| 523 | formal/ScaleLaw.lean | ScaleLaw.kpath_exists_unique | H3 | not stated | not stated | PROVED | docs/stages/523_ScaleLaw.md | FILE-NOT-STATED |
| 524 | formal/CombinedCycle.lean | CombinedCycle.ut_concave | H3 | not stated | not stated | PROVED | docs/stages/524_CombinedCycle.md | FILE-NOT-STATED |
| 525 | formal/ForeseenRate.lean | ForeseenRate.fixed_of_continuous | H3 | not stated | not stated | PARTIAL | docs/stages/525_ForeseenRate.md | FILE-NOT-STATED |
| 526 | formal/DesignRule.lean | DesignRule.median_exists | H3 | not stated | not stated | PROVED | docs/stages/526_DesignRule.md | FILE-NOT-STATED |
| 527 | formal/CostlyScale.lean | CostlyScale.uses | H3 | not stated | not stated | PROVED | docs/stages/527_CostlyScale.md | FILE-NOT-STATED |
| 528 | formal/BeliefGrowth.lean | BeliefGrowth.clears | H3 | not stated | not stated | PARTIAL | docs/stages/528_BeliefGrowth.md | FILE-NOT-STATED |
| 529 | formal/Restructuring.lean | Restructuring.paid_sum | H3 | not stated | not stated | PROVED | docs/stages/529_Restructuring.md | FILE-NOT-STATED |
| 530 | formal/Lifecycle.lean | Lifecycle.cycle_total | H3 | not stated | not stated | PROVED | docs/stages/530_Lifecycle.md | FILE-NOT-STATED |
| 531 | formal/ShareDynamics.lean | ShareDynamics.shares_sum | H3 | not stated | not stated | PROVED | docs/stages/531_ShareDynamics.md | FILE-NOT-STATED |
| 532 | formal/EvidenceInterface.lean | EvidenceInterface.reads_only_reports | H3 | not stated | not stated | NEGATIVE | docs/stages/532_EvidenceInterface.md | FILE-NOT-STATED |
| 533 | formal/ConcavePeak.lean | ConcavePeak.singlePeaked_of_concave | H3 | not stated | not stated | PROVED | docs/stages/533_ConcavePeak.md | FILE-NOT-STATED |
| 534 | formal/ForeseenMedian.lean | ForeseenMedian.fav_mono | H3 | PROVED | not stated | PARTIAL | docs/stages/534_ForeseenMedian.md | MISMATCH |
| 535 | formal/MarketSelection.lean | MarketSelection.ratio_step | H3 | not stated | not stated | PROVED | docs/stages/535_MarketSelection.md | FILE-NOT-STATED |
| 536 | formal/LogPortfolio.lean | LogPortfolio.opt_budget | H3 | PROVED | not stated | PROVED | docs/stages/536_LogPortfolio.md | OK |
| 537 | formal/ChosenScale.lean | ChosenScale.balance_max | H3 | PROVED | not stated | PROVED | docs/stages/537_ChosenScale.md | OK |
| 538 | formal/CycleLifecycle.lean | CycleLifecycle.wind_total | H3 | PROVED | not stated | PROVED | docs/stages/538_CycleLifecycle.md | OK |
| 539 | formal/QuorumConsistency.lean | QuorumConsistency.no_contradiction | H3 | PROVED | not stated | PROVED | docs/stages/539_QuorumConsistency.md | OK |
| 540 | formal/ScaleVote.lean | ScaleVote.peak_left | H3 | not stated | not stated | PROVED | docs/stages/540_ScaleVote.md | FILE-NOT-STATED |
| 541 | formal/StakeSlash.lean | StakeSlash.acc_update | H3 | PROVED | not stated | PROVED | docs/stages/541_StakeSlash.md | OK |
| 542 | formal/ForeseenCounter.lean | ForeseenCounter.profile_zero | H3 | PROVED | not stated | PROVED | docs/stages/542_ForeseenCounter.md | OK |
| 543 | formal/CycleEmbed.lean | CycleEmbed.settle_delivers | H3 | PROVED | not stated | PROVED | docs/stages/543_CycleEmbed.md | OK |
| 544 | formal/SpannedPortfolio.lean | SpannedPortfolio.cost_eq | H3 | PROVED | not stated | PROVED | docs/stages/544_SpannedPortfolio.md | OK |
| 545 | formal/SelectionAS.lean | SelectionAS.sum_atTop | H3 | PROVED | not stated | PROVED | docs/stages/545_SelectionAS.md | OK |
| 546 | formal/SelectionDrift.lean | SelectionDrift.ratio_zero_ae | H3 | PROVED | not stated | PROVED | docs/stages/546_SelectionDrift.md | OK |
| 547 | formal/PivotalAttester.lean | PivotalAttester.pivotal_diff | H3 | PROVED | not stated | PROVED | docs/stages/547_PivotalAttester.md | OK |
| 548 | formal/PayoutVote.lean | PayoutVote.payout_vote | H3 | PROVED | not stated | PROVED | docs/stages/548_PayoutVote.md | OK |
| 549 | formal/ChallengeRound.lean | ChallengeRound.final_true | H3 | PROVED | not stated | PROVED | docs/stages/549_ChallengeRound.md | OK |
| 550 | formal/ForeseenFixed.lean | ForeseenFixed.lmed_lower | H3 | PROVED | not stated | PROVED | docs/stages/550_ForeseenFixed.md | OK |
| 551 | formal/StatePrices.lean | StatePrices.arrow_pay | H3 | PROVED | not stated | PROVED | docs/stages/551_StatePrices.md | OK |
| 552 | formal/FailureBranch.lean | FailureBranch.period_total | H3 | PROVED | not stated | PROVED | docs/stages/552_FailureBranch.md | OK |
| 553 | formal/CoalitionChallenge.lean | CoalitionChallenge.pay_own | H3 | PROVED | not stated | PROVED | docs/stages/553_CoalitionChallenge.md | OK |
| 554 | formal/FavouriteContinuity.lean | FavouriteContinuity.argmax_continuousAt | H3 | PROVED | not stated | PROVED | docs/stages/554_FavouriteContinuity.md | OK |
| 555 | formal/RedundantFirms.lean | RedundantFirms.replicates | H3 | PROVED | not stated | PROVED | docs/stages/555_RedundantFirms.md | OK |
| 556 | formal/FailurePricing.lean | FailurePricing.demand_optimal | H3 | PROVED | not stated | PROVED | docs/stages/556_FailurePricing.md | OK |
| 557 | formal/KnifeEdge.lean | KnifeEdge.mean_log_ratio | H3 | PROVED | not stated | PROVED | docs/stages/557_KnifeEdge.md | OK |
| 558 | formal/PriceMonotone.lean | PriceMonotone.clear_iff | H3 | PROVED | not stated | PROVED | docs/stages/558_PriceMonotone.md | OK |
| 559 | formal/LawOnePrice.lean | LawOnePrice.zero_cost | H3 | PROVED | not stated | PROVED | docs/stages/559_LawOnePrice.md | OK |
| 560 | formal/SidePayments.lean | SidePayments.total_falls | H3 | PROVED | not stated | PROVED | docs/stages/560_SidePayments.md | OK |
| 561 | formal/StrictPoolValue.lean | StrictPoolValue.vc_strict | H3 | PROVED | not stated | PROVED | docs/stages/561_StrictPoolValue.md | OK |
| 562 | formal/BeliefAggregation.lean | BeliefAggregation.demand_sum | H3 | PROVED | not stated | PROVED | docs/stages/562_BeliefAggregation.md | OK |
| 563 | formal/KnifeSpread.lean | KnifeSpread.memLp_comp | H3 | PROVED | not stated | PROVED | docs/stages/563_KnifeSpread.md | OK |
| 564 | formal/SmallIssuance.lean | SmallIssuance.local_unique | H3 | not stated | not stated | PROVED | docs/stages/564_SmallIssuance.md | FILE-NOT-STATED |
| 565 | formal/CohortBox.lean | CohortBox.upper | H3 | PROVED | not stated | PROVED | docs/stages/565_CohortBox.md | OK |
| 566 | formal/CohortNondegenerate.lean | CohortNondegenerate.nondegenerate | H3 | PROVED | not stated | PROVED | docs/stages/566_CohortNondegenerate.md | OK |
| 567 | formal/LowRiskAversion.lean | LowRiskAversion.u_strict | H3 | not stated | not stated | NEGATIVE | docs/stages/567_LowRiskAversion.md | FILE-NOT-STATED |
| 568 | formal/IssuanceReduction.lean | IssuanceReduction.T_step | H3 | PROVED | not stated | PROVED | docs/stages/568_IssuanceReduction.md | OK |
| 569 | formal/CohortNormalForm.lean | CohortNormalForm.to_normal | H3 | PROVED | not stated | PROVED | docs/stages/569_CohortNormalForm.md | OK |
| 570 | formal/FrechetLink.lean | FrechetLink.deriv_formula | H3 | PROVED | not stated | PROVED | docs/stages/570_FrechetLink.md | OK |
| 571 | formal/LogCapFloor.lean | LogCapFloor.ut_le | H3 | not stated | not stated | PROVED | docs/stages/571_LogCapFloor.md | FILE-NOT-STATED |
| 573 | formal/SmallIssuanceModel.lean | SmallIssuanceModel.zero_isFix | H3 | PROVED | not stated | PROVED | docs/stages/573_SmallIssuanceModel.md | OK |
| 574 | formal/UtilFloor.lean | UtilFloor.floor | H3 | not stated | not stated | PROVED | docs/stages/574_UtilFloor.md | FILE-NOT-STATED |
| 575 | formal/UtilTree.lean | UtilTree.equilibrium_exists | H3 | PROVED | not stated | PROVED | docs/stages/575_UtilTree.md | OK |
| 576 | formal/LogEquilibrium.lean | LogEquilibrium.log_equilibrium_exists | H3 | PROVED | not stated | PROVED | docs/stages/576_LogEquilibrium.md | OK |
| 577 | formal/MixedEquilibrium.lean | MixedEquilibrium.mixed_equilibrium_exists | H3 | PROVED | not stated | PROVED | docs/stages/577_MixedEquilibrium.md | OK |
| 578 | formal/SmallIssuanceEconomy.lean | SmallIssuanceEconomy.unique_small_household | H3 | PROVED | not stated | PROVED | docs/stages/578_SmallIssuanceEconomy.md | OK |
| 579 | formal/LowRiskEquilibrium.lean | LowRiskEquilibrium.lowU | H3 | PROVED | not stated | PROVED | docs/stages/579_LowRiskEquilibrium.md | OK |
| 580 | formal/IssuanceContinuation.lean | IssuanceContinuation.unique_all | H3 | PROVED | not stated | PARTIAL | docs/stages/580_IssuanceContinuation.md | MISMATCH |
| 581 | formal/UniformPatience.lean | UniformPatience.unique_uniform | H3 | PROVED | not stated | PROVED | docs/stages/581_UniformPatience.md | OK |
| 582 | formal/TwoPeriodIssuance.lean | TwoPeriodIssuance.unique_two | H3 | PROVED | not stated | PROVED | docs/stages/582_TwoPeriodIssuance.md | OK |
| 583 | formal/IssuanceDeriv.lean | IssuanceDeriv.unique_of_kernel | H3 | not stated | not stated | PARTIAL | docs/stages/583_IssuanceDeriv.md | FILE-NOT-STATED |
| 584 | formal/HorizonThree.lean | HorizonThree.unique_N3 | H3 | not stated | not stated | PROVED | docs/stages/584_HorizonThree.md | FILE-NOT-STATED |
| 585 | formal/StrictPoolCRRA.lean | StrictPoolCRRA.ut_strict | H3 | PROVED | not stated | PROVED | docs/stages/585_StrictPoolCRRA.md | OK |
| 586 | formal/GapBAllN.lean | GapBAllN.unique_all_N | H3 | not stated | not stated | PROVED | docs/stages/586_GapBAllN.md | FILE-NOT-STATED |
| 587 | formal/PairEqualisation.lean | PairEqualisation.deriv_formula | H3 | not stated | not stated | PROVED | docs/stages/587_PairEqualisation.md | FILE-NOT-STATED |
| 588 | formal/KnifeEdgeEqualisation.lean | KnifeEdgeEqualisation.slow_tendsto | H3 | not stated | not stated | PROVED | docs/stages/588_KnifeEdgeEqualisation.md | FILE-NOT-STATED |
| 589 | formal/ManyEqualisation.lean | ManyEqualisation.k_ge | H3 | not stated | not stated | PROVED | docs/stages/589_ManyEqualisation.md | FILE-NOT-STATED |
| 590 | formal/ManyTrap.lean | ManyTrap.mm_nonneg | H3 | not stated | not stated | NEGATIVE | docs/stages/590_ManyTrap.md | FILE-NOT-STATED |
| 591 | formal/ManyThreshold.lean | ManyThreshold.q_gt_one | H3 | not stated | not stated | NEGATIVE | docs/stages/591_ManyThreshold.md | FILE-NOT-STATED |
| 592 | formal/KnifeWander.lean | KnifeWander.block_meas_of | H3 | not stated | not stated | PROVED | docs/stages/592_KnifeWander.md | FILE-NOT-STATED |
| 593 | formal/ManyExact.lean | ManyExact.kf_pos | H3 | not stated | not stated | PROVED | docs/stages/593_ManyExact.md | FILE-NOT-STATED |
| 594 | formal/KnifeReturn.lean | KnifeReturn.f_meas_per | H3 | not stated | not stated | PROVED | docs/stages/594_KnifeReturn.md | FILE-NOT-STATED |
| 595 | formal/CorrelatedFailure.lean | CorrelatedFailure.root_exists | H3 | PARTIAL | not stated | PROVED | docs/stages/595_CorrelatedFailure.md | MISMATCH |
| 596 | formal/WealthSplit.lean | WealthSplit.scale | H3 | PARTIAL | not stated | PROVED | docs/stages/596_WealthSplit.md | MISMATCH |
| 597 | formal/BeliefComplete.lean | BeliefComplete.budget | H3 | PARTIAL | not stated | PROVED | docs/stages/597_BeliefComplete.md | MISMATCH |
| 598 | formal/CorrelatedCRRA.lean | CorrelatedCRRA.root_exists | H3 | PARTIAL | not stated | PROVED | docs/stages/598_CorrelatedCRRA.md | MISMATCH |
| 599 | formal/CRRASplit.lean | CRRASplit.split_optimal | H3 | PARTIAL | not stated | PROVED | docs/stages/599_CRRASplit.md | MISMATCH |
| 600 | formal/StorageCycle.lean | StorageCycle.withStorage | H3 | PARTIAL | not stated | PROVED | docs/stages/600_StorageCycle.md | MISMATCH |
| 601 | formal/StorageSetup.lean | StorageSetup.storageSetup | H3 | PARTIAL | not stated | PROVED | docs/stages/601_StorageSetup.md | MISMATCH |
| 602 | formal/HeteroFailurePricing.lean | HeteroFailurePricing.price_held | H3 | PARTIAL | not stated | PROVED | docs/stages/602_HeteroFailurePricing.md | MISMATCH |
| 603 | formal/KnifePoint.lean | KnifePoint.hits_zero | H3 | PARTIAL | not stated | PARTIAL | docs/stages/603_KnifePoint.md | OK |
| 604 | formal/KnifeLattice.lean | KnifeLattice.visited_io | H3 | PROVED | not stated | PARTIAL | docs/stages/604_KnifeLattice.md | MISMATCH |
| 605 | formal/RandomShares.lean | RandomShares.ratio_zero_ae | H3 | PARTIAL | not stated | PROVED | docs/stages/605_RandomShares.md | MISMATCH |
| 606 | formal/RevealedUtility.lean | RevealedUtility.U_trade | H3 | PARTIAL | not stated | PROVED | docs/stages/606_RevealedUtility.md | MISMATCH |
| 607 | formal/RandomContrib.lean | RandomContrib.floor | H3 | PARTIAL | not stated | PARTIAL | docs/stages/607_RandomContrib.md | OK |
| 608 | formal/ContribContraction.lean | ContribContraction.bounds_one | H3 | not stated | not stated | PARTIAL | docs/stages/608_ContribContraction.md | FILE-NOT-STATED |
| 609 | formal/KnifeLevy.lean | KnifeLevy.residue | H3 | PARTIAL | not stated | PARTIAL | docs/stages/609_KnifeLevy.md | OK |
| 610 | formal/IntermittentContrib.lean | IntermittentContrib.step_lower | H3 | PARTIAL | not stated | PROVED | docs/stages/610_IntermittentContrib.md | MISMATCH |
| 611 | formal/ShareForgetting.lean | ShareForgetting.B_le | H3 | PARTIAL | not stated | PROVED | docs/stages/611_ShareForgetting.md | MISMATCH |
| 612 | formal/StationaryShares.lean | StationaryShares.Z_cauchy | H3 | PROVED | not stated | PARTIAL | docs/stages/612_StationaryShares.md | MISMATCH |
| 613 | formal/StationaryLaw.lean | StationaryLaw.shift_preserves | H3 | PARTIAL | not stated | PROVED | docs/stages/613_StationaryLaw.md | MISMATCH |
| 614 | formal/StationaryUnique.lean | StationaryUnique.g_succ | H3 | PARTIAL | not stated | PROVED | docs/stages/614_StationaryUnique.md | MISMATCH |
| 615 | formal/ShareLawConvergence.lean | ShareLawConvergence.X_succ' | H3 | PARTIAL | not stated | PROVED | docs/stages/615_ShareLawConvergence.md | MISMATCH |
| 616 | formal/IntermittentForgetting.lean | IntermittentForgetting.block | H3 | PARTIAL | not stated | PARTIAL | docs/stages/616_IntermittentForgetting.md | OK |
| 617 | formal/KnifeWindow.lean | KnifeWindow.small_sum | H3 | PARTIAL | not stated | PARTIAL | docs/stages/617_KnifeWindow.md | OK |
| 618 | formal/LetacGeneral.lean | LetacGeneral.Zlim_fixed | H3 | PARTIAL | not stated | PROVED | docs/stages/618_LetacGeneral.md | MISMATCH |
| 619 | formal/WindowStationary.lean | WindowStationary.window_contract | H3 | PARTIAL | not stated | PROVED | docs/stages/619_WindowStationary.md | MISMATCH |
| 620 | formal/LetacAe.lean | LetacAe.Zl_fixed | H3 | PARTIAL | not stated | PROVED | docs/stages/620_LetacAe.md | MISMATCH |
| 621 | formal/GapStationary.lean | GapStationary.step_weak | H3 | PARTIAL | not stated | PROVED | docs/stages/621_GapStationary.md | MISMATCH |
| 622 | formal/EnvStationary.lean | EnvStationary.converge | H3 | PARTIAL | not stated | PARTIAL | docs/stages/622_EnvStationary.md | OK |
| 623 | formal/PathwiseShares.lean | PathwiseShares.ratio_zero | H3 | PARTIAL | not stated | PROVED | docs/stages/623_PathwiseShares.md | MISMATCH |
| 624 | formal/BirkhoffBounded.lean | BirkhoffBounded.maximal | H3 | PARTIAL | not stated | PROVED | docs/stages/624_BirkhoffBounded.md | MISMATCH |
| 625 | formal/BirkhoffNonErgodic.lean | BirkhoffNonErgodic.converges | H3 | PARTIAL | not stated | PROVED | docs/stages/625_BirkhoffNonErgodic.md | MISMATCH |
| 626 | formal/IntegrableGap.lean | IntegrableGap.maximal' | H3 | PARTIAL | not stated | PROVED | docs/stages/626_IntegrableGap.md | MISMATCH |
| 627 | formal/KnifeRecurrence.lean | KnifeRecurrence.pos_neg | H3 | PARTIAL | not stated | PROVED | docs/stages/627_KnifeRecurrence.md | MISMATCH |
| 628 | formal/KnifeBounded.lean | KnifeBounded.mart | H3 | PARTIAL | not stated | PROVED | docs/stages/628_KnifeBounded.md | MISMATCH |
| 629 | formal/KnifeGeneral.lean | KnifeGeneral.reach | H3 | PARTIAL | not stated | PROVED | docs/stages/629_KnifeGeneral.md | MISMATCH |
| 630 | formal/KnifeDichotomy.lean | KnifeDichotomy.escape | H3 | PARTIAL | not stated | PROVED | docs/stages/630_KnifeDichotomy.md | MISMATCH |
| 631 | formal/KnifeSum.lean | KnifeSum.shift_law | H3 | PARTIAL | not stated | PROVED | docs/stages/631_KnifeSum.md | MISMATCH |
| 632 | formal/KnifeCount.lean | KnifeCount.cell | H3 | PARTIAL | not stated | PROVED | docs/stages/632_KnifeCount.md | MISMATCH |
| 633 | formal/KnifeChungFuchs.lean | KnifeChungFuchs.sum_infinite | H3 | PARTIAL | not stated | PROVED | docs/stages/633_KnifeChungFuchs.md | MISMATCH |
| 634 | formal/KnifeBirkhoff.lean | KnifeBirkhoff.birkhoffErgodicTheorem' | H3 | not stated | not stated | PROVED | docs/stages/634_KnifeBirkhoff.md | FILE-NOT-STATED |
| 635 | formal/KnifeErgodic.lean | KnifeErgodic.ergodic_average | H3 | PROVED | not stated | PROVED | docs/stages/635_KnifeErgodic.md | OK |
| 636 | formal/KnifeAtkinson.lean | KnifeAtkinson.null_A | H3 | PROVED | not stated | PROVED | docs/stages/636_KnifeAtkinson.md | OK |
| 637 | formal/ContinuousRevealed.lean | ContinuousRevealed.V_trade | H3 | PARTIAL | not stated | PROVED | docs/stages/637_ContinuousRevealed.md | MISMATCH |
| 638 | formal/ErgodicShares.lean | ErgodicShares.log_sum_atTop | H3 | PROVED | not stated | PROVED | docs/stages/638_ErgodicShares.md | OK |
| 639 | formal/UnboundedGaps.lean | UnboundedGaps.gap_floor | H3 | PARTIAL | not stated | PROVED | docs/stages/639_UnboundedGaps.md | MISMATCH |
| 640 | formal/StationaryDependent.lean | StationaryDependent.X_step | H3 | PARTIAL | not stated | PROVED | docs/stages/640_StationaryDependent.md | MISMATCH |
| 641 | formal/WindowDependent.lean | WindowDependent.unique | H3 | PARTIAL | not stated | PARTIAL | docs/stages/641_WindowDependent.md | OK |
| 642 | formal/RandomGrowthRate.lean | RandomGrowthRate.rate_gap | H3 | PARTIAL | not stated | PROVED | docs/stages/642_RandomGrowthRate.md | MISMATCH |
| 643 | formal/IncompleteStatePrices.lean | IncompleteStatePrices.foc_dir | H3 | PARTIAL | not stated | PROVED | docs/stages/643_IncompleteStatePrices.md | MISMATCH |
| 644 | formal/BeliefLink.lean | BeliefLink.log_price | H3 | PARTIAL | not stated | PARTIAL | docs/stages/644_BeliefLink.md | OK |
| 645 | formal/BeliefVote.lean | BeliefVote.median_fixed | H3 | PARTIAL | not stated | PARTIAL | docs/stages/645_BeliefVote.md | OK |
| 646 | formal/VoteContinuity.lean | VoteContinuity.budget | H3 | PARTIAL | not stated | PARTIAL | docs/stages/646_VoteContinuity.md | OK |
| 647 | formal/StrictRevealed.lean | StrictRevealed.U_trade | H3 | PARTIAL | not stated | PARTIAL | docs/stages/647_StrictRevealed.md | OK |
| 648 | formal/FlatExists.lean | FlatExists.flat_strict | H3 | PARTIAL | not stated | PROVED | docs/stages/648_FlatExists.md | MISMATCH |
| 649 | formal/WindDownEmbed.lean | WindDownEmbed.wind_delivers | H3 | PARTIAL | not stated | PARTIAL | docs/stages/649_WindDownEmbed.md | OK |
| 650 | formal/WindDownFull.lean | WindDownFull.net_rest | H3 | PARTIAL | not stated | PROVED | docs/stages/650_WindDownFull.md | MISMATCH |
| 651 | formal/EquilibriumContinuity.lean | EquilibriumContinuity.closed_graph_cont | H3 | not stated | not stated | PARTIAL | docs/stages/651_EquilibriumContinuity.md | FILE-NOT-STATED |
| 652 | formal/ForeseenPoolCRRA.lean | ForeseenPoolCRRA.foreseen_pool_of_supplied_equilibrium_graph | H3 | PARTIAL | not stated | PARTIAL | docs/stages/652_ForeseenPoolCRRA.md | OK |
| 653 | formal/ForeseenUndefeated.lean | ForeseenUndefeated.median_undefeated | H3 | PARTIAL | not stated | PROVED | docs/stages/653_ForeseenUndefeated.md | MISMATCH |
| 654 | formal/ForeseenSurplus.lean | ForeseenSurplus.opt_exists | H3 | PARTIAL | not stated | PARTIAL | docs/stages/654_ForeseenSurplus.md | OK |
| 655 | formal/SurplusPositive.lean | SurplusPositive.opt_pos | H3 | PARTIAL | not stated | PARTIAL | docs/stages/655_SurplusPositive.md | OK |
| 656 | formal/SurplusUnique.lean | SurplusUnique.saving_antitone | H3 | PARTIAL | not stated | PROVED | docs/stages/656_SurplusUnique.md | MISMATCH |
| 657 | formal/ControlVotesForeseen.lean | ControlVotesForeseen.foreseen_profile | H3 | PARTIAL | not stated | PARTIAL | docs/stages/657_ControlVotesForeseen.md | OK |
| 658 | formal/UndefeatedUnique.lean | UndefeatedUnique.undefeated_median | H3 | PARTIAL | not stated | PROVED | docs/stages/658_UndefeatedUnique.md | MISMATCH |
| 659 | formal/RiskNeutralStep.lean | RiskNeutralStep.eg_exists | H3 | PARTIAL | not stated | PROVED | docs/stages/659_RiskNeutralStep.md | MISMATCH |
| 660 | formal/ForeseenTransfers.lean | ForeseenTransfers.L_concave | H3 | PARTIAL | not stated | PARTIAL | docs/stages/660_ForeseenTransfers.md | OK |
| 661 | formal/MixedFisher.lean | MixedFisher.euler | H3 | PARTIAL | not stated | PARTIAL | docs/stages/661_MixedFisher.md | OK |
| 662 | formal/FisherUnique.lean | FisherUnique.eqm_maximises | H3 | PARTIAL | not stated | PARTIAL | docs/stages/662_FisherUnique.md | OK |
| 663 | formal/FisherPrices.lean | FisherPrices.swap | H3 | PROVED | not stated | PROVED | docs/stages/663_FisherPrices.md | OK |
| 664 | formal/SavingPositive.lean | SavingPositive.saving_zero_unique | H3 | PARTIAL | not stated | PROVED | docs/stages/664_SavingPositive.md | MISMATCH |
| 665 | formal/StepUnique.lean | StepUnique.saving_anti | H3 | PARTIAL | not stated | PROVED | docs/stages/665_StepUnique.md | MISMATCH |
| 666 | formal/PortfolioUnique.lean | PortfolioUnique.L_strict | H3 | PARTIAL | not stated | PROVED | docs/stages/666_PortfolioUnique.md | MISMATCH |
| 667 | formal/TieRule.lean | TieRule.lowest_undefeated | H3 | PARTIAL | not stated | PROVED | docs/stages/667_TieRule.md | MISMATCH |
| 668 | formal/InadaFisher.lean | InadaFisher.max_inP | H3 | PARTIAL | not stated | PARTIAL | docs/stages/668_InadaFisher.md | OK |
| 669 | formal/EISPlan.lean | EISPlan.plan_optimal | H3 | PARTIAL | not stated | PROVED | docs/stages/669_EISPlan.md | MISMATCH |
| 670 | formal/LogHorizon.lean | LogHorizon.plan_bound | H3 | PARTIAL | not stated | PROVED | docs/stages/670_LogHorizon.md | MISMATCH |
| 671 | formal/LogHorizonHist.lean | LogHorizonHist.plan_bound | H3 | PARTIAL | not stated | PROVED | docs/stages/671_LogHorizonHist.md | MISMATCH |
| 672 | formal/EISMarket.lean | EISMarket.feq_closed | H3 | PARTIAL | not stated | PARTIAL | docs/stages/672_EISMarket.md | OK |
| 673 | formal/EISBox.lean | EISBox.box_exists | H3 | PARTIAL | not stated | PARTIAL | docs/stages/673_EISBox.md | OK |
| 674 | formal/PriceUnique.lean | PriceUnique.holdings_unique | H3 | PARTIAL | not stated | PARTIAL | docs/stages/674_PriceUnique.md | OK |
| 675 | formal/CrraStrictQC.lean | CrraStrictQC.strictQC_of_ce | H3 | PARTIAL | not stated | PARTIAL | docs/stages/675_CrraStrictQC.md | OK |
| 676 | formal/EZHorizon.lean | EZHorizon.bellman_step | H3 | PARTIAL | not stated | PARTIAL | docs/stages/676_EZHorizon.md | OK |
| 677 | formal/EZHorizonHist.lean | EZHorizonHist.dated_value | H3 | PARTIAL | not stated | PARTIAL | docs/stages/677_EZHorizonHist.md | OK |
| 678 | formal/InstalledCapital.lean | InstalledCapital.lpath_exists_unique | H3 | PARTIAL | not stated | PROVED | docs/stages/678_InstalledCapital.md | MISMATCH |
| 679 | formal/JointLoop.lean | JointLoop.jpath_exists_unique | H3 | PARTIAL | not stated | PROVED | docs/stages/679_JointLoop.md | MISMATCH |
| 680 | formal/PooledLoop.lean | PooledLoop.ppath_exists_unique | H3 | PARTIAL | not stated | PROVED | docs/stages/680_PooledLoop.md | MISMATCH |
| 681 | formal/EffortLearning.lean | EffortLearning.mpath_exists_unique | H3 | PARTIAL | not stated | PARTIAL | docs/stages/681_EffortLearning.md | OK |
| 682 | formal/EndogenousMenu.lean | EndogenousMenu.epath_exists_unique | H3 | PARTIAL | not stated | PROVED | docs/stages/682_EndogenousMenu.md | MISMATCH |
| 683 | formal/FailureLoop.lean | FailureLoop.fpath_exists_unique | H3 | PARTIAL | not stated | PARTIAL | docs/stages/683_FailureLoop.md | OK |
| 684 | formal/ForeseenLoop.lean | ForeseenLoop.fore_nonempty | H3 | PARTIAL | not stated | PARTIAL | docs/stages/684_ForeseenLoop.md | OK |
| 685 | formal/RobustLoop.lean | RobustLoop.rpath_exists_unique | H3 | PARTIAL | not stated | PARTIAL | docs/stages/685_RobustLoop.md | OK |
| 686 | formal/ForwardLoop.lean | ForwardLoop.dpath_exists_unique | H3 | PARTIAL | not stated | PARTIAL | docs/stages/686_ForwardLoop.md | OK |
| 687 | formal/SelfSustaining.lean | SelfSustaining.savings_floor | H3 | PARTIAL | not stated | PARTIAL | docs/stages/687_SelfSustaining.md | OK |
| 688 | formal/IncomeFloor.lean | IncomeFloor.agg_income_floor | H3 | PARTIAL | not stated | PARTIAL | docs/stages/688_IncomeFloor.md | OK |
| 689 | formal/Reserves.lean | Reserves.rpath_exists_unique | H3 | PARTIAL | not stated | PROVED | docs/stages/689_Reserves.md | MISMATCH |
| 690 | formal/OperatingCost.lean | OperatingCost.cost_accounts | H3 | PARTIAL | not stated | PROVED | docs/stages/690_OperatingCost.md | MISMATCH |
| 691 | formal/InstalledVote.lean | InstalledVote.vpath_exists_unique | H3 | PARTIAL | not stated | PARTIAL | docs/stages/691_InstalledVote.md | OK |
| 692 | formal/EZLimit.lean | EZLimit.rate_limit | H3 | PARTIAL | not stated | PROVED | docs/stages/692_EZLimit.md | MISMATCH |
| 693 | formal/EZBest.lean | EZBest.best_exists | H3 | PARTIAL | not stated | PROVED | docs/stages/693_EZBest.md | MISMATCH |
| 694 | formal/EZPlan.lean | EZPlan.plan_bound | H3 | PARTIAL | not stated | PROVED | docs/stages/694_EZPlan.md | MISMATCH |
| 695 | formal/ReactivePlan.lean | ReactivePlan.scale_val | H3 | PARTIAL | not stated | PARTIAL | docs/stages/695_ReactivePlan.md | OK |
| 696 | formal/NonLogLoop.lean | NonLogLoop.loop_exists | H3 | PROVED | not stated | PARTIAL | docs/stages/696_NonLogLoop.md | MISMATCH |
| 697 | formal/ProfileUnique.lean | ProfileUnique.not_unique | H3 | PARTIAL | not stated | NEGATIVE | docs/stages/697_ProfileUnique.md | MISMATCH |
| 698 | formal/JointFailure.lean | JointFailure.no_eq_joint | H3 | PARTIAL | not stated | PARTIAL | docs/stages/698_JointFailure.md | OK |
| 699 | formal/LimitedLiability.lean | LimitedLiability.split | H3 | PARTIAL | not stated | PROVED | docs/stages/699_LimitedLiability.md | MISMATCH |
| 700 | formal/OutsideClaims.lean | OutsideClaims.outside_accounts | H3 | PARTIAL | not stated | PROVED | docs/stages/700_OutsideClaims.md | MISMATCH |
| 701 | formal/ResaleMarket.lean | ResaleMarket.resale_eq | H3 | PARTIAL | not stated | PARTIAL | docs/stages/701_ResaleMarket.md | OK |
| 702 | formal/CombinedLoop.lean | CombinedLoop.balanceK | H3 | PARTIAL | not stated | PROVED | docs/stages/702_CombinedLoop.md | MISMATCH |
| 703 | formal/MasterLoop.lean | MasterLoop.mpath_exists_unique | H3 | PARTIAL | not stated | PARTIAL | docs/stages/703_MasterLoop.md | OK |
| 704 | formal/EffortFixedPoint.lean | EffortFixedPoint.effort_fixed | H3 | PARTIAL | not stated | PARTIAL | docs/stages/704_EffortFixedPoint.md | OK |
| 705 | formal/NetVote.lean | NetVote.nvotes_undefeated | H3 | PARTIAL | not stated | PARTIAL | docs/stages/705_NetVote.md | OK |
| 706 | formal/NegRhoLoop.lean | NegRhoLoop.loop_unique_neg | H3 | PARTIAL | not stated | PARTIAL | docs/stages/706_NegRhoLoop.md | OK |
| 707 | formal/SelectProfile.lean | SelectProfile.least_foreseen | H3 | PROVED | not stated | PARTIAL | docs/stages/707_SelectProfile.md | MISMATCH |
| 708 | formal/LargeHousehold.lean | LargeHousehold.no_wealth_free_rate | H3 | PROVED | not stated | NEGATIVE | docs/stages/708_LargeHousehold.md | MISMATCH |
| 709 | formal/CostFloor.lean | CostFloor.cap_floor | H3 | PROVED | not stated | PROVED | docs/stages/709_CostFloor.md | OK |
| 710 | formal/ResaleFriction.lean | ResaleFriction.churn_cost | H3 | PROVED | not stated | PROVED | docs/stages/710_ResaleFriction.md | OK |
| 711 | formal/NetMaster.lean | NetMaster.nmpath_exists_unique | H3 | PARTIAL | not stated | PROVED | docs/stages/711_NetMaster.md | MISMATCH |
| 712 | formal/RetentionVote.lean | RetentionVote.rmed_undefeated | H3 | PARTIAL | not stated | PARTIAL | docs/stages/712_RetentionVote.md | OK |
| 713 | formal/ReserveCover.lean | ReserveCover.opt_exists | H3 | PROVED | not stated | PARTIAL | docs/stages/713_ReserveCover.md | MISMATCH |
| 714 | formal/EffortSelect.lean | EffortSelect.least_fix | H3 | PARTIAL | not stated | PARTIAL | docs/stages/714_EffortSelect.md | OK |
| 715 | formal/ImpactBound.lean | ImpactBound.exists_opt | H3 | PARTIAL | not stated | PROVED | docs/stages/715_ImpactBound.md | MISMATCH |
| 716 | formal/Lemons.lean | Lemons.trade_needs_gains | H3 | PARTIAL | not stated | NEGATIVE | docs/stages/716_Lemons.md | MISMATCH |
| 717 | formal/ResalePrice.lean | ResalePrice.clearing_witness_composition | H3 | PARTIAL | not stated | PARTIAL | docs/stages/717_ResalePrice.md | OK |
| 718 | formal/NegRhoMulti.lean | NegRhoMulti.two_fix | H3 | PARTIAL | not stated | NEGATIVE | docs/stages/718_NegRhoMulti.md | MISMATCH |
| 719 | formal/ValueCoeff.lean | ValueCoeff.Aseq_closed | H3 | PARTIAL | not stated | PROVED | docs/stages/719_ValueCoeff.md | MISMATCH |
| 720 | formal/SupplierFee.lean | SupplierFee.fee_witness_composition | H3 | PARTIAL | not stated | PROVED | docs/stages/720_SupplierFee.md | MISMATCH |
| 721 | formal/GreatestProfile.lean | GreatestProfile.greatest_foreseen | H3 | PARTIAL | not stated | PROVED | docs/stages/721_GreatestProfile.md | MISMATCH |
| 722 | formal/KellyClosed.lean | KellyClosed.kelly_closed | H3 | PARTIAL | not stated | PROVED | docs/stages/722_KellyClosed.md | MISMATCH |
| 723 | formal/RetentionIdeal.lean | RetentionIdeal.sp_of_concave | H3 | PARTIAL | not stated | PROVED | docs/stages/723_RetentionIdeal.md | MISMATCH |
| 724 | formal/EqFloors.lean | EqFloors.price_floor | H3 | PARTIAL | not stated | PROVED | docs/stages/724_EqFloors.md | MISMATCH |
| 725 | formal/ValueCoeffDated.lean | ValueCoeffDated.AseqT_closed | H3 | PARTIAL | not stated | PROVED | docs/stages/725_ValueCoeffDated.md | MISMATCH |
| 726 | formal/FiniteHorizonOpt.lean | FiniteHorizonOpt.plan_le | H3 | PARTIAL | not stated | PROVED | docs/stages/726_FiniteHorizonOpt.md | MISMATCH |
| 727 | formal/ResaleDemand.lean | ResaleDemand.resale_clears | H3 | PARTIAL | not stated | PARTIAL | docs/stages/727_ResaleDemand.md | OK |
| 728 | formal/IncomeMultiplier.lean | IncomeMultiplier.spend_lt | H3 | PARTIAL | not stated | NEGATIVE | docs/stages/728_IncomeMultiplier.md | MISMATCH |
| 729 | formal/EqContinuity.lean | EqContinuity.eq_continuous | H3 | PARTIAL | not stated | PROVED | docs/stages/729_EqContinuity.md | MISMATCH |
| 730 | formal/StochasticOpt.lean | StochasticOpt.policy_le | H3 | PARTIAL | not stated | PROVED | docs/stages/730_StochasticOpt.md | MISMATCH |
| 731 | formal/ResaleUnique.lean | ResaleUnique.resale_unique | H3 | PARTIAL | not stated | PARTIAL | docs/stages/731_ResaleUnique.md | OK |
| 732 | formal/LogMarkov.lean | LogMarkov.Am_closed | H3 | PARTIAL | not stated | PROVED | docs/stages/732_LogMarkov.md | MISMATCH |
| 733 | formal/MarkovCoeff.lean | MarkovCoeff.Bm_bounds | H3 | PARTIAL | not stated | PARTIAL | docs/stages/733_MarkovCoeff.md | OK |
| 734 | formal/ResaleBoundary.lean | ResaleBoundary.resale_regimes | H3 | PARTIAL | not stated | PROVED | docs/stages/734_ResaleBoundary.md | MISMATCH |
| 735 | formal/LogNoTruncation.lean | LogNoTruncation.log_optimal | H3 | PARTIAL | not stated | PROVED | docs/stages/735_LogNoTruncation.md | MISMATCH |
| 736 | formal/InfiniteHorizon.lean | InfiniteHorizon.vstar_unique | H3 | PARTIAL | not stated | PROVED | docs/stages/736_InfiniteHorizon.md | MISMATCH |
| 737 | formal/NegishiIncome.lean | NegishiIncome.negishi_budget | H3 | not stated | not stated | PARTIAL | docs/stages/737_NegishiIncome.md | FILE-NOT-STATED |
| 738 | formal/NegishiContinuity.lean | NegishiContinuity.argmax_image_continuous | H3 | not stated | not stated | PROVED | docs/stages/738_NegishiContinuity.md | FILE-NOT-STATED |
| 739 | formal/StochasticInfinite.lean | StochasticInfinite.vstar_unique | H3 | not stated | not stated | PARTIAL | docs/stages/739_StochasticInfinite.md | FILE-NOT-STATED |
| 740 | formal/LogInfinite.lean | LogInfinite.bell_all | H3 | not stated | not stated | PROVED | docs/stages/740_LogInfinite.md | FILE-NOT-STATED |
| 741 | formal/MarkovLimit.lean | MarkovLimit.coeff_limit | H3 | not stated | not stated | PARTIAL | docs/stages/741_MarkovLimit.md | FILE-NOT-STATED |
| 742 | formal/NegishiPrice.lean | NegishiPrice.price_step | H3 | PROVED | not stated | PARTIAL | docs/stages/742_NegishiPrice.md | MISMATCH |
| 743 | formal/MarkovHom.lean | MarkovHom.fixed_unique | H3 | PROVED | not stated | PROVED | docs/stages/743_MarkovHom.md | OK |
| 744 | formal/StochasticHistory.lean | StochasticHistory.history_le | H3 | PROVED | not stated | PROVED | docs/stages/744_StochasticHistory.md | OK |
| 745 | formal/RetentionCRRA.lean | RetentionCRRA.crra_voted_undefeated | H3 | PROVED | not stated | PROVED | docs/stages/745_RetentionCRRA.md | OK |
| 746 | formal/LogShock.lean | LogShock.bell_all | H3 | PROVED | not stated | PROVED | docs/stages/746_LogShock.md | OK |
| 747 | formal/NegishiFace.lean | NegishiFace.weights_face | H3 | PROVED | not stated | PARTIAL | docs/stages/747_NegishiFace.md | MISMATCH |
| 748 | formal/NegishiCommon.lean | NegishiCommon.a3_common | H3 | PROVED | not stated | PROVED | docs/stages/748_NegishiCommon.md | OK |
| 749 | formal/NegishiHetero.lean | NegishiHetero.a3_hetero | H3 | PROVED | not stated | PROVED | docs/stages/749_NegishiHetero.md | OK |
| 750 | formal/EffortLinear.lean | EffortLinear.knife_edge_witness_composition | H3 | PROVED | not stated | NEGATIVE | docs/stages/750_EffortLinear.md | MISMATCH |
| 751 | formal/ReserveLoop.lean | ReserveLoop.reserve_loop | H3 | PROVED | not stated | PROVED | docs/stages/751_ReserveLoop.md | OK |
| 752 | formal/SingleIssueUnique.lean | SingleIssueUnique.path_unique | H3 | PROVED | not stated | PROVED | docs/stages/752_SingleIssueUnique.md | OK |
| 753 | formal/MultiIssueUnique.lean | MultiIssueUnique.two_eq_ineq | H3 | PROVED | not stated | PROVED | docs/stages/753_MultiIssueUnique.md | OK |
| 754 | formal/ReserveMaster.lean | ReserveMaster.rstep_exists | H3 | PROVED | not stated | PROVED | docs/stages/754_ReserveMaster.md | OK |
| 755 | formal/MedianStrategyProof.lean | MedianStrategyProof.rmed_strategyproof | H3 | PROVED | not stated | PROVED | docs/stages/755_MedianStrategyProof.md | OK |
| 756 | formal/LeastFromBottom.lean | LeastFromBottom.kleene_cube | H3 | PROVED | not stated | PROVED | docs/stages/756_LeastFromBottom.md | OK |
| 757 | formal/BellmanConcave.lean | BellmanConcave.sup_concave | H3 | PROVED | not stated | PROVED | docs/stages/757_BellmanConcave.md | OK |
| 758 | formal/VoteMonotone.lean | VoteMonotone.vval_mono | H3 | PROVED | not stated | PROVED | docs/stages/758_VoteMonotone.md | OK |
| 759 | formal/ReserveSaving.lean | ReserveSaving.expected_value | H3 | PROVED | not stated | PROVED | docs/stages/759_ReserveSaving.md | OK |
| 760 | formal/LemonsLoop.lean | LemonsLoop.no_trade | H3 | PROVED | not stated | PARTIAL | docs/stages/760_LemonsLoop.md | MISMATCH |
| 761 | formal/ProductivityResale.lean | ProductivityResale.resv_scale | H3 | PROVED | not stated | PROVED | docs/stages/761_ProductivityResale.md | OK |
| 762 | formal/ShockRange.lean | ShockRange.g_le_one | H3 | PROVED | not stated | PARTIAL | docs/stages/762_ShockRange.md | MISMATCH |
| 763 | formal/ConcaveRevealed.lean | ConcaveRevealed.core | H3 | not stated | not stated | PROVED | docs/stages/763_ConcaveRevealed.md | FILE-NOT-STATED |
| 764 | formal/LemonsActive.lean | LemonsActive.exists_largest | H3 | not stated | not stated | PROVED | docs/stages/764_LemonsActive.md | FILE-NOT-STATED |
| 765 | formal/StepMultiple.lean | StepMultiple.opt_at | H3 | not stated | not stated | NEGATIVE | docs/stages/765_StepMultiple.md | FILE-NOT-STATED |
| 766 | formal/LogShockR.lean | LogShockR.bell_all | H3 | not stated | not stated | PROVED | docs/stages/766_LogShockR.md | FILE-NOT-STATED |
| 767 | formal/KernelSplit.lean | KernelSplit.opt | H3 | not stated | not stated | NEGATIVE | docs/stages/767_KernelSplit.md | FILE-NOT-STATED |
| 768 | formal/CRRAValueIteration.lean | CRRAValueIteration.bound | H3 | not stated | not stated | PROVED | docs/stages/768_CRRAValueIteration.md | FILE-NOT-STATED |
| 769 | formal/CRRAVerification.lean | CRRAVerification.split | H3 | not stated | not stated | PROVED | docs/stages/769_CRRAVerification.md | FILE-NOT-STATED |
| 770 | formal/CRRAContinuous.lean | CRRAContinuous.obj_hom | H3 | not stated | not stated | PROVED | docs/stages/770_CRRAContinuous.md | FILE-NOT-STATED |
| 771 | formal/UndominatedRates.lean | UndominatedRates.dominated | H3 | not stated | not stated | PARTIAL | docs/stages/771_UndominatedRates.md | FILE-NOT-STATED |
| 772 | formal/PowerMeanHom.lean | PowerMeanHom.pm_mono | H3 | not stated | not stated | PROVED | docs/stages/772_PowerMeanHom.md | FILE-NOT-STATED |
| 773 | formal/HalfWeightTie.lean | HalfWeightTie.V_strict | H3 | not stated | not stated | NEGATIVE | docs/stages/773_HalfWeightTie.md | FILE-NOT-STATED |
| 775 | formal/CrraZeroState.lean | CrraZeroState.u0_eq_ut | H3 | not stated | not stated | PROVED | docs/stages/775_CrraZeroState.md | FILE-NOT-STATED |
| 776 | formal/ClaimantHouseholds.lean | ClaimantHouseholds.col_sum | H3 | not stated | not stated | PROVED | docs/stages/776_ClaimantHouseholds.md | FILE-NOT-STATED |
| 777 | formal/ScrapIdle.lean | ScrapIdle.sstep_zero | H3 | not stated | not stated | PROVED | docs/stages/777_ScrapIdle.md | FILE-NOT-STATED |
| 778 | formal/HouseholdFloor.lean | HouseholdFloor.sum_after | H3 | not stated | not stated | PARTIAL | docs/stages/778_HouseholdFloor.md | FILE-NOT-STATED |
| 779 | formal/DisputeCost.lean | DisputeCost.costD_le_fund | H3 | not stated | not stated | PROVED | docs/stages/779_DisputeCost.md | FILE-NOT-STATED |
| 780 | formal/LogPlusOverlap.lean | LogPlusOverlap.tangent | H3 | not stated | not stated | PROVED | docs/stages/780_LogPlusOverlap.md | FILE-NOT-STATED |
| 781 | formal/ShareFloor.lean | ShareFloor.after_ge_own | H3 | not stated | not stated | PARTIAL | docs/stages/781_ShareFloor.md | FILE-NOT-STATED |
| 782 | formal/DelayedClaims.lean | DelayedClaims.path_nonneg | H3 | not stated | not stated | PARTIAL | docs/stages/782_DelayedClaims.md | FILE-NOT-STATED |
| 783 | formal/ConcaveApprox.lean | ConcaveApprox.Pε_compact | H3 | not stated | not stated | PROVED | docs/stages/783_ConcaveApprox.md | FILE-NOT-STATED |
| 784 | formal/CommonSpan.lean | CommonSpan.span_price | H3 | not stated | not stated | PROVED | docs/stages/784_CommonSpan.md | FILE-NOT-STATED |
| 785 | formal/StepSlope.lean | StepSlope.f_eq_V | H3 | not stated | not stated | PARTIAL | docs/stages/785_StepSlope.md | FILE-NOT-STATED |
| 786 | formal/LogContinuous.lean | LogContinuous.obj_hom | H3 | not stated | not stated | PROVED | docs/stages/786_LogContinuous.md | FILE-NOT-STATED |
| 787 | formal/FundedCycle.lean | FundedCycle.claims_capped | H3 | not stated | not stated | PROVED | docs/stages/787_FundedCycle.md | FILE-NOT-STATED |
| 788 | formal/FundedReturn.lean | GatedPath.gated_path | H3 | PROVED | not stated | PROVED | docs/stages/788_FundedReturn.md | OK |
| 790 | formal/DisputedFund.lean | DisputedFund.upd1_ok | H3 | not stated | not stated | PROVED | docs/stages/790_DisputedFund.md | FILE-NOT-STATED |
| 791 | formal/FormedCycle.lean | FormedCycle.resources_pos | H3 | not stated | not stated | PROVED | docs/stages/791_FormedCycle.md | FILE-NOT-STATED |
| 792 | formal/DividendFloor.lean | DividendFloor.volume_lower | H3 | not stated | not stated | PROVED | docs/stages/792_DividendFloor.md | FILE-NOT-STATED |
| 793 | formal/FormedDispute.lean | FormedDispute.empty_ok | H3 | not stated | not stated | PROVED | docs/stages/793_FormedDispute.md | FILE-NOT-STATED |
| 794 | formal/AnticipatedCycle.lean | AnticipatedCycle.unit_le | H3 | not stated | not stated | PROVED | docs/stages/794_AnticipatedCycle.md | FILE-NOT-STATED |
| 795 | formal/ForwardFormation.lean | ForwardFormation.lift_future | H3 | not stated | not stated | PARTIAL | docs/stages/795_ForwardFormation.md | FILE-NOT-STATED |
| 796 | formal/RecurrentFloor.lean | RecurrentFloor.seq_floor | H3 | not stated | not stated | PROVED | docs/stages/796_RecurrentFloor.md | FILE-NOT-STATED |
| 797 | formal/SeededClaim.lean | SeededClaim.seed_total | H3 | not stated | not stated | PROVED | docs/stages/797_SeededClaim.md | FILE-NOT-STATED |
| 798 | formal/ExpectedFloor.lean | ExpectedFloor.exp_floor | H3 | not stated | not stated | PROVED | docs/stages/798_ExpectedFloor.md | FILE-NOT-STATED |
| 799 | formal/LaterClaims.lean | LaterClaims.gpath_cont | H3 | not stated | not stated | PARTIAL | docs/stages/799_LaterClaims.md | FILE-NOT-STATED |
| 800 | formal/LaterAssembly.lean | LaterAssembly.pay_contOn | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 800 | formal/LaterClose.lean | LaterClose.menu_const | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 800 | formal/LaterJoint.lean | LaterJoint.gnext_eq | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 800 | formal/ReducedBox.lean | ReducedBox.eq_mem_box | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 800 | formal/ReducedContinuity.lean | ReducedContinuity.slack_iff | H3 | not stated | not stated | PROVED | docs/stages/800_ReducedContinuity.md | FILE-NOT-STATED |
| 800 | formal/ReducedGraph.lean | ReducedGraph.red_continuous | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 800 | formal/ReducedJoint.lean | ReducedJoint.ubox | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| 801 | formal/SustainablePayout.lean | SustainablePayout.fund_fixed | H3 | not stated | not stated | PROVED | docs/stages/801_SustainablePayout.md | FILE-NOT-STATED |
| 802 | formal/FairShares.lean | FairShares.pass_through | H3 | not stated | not stated | PROVED | docs/stages/802_FairShares.md | FILE-NOT-STATED |
| 803 | formal/TrancheContract.lean | TrancheContract.path_between | H3 | not stated | not stated | PROVED | docs/stages/803_TrancheContract.md | FILE-NOT-STATED |
| 804 | formal/DerivedReliability.lean | DerivedReliability.exp_floor_net | H3 | not stated | not stated | PROVED | docs/stages/804_DerivedReliability.md | FILE-NOT-STATED |
| 805 | formal/ClaimsIncentive.lean | ClaimsIncentive.ic_iff | H3 | not stated | not stated | PROVED | docs/stages/805_ClaimsIncentive.md | FILE-NOT-STATED |
| 806 | formal/ConstitutionEquilibrium.lean | ConstitutionEquilibrium.pay_add_cap | H3 | not stated | not stated | PROVED | docs/stages/806_ConstitutionEquilibrium.md | FILE-NOT-STATED |
| 807 | formal/ShockIncidence.lean | ShockIncidence.debt_split | H3 | not stated | not stated | PROVED | docs/stages/807_ShockIncidence.md | FILE-NOT-STATED |
| 808 | formal/RiskTransfer.lean | RiskTransfer.low_states | H3 | not stated | not stated | PROVED | docs/stages/808_RiskTransfer.md | FILE-NOT-STATED |
| 809 | formal/DebtCascade.lean | DebtCascade.contagion_iff | H3 | not stated | not stated | PROVED | docs/stages/809_DebtCascade.md | FILE-NOT-STATED |
| 810 | formal/CurrencyMismatch.lean | CurrencyMismatch.fx_default_iff | H3 | not stated | not stated | PROVED | docs/stages/810_CurrencyMismatch.md | FILE-NOT-STATED |
| 811 | formal/ObsolescenceGap.lean | ObsolescenceGap.gap_never | H3 | not stated | not stated | PROVED | docs/stages/811_ObsolescenceGap.md | FILE-NOT-STATED |
| 812 | formal/ObsolescenceReserve.lean | ObsolescenceReserve.own_mono | H3 | not stated | not stated | PROVED | docs/stages/812_ObsolescenceReserve.md | FILE-NOT-STATED |
| 813 | formal/NetFX.lean | NetFX.nfx_own_eq | H3 | not stated | not stated | PROVED | docs/stages/813_NetFX.md | FILE-NOT-STATED |
| 814 | formal/ImportedCapital.lean | ImportedCapital.surplus_anti | H3 | not stated | not stated | PROVED | docs/stages/814_ImportedCapital.md | FILE-NOT-STATED |
| 815 | formal/EnergyAllocation.lean | EnergyAllocation.q_le | H3 | not stated | not stated | PROVED | docs/stages/815_EnergyAllocation.md | FILE-NOT-STATED |
| 816 | formal/AllocationVote.lean | AllocationVote.same_ranking | H3 | not stated | not stated | PROVED | docs/stages/816_AllocationVote.md | FILE-NOT-STATED |
| 817 | formal/EnergyFundEquilibrium.lean | EnergyFundEquilibrium.fund_equilibrium | H3 | not stated | not stated | PROVED | docs/stages/817_EnergyFundEquilibrium.md | FILE-NOT-STATED |
| 818 | formal/LossReserve.lean | LossReserve.retained | H3 | not stated | not stated | PROVED | docs/stages/818_LossReserve.md | FILE-NOT-STATED |
| 819 | formal/ChosenContributions.lean | ChosenContributions.tstar_mem | H3 | not stated | not stated | PROVED | docs/stages/819_ChosenContributions.md | FILE-NOT-STATED |
| 820 | formal/TrancheFromProduction.lean | TrancheFromProduction.profit_max | H3 | not stated | not stated | PROVED | docs/stages/820_TrancheFromProduction.md | FILE-NOT-STATED |
| 821 | formal/EvidenceMechanism.lean | EvidenceMechanism.rates | H3 | not stated | not stated | PROVED | docs/stages/821_EvidenceMechanism.md | FILE-NOT-STATED |
| 822 | formal/WelfareObjective.lean | WelfareObjective.utility_mono | H3 | not stated | not stated | PROVED | docs/stages/822_WelfareObjective.md | FILE-NOT-STATED |
| 823 | formal/ProductiveConstitution.lean | ProductiveConstitution.consistent_E | H3 | not stated | not stated | PROVED | docs/stages/823_ProductiveConstitution.md | FILE-NOT-STATED |
| 824 | formal/GeneralEvidence.lean | GeneralEvidence.ic_on | H3 | not stated | not stated | PROVED | docs/stages/824_GeneralEvidence.md | FILE-NOT-STATED |
| 825 | formal/UnanimousTranche.lean | UnanimousTranche.dmin_le | H3 | not stated | not stated | PROVED | docs/stages/825_UnanimousTranche.md | FILE-NOT-STATED |
| 826 | formal/RepeatedShocks.lean | RepeatedShocks.d_nonneg | H3 | not stated | not stated | PROVED | docs/stages/826_RepeatedShocks.md | FILE-NOT-STATED |
| 827 | formal/IncomeFixedPoint.lean | IncomeFixedPoint.ts_mem | H3 | not stated | not stated | PROVED | docs/stages/827_IncomeFixedPoint.md | FILE-NOT-STATED |
| 828 | formal/EnergyFundFeasible.lean | feasible_witness_composition | H1 | not stated | not stated | PROVED | docs/stages/828_EnergyFundFeasible.md | FILE-NOT-STATED |
| 829 | formal/ReserveChoice.lean | ReserveChoice.d_const | H3 | not stated | not stated | PROVED | docs/stages/829_ReserveChoice.md | FILE-NOT-STATED |
| 830 | formal/JointConstitution.lean | JointConstitution.joint_constitution | H3 | not stated | not stated | PROVED | docs/stages/830_JointConstitution.md | FILE-NOT-STATED |
| 831 | formal/EnergyConstitution.lean | EnergyConstitution.energy_constitution | H3 | not stated | not stated | PROVED | docs/stages/831_EnergyConstitution.md | FILE-NOT-STATED |
| 832 | formal/UnifiedConstitution.lean | UnifiedConstitution.unified_constitution | H3 | not stated | not stated | PROVED | docs/stages/832_UnifiedConstitution.md | FILE-NOT-STATED |
| 833 | formal/ConstitutionUnique.lean | ConstitutionUnique.return_unique | H3 | not stated | not stated | PROVED | docs/stages/833_ConstitutionUnique.md | FILE-NOT-STATED |
| 834 | formal/MultiFund.lean | MultiFund.w_sub_tot | H3 | not stated | not stated | PROVED | docs/stages/834_MultiFund.md | FILE-NOT-STATED |
| 835 | formal/ConstitutionTransition.lean | ConstitutionTransition.d_le_sum | H3 | not stated | not stated | PROVED | docs/stages/835_ConstitutionTransition.md | FILE-NOT-STATED |
| 836 | formal/StepMultiState.lean | StepMultiState.V_eq | H3 | not stated | not stated | PROVED | docs/stages/836_StepMultiState.md | FILE-NOT-STATED |
| 837 | formal/ForwardUnique.lean | ForwardUnique.fixed_unique_concave | H3 | not stated | not stated | PROVED | docs/stages/837_ForwardUnique.md | FILE-NOT-STATED |
| 838 | formal/RegimeChange.lean | RegimeChange.own_survives | H3 | not stated | not stated | PROVED | docs/stages/838_RegimeChange.md | FILE-NOT-STATED |
| 839 | formal/DynamicEconomy.lean | DynamicEconomy.val_single | H3 | not stated | not stated | PROVED | docs/stages/839_DynamicEconomy.md | FILE-NOT-STATED |
| 840 | formal/SequentialEconomy.lean | SequentialEconomy.joint_gnd | H3 | not stated | not stated | PROVED | docs/stages/840_SequentialEconomy.md | FILE-NOT-STATED |
| 841 | formal/ProductiveOwnershipGE.lean | ProductiveOwnershipGE.pay_sub_call | H3 | not stated | not stated | PARTIAL | docs/stages/841_ProductiveOwnershipGE.md | FILE-NOT-STATED |
| 842 | formal/GrossSubstitutes.lean | GrossSubstitutes.unique_of_grossSub | H3 | not stated | not stated | PARTIAL | docs/stages/842_GrossSubstitutes.md | FILE-NOT-STATED |
| 843 | formal/InfiniteSequential.lean | InfiniteSequential.summable_disc | H3 | not stated | not stated | PROVED | docs/stages/843_InfiniteSequential.md | FILE-NOT-STATED |
| 844 | formal/MoneyFX.lean | MoneyFX.no_hold | H3 | PARTIAL | not stated | PARTIAL | docs/stages/844_MoneyFX.md | OK |
| 845 | formal/MultiFundUnique.lean | MultiFundUnique.inv_diff | H3 | not stated | not stated | PROVED | docs/stages/845_MultiFundUnique.md | FILE-NOT-STATED |
| 846 | formal/IntegratedOwnershipEconomy.lean | IntegratedOwnershipEconomy.OwnershipEconomy.integrated_bounded | H3 | not stated | not stated | PROVED | docs/stages/846_IntegratedOwnershipEconomy.md | FILE-NOT-STATED |
| 847 | formal/DynamicIntegratedEconomy.lean | DynamicIntegratedEconomy.spread_finset | H3 | not stated | not stated | PROVED | docs/stages/847_DynamicIntegratedEconomy.md | FILE-NOT-STATED |
| 848 | formal/IntegratedMonetaryFX.lean | IntegratedMonetaryFX.foreign_receipt_on_finset | H3 | PARTIAL | not stated | PARTIAL | docs/stages/848_IntegratedMonetaryFX.md | OK |
| 849 | formal/ConcaveSMDImpossibility.lean | ConcaveSMDImpossibility.concave_multiplier | H3 | not stated | not stated | NEGATIVE | docs/stages/849_ConcaveSMDImpossibility.md | FILE-NOT-STATED |
| 850 | formal/LogShockUnboundedR.lean | LogShockUnboundedR.HS_R | H3 | not stated | not stated | PROVED | docs/stages/850_LogShockUnboundedR.md | FILE-NOT-STATED |
| 851 | formal/UniquenessBoundaries.lean | UniquenessBoundaries.multi_state_bound_sharp | H3 | not stated | not stated | PROVED | docs/stages/851_UniquenessBoundaries.md | FILE-NOT-STATED |
| 852 | formal/OwnershipLiquidityEfficiency.lean | OwnershipLiquidityEfficiency.liquid_bounded | H3 | PARTIAL | not stated | PARTIAL | docs/stages/852_OwnershipLiquidityEfficiency.md | OK |
| 853 | formal/RiskSharingContracts.lean | RiskSharingContracts.no_unbacked_safe_payoff_above_min | H3 | not stated | not stated | PROVED | docs/stages/853_RiskSharingContracts.md | FILE-NOT-STATED |
| 854 | formal/EndogenousEntryScale.lean | EndogenousEntryScale.scaleTech_compact | H3 | not stated | not stated | PROVED | docs/stages/854_EndogenousEntryScale.md | FILE-NOT-STATED |
| 855 | formal/AdversarialEvidenceGE.lean | AdversarialEvidenceGE.derived_audit_curves_valid | H3 | not stated | not stated | PROVED | docs/stages/855_AdversarialEvidenceGE.md | FILE-NOT-STATED |
| 856 | formal/PriceOfTimeAndRiba.lean | PriceOfTimeAndRiba.no_riba_contract_in_equilibrium | H3 | PARTIAL | not stated | PARTIAL | docs/stages/856_PriceOfTimeAndRiba.md | OK |
| 857 | formal/DrezeScaleInvariance.lean | DrezeScaleInvariance.stage846_not_rescale_invariant | H3 | PARTIAL | not stated | PARTIAL | docs/stages/857_DrezeScaleInvariance.md | OK |
| 858 | formal/RadiiPolynomialCertifiedGE.lean | RadiiPolynomialCertifiedGE.radiiPolynomial_existsUnique_fixedPoint | H3 | not stated | not stated | PROVED | docs/stages/858_RadiiPolynomialCertifiedGE.md | FILE-NOT-STATED |
| 859 | formal/MonotoneBoxConvergence.lean | MonotoneBoxConvergence.BoydWongCore.IsBoydWongGauge.existsUnique_fixedPoint | H3 | not stated | not stated | PARTIAL | docs/stages/859_MonotoneBoxConvergence.md | FILE-NOT-STATED |
| 860 | formal/SupermodularFundCompetition.lean | SupermodularFundCompetition.IsBestResponseOn.inf_mem_and_sup_mem | H3 | not stated | not stated | PROVED | docs/stages/860_SupermodularFundCompetition.md | FILE-NOT-STATED |
| 861 | formal/AverageRewardReserveControl.lean | AverageRewardReserveControl.SpanCore.spanSeminorm_relBellmanOp_sub_le | H3 | not stated | not stated | PROVED | docs/stages/861_AverageRewardReserveControl.md | FILE-NOT-STATED |
| 862 | formal/ConvexOrderRiskSharing.lean | ConvexOrderRiskSharing.IsConvexOrderLe.integral_id_eq | H3 | not stated | not stated | PROVED | docs/stages/862_ConvexOrderRiskSharing.md | FILE-NOT-STATED |
| 863 | formal/OwnershipFundCore.lean | OwnershipFundCore.nonempty_coreSet_of_isSupermodularGame | H3 | not stated | not stated | PROVED | docs/stages/863_OwnershipFundCore.md | FILE-NOT-STATED |
| 864 | formal/StrategyProofAllocationVCG.lean | StrategyProofAllocationVCG.VCGCore.ReverseProcurementVCG.procurement_informationRent_nonneg | H3 | not stated | not stated | PROVED | docs/stages/864_StrategyProofAllocationVCG.md | FILE-NOT-STATED |
| 865 | formal/AlphaFairOwnershipDistribution.lean | AlphaFairOwnershipDistribution.AlphaFairCore.isMaxOn_alphaFairnessObj_iff_pos_and_forall_sum_le | H3 | not stated | not stated | PROVED | docs/stages/865_AlphaFairOwnershipDistribution.md | FILE-NOT-STATED |
| 866 | formal/OwnershipAMMAndConsensus.lean | OwnershipAMMAndConsensus.AMMCore.ConstantFunctionMarketMaker.buyRateAt_succ_eq_sellRateAt | H3 | not stated | not stated | PROVED | docs/stages/866_OwnershipAMMAndConsensus.md | FILE-NOT-STATED |
| 867 | formal/SeveralFundSharpness.lean | SeveralFundSharpness.tau_sum_sub_pos | H3 | not stated | not stated | PROVED | docs/stages/867_SeveralFundSharpness.md | FILE-NOT-STATED |
| 868 | formal/LogPlusOverlapBoundary.lean | LogPlusOverlapBoundary.gRamp_bonus | H3 | not stated | not stated | NEGATIVE | docs/stages/868_LogPlusOverlapBoundary.md | FILE-NOT-STATED |
| 869 | formal/PerfectForesightOwnershipPath.lean | PerfectForesightOwnershipPath.PFHorizonEconomy.pf_bounded | H3 | not stated | not stated | PROVED | docs/stages/869_PerfectForesightOwnershipPath.md | FILE-NOT-STATED |
| 870 | formal/CESGrossSubstitutesBoundary.lean | CESGrossSubstitutesBoundary.cesDemand_optimal | H3 | not stated | not stated | PROVED | docs/stages/870_CESGrossSubstitutesBoundary.md | FILE-NOT-STATED |
| 872 | formal/ProducedCapitalPath.lean | ProducedCapitalPath.PFHorizonEconomy.produced_capital_equilibrium_exists | H3 | not stated | not stated | PROVED | docs/stages/872_ProducedCapitalPath.md | FILE-NOT-STATED |
| 873 | formal/FundedProducedPath.lean | FundedProducedPath.fund_budget | H3 | not stated | not stated | PROVED | docs/stages/873_FundedProducedPath.md | FILE-NOT-STATED |
| 874 | formal/ClosedProducedPath.lean | ClosedProducedPath.PFClosedEconomy.perturb_budRHS | H3 | not stated | not stated | PROVED | docs/stages/874_ClosedProducedPath.md | FILE-NOT-STATED |
| 875 | formal/HawkinsSimon.lean | HawkinsSimon.productive_witness_composition | H3 | not stated | not stated | PROVED | docs/stages/875_HawkinsSimon.md | FILE-NOT-STATED |
| 876 | formal/SelfReproduction.lean | SelfReproduction.reproduction_witness_composition | H3 | not stated | not stated | PROVED | docs/stages/876_SelfReproduction.md | FILE-NOT-STATED |
| 877 | formal/ReproducibleFundedEconomy.lean | ReproducibleFundedEconomy.fund_wealth | H3 | not stated | not stated | PARTIAL | docs/stages/877_ReproducibleFundedEconomy.md | FILE-NOT-STATED |
| 878 | formal/StationaryOwnershipEquilibrium.lean | StationaryOwnershipEquilibrium.value_identity | H3 | not stated | not stated | PROVED | docs/stages/878_StationaryOwnershipEquilibrium.md | FILE-NOT-STATED |
| 879 | formal/BalancedGrowth.lean | BalancedGrowth.balanced_path_iff | H3 | not stated | not stated | PROVED | docs/stages/879_BalancedGrowth.md | FILE-NOT-STATED |
| 880 | formal/GrowingFundedEquilibrium.lean | GrowingFundedEquilibrium.mulVec_scale | H3 | not stated | not stated | PROVED | docs/stages/880_GrowingFundedEquilibrium.md | FILE-NOT-STATED |
| 881 | formal/ReciprocalOwnership.lean | ReciprocalOwnership.issue_dev | H3 | not stated | not stated | PROVED | docs/stages/881_ReciprocalOwnership.md | FILE-NOT-STATED |
| 882 | formal/VotedOwnership.lean | VotedOwnership.issue_simplex | H3 | not stated | not stated | PROVED | docs/stages/882_VotedOwnership.md | FILE-NOT-STATED |
| 883 | formal/ForwardVoting.lean | ForwardVoting.votedRule_le_one | H3 | not stated | not stated | PROVED | docs/stages/883_ForwardVoting.md | FILE-NOT-STATED |
| 884 | formal/VotedPricedIssuance.lean | PricedVote.price_clears | H3 | not stated | not stated | PROVED | docs/stages/884_VotedPricedIssuance.md | FILE-NOT-STATED |
| 885 | formal/GrantSaving.lean | GrantSaving.grant_total_wealth | H3 | not stated | not stated | PARTIAL | docs/stages/885_GrantSaving.md | FILE-NOT-STATED |
| 886 | formal/HorizonConvergence.lean | HorizonConvergence.denom_pos | H3 | not stated | not stated | PARTIAL | docs/stages/886_HorizonConvergence.md | FILE-NOT-STATED |
| 887 | formal/NoArbitrageIssue.lean | NoArbitrageIssue.no_arbitrage_witness_composition | H3 | not stated | not stated | PROVED | docs/stages/887_NoArbitrageIssue.md | FILE-NOT-STATED |
| 888 | formal/TwoHouseholdJoint.lean | TwoHouseholdJoint.jointStep_two | H3 | not stated | not stated | PROVED | docs/stages/888_TwoHouseholdJoint.md | FILE-NOT-STATED |
| 889 | formal/HorizonGap.lean | HorizonGap.beta_lt_one | H3 | not stated | not stated | PARTIAL | docs/stages/889_HorizonGap.md | FILE-NOT-STATED |
| 890 | formal/SincereVoting.lean | SincereVoting.rule_frozen | H3 | not stated | not stated | PROVED | docs/stages/890_SincereVoting.md | FILE-NOT-STATED |
| 891 | formal/ShareWeightedVoting.lean | ShareWeightedVoting.above_shrinks | H3 | not stated | not stated | PROVED | docs/stages/891_ShareWeightedVoting.md | FILE-NOT-STATED |
| 892 | formal/TwoHouseholdRate.lean | TwoHouseholdRate.rate_witness_composition | H3 | not stated | not stated | PROVED | docs/stages/892_TwoHouseholdRate.md | FILE-NOT-STATED |
| 893 | formal/EqualPatienceN.lean | EqualPatienceN.equal_patience_witness_composition | H3 | not stated | not stated | PROVED | docs/stages/893_EqualPatienceN.md | FILE-NOT-STATED |
| 894 | formal/CashLimitedIssue.lean | CashLimitedIssue.cash_witness_composition | H3 | not stated | not stated | PROVED | docs/stages/894_CashLimitedIssue.md | FILE-NOT-STATED |
| 895 | formal/ZeroSumShortfall.lean | ZeroSumShortfall.transfer_witness_composition | H3 | not stated | not stated | PROVED | docs/stages/895_ZeroSumShortfall.md | FILE-NOT-STATED |
| 896 | formal/CashShareBidders.lean | CashShareBidders.bidder_witness_composition | H3 | not stated | not stated | PROVED | docs/stages/896_CashShareBidders.md | FILE-NOT-STATED |
| 897 | formal/RankPreservation.lean | RankPreservation.rank_witness_composition | H3 | not stated | not stated | PROVED | docs/stages/897_RankPreservation.md | FILE-NOT-STATED |
| 898 | formal/VaryingIssueConvergence.lean | VaryingIssueConvergence.varying_witness_composition | H3 | not stated | not stated | PROVED | docs/stages/898_VaryingIssueConvergence.md | FILE-NOT-STATED |
| 899 | formal/CashTransferFormula.lean | CashTransferFormula.transfer_witness_composition | H3 | not stated | not stated | PROVED | docs/stages/899_CashTransferFormula.md | FILE-NOT-STATED |
| 900 | formal/CreditClosesGap.lean | CreditClosesGap.credit_closes | H3 | not stated | not stated | PROVED | docs/stages/900_CreditClosesGap.md | FILE-NOT-STATED |
| 901 | formal/RankStrict.lean | RankStrict.issue_strictMono | H3 | not stated | not stated | PROVED | docs/stages/901_RankStrict.md | FILE-NOT-STATED |
| 902 | formal/HorizonGapLimit.lean | HorizonGapLimit.holding_gap_tendsto | H3 | not stated | not stated | PARTIAL | docs/stages/902_HorizonGapLimit.md | FILE-NOT-STATED |
| 903 | formal/NoGrantConcentration.lean | NoGrantConcentration.jointStep_noGrant | H3 | not stated | not stated | NEGATIVE | docs/stages/903_NoGrantConcentration.md | FILE-NOT-STATED |
| 904 | formal/GrantKeepsEveryone.lean | GrantKeepsEveryone.floor_pos | H3 | not stated | not stated | PROVED | docs/stages/904_GrantKeepsEveryone.md | FILE-NOT-STATED |
| 905 | formal/VaryingJoint.lean | VaryingJoint.jointPathV_simplex | H3 | not stated | not stated | PROVED | docs/stages/905_VaryingJoint.md | FILE-NOT-STATED |
| 906 | formal/RankVarying.lean | RankVarying.jointPathV_rank | H3 | not stated | not stated | PROVED | docs/stages/906_RankVarying.md | FILE-NOT-STATED |
| 907 | formal/ConstrainedEuler.lean | ConstrainedEuler.telescope | H3 | not stated | not stated | PROVED | docs/stages/907_ConstrainedEuler.md | FILE-NOT-STATED |
| 908 | formal/StationaryHolder.lean | StationaryHolder.holder_cons | H3 | not stated | not stated | PARTIAL | docs/stages/908_StationaryHolder.md | FILE-NOT-STATED |
| 909 | formal/ConstrainedShares.lean | ConstrainedShares.pathK_succ | H3 | not stated | not stated | PROVED | docs/stages/909_ConstrainedShares.md | FILE-NOT-STATED |
| 910 | formal/ConstrainedJointState.lean | ConstrainedJointState.constrained_joint_state | H3 | not stated | not stated | PARTIAL | docs/stages/910_ConstrainedJointState.md | FILE-NOT-STATED |
| 911 | formal/StationaryUniqueN.lean | StationaryUniqueN.fixed_eq | H3 | not stated | not stated | PROVED | docs/stages/911_StationaryUniqueN.md | FILE-NOT-STATED |
| 912 | formal/RestingEquality.lean | RestingEquality.equal_simplex | H3 | not stated | not stated | PROVED | docs/stages/912_RestingEquality.md | FILE-NOT-STATED |
| 913 | formal/GrowingGrantHandToMouth.lean | GrowingGrantHandToMouth.grant_pos | H3 | not stated | not stated | PROVED | docs/stages/913_GrowingGrantHandToMouth.md | FILE-NOT-STATED |
| 914 | formal/ConstrainedWelfare.lean | ConstrainedWelfare.const_value | H3 | not stated | not stated | PROVED | docs/stages/914_ConstrainedWelfare.md | FILE-NOT-STATED |
| 915 | formal/SpendDownOne.lean | SpendDownOne.plan_cons_zero | H3 | not stated | not stated | PARTIAL | docs/stages/915_SpendDownOne.md | FILE-NOT-STATED |
| 916 | formal/ModifiedGoldenRule.lean | ModifiedGoldenRule.kstar_pos | H3 | not stated | not stated | PROVED | docs/stages/916_ModifiedGoldenRule.md | FILE-NOT-STATED |
| 917 | formal/ProductionHolder.lean | ProductionHolder.rstar_patient | H3 | not stated | not stated | PROVED | docs/stages/917_ProductionHolder.md | FILE-NOT-STATED |
| 918 | formal/ConstraintLowersShares.lean | ConstraintLowersShares.unconstrained_above_floor | H3 | not stated | not stated | PROVED | docs/stages/918_ConstraintLowersShares.md | FILE-NOT-STATED |
| 919 | formal/TopTieSplit.lean | TopTieSplit.tie_stationary | H3 | not stated | not stated | NEGATIVE | docs/stages/919_TopTieSplit.md | FILE-NOT-STATED |
| 920 | formal/SpendDownGeometric.lean | SpendDownGeometric.budget | H3 | not stated | not stated | PARTIAL | docs/stages/920_SpendDownGeometric.md | FILE-NOT-STATED |
| 921 | formal/WageGrant.lean | WageGrant.euler_exhaust | H3 | not stated | not stated | PROVED | docs/stages/921_WageGrant.md | FILE-NOT-STATED |
| 922 | formal/DepreciationGolden.lean | DepreciationGolden.D_pos | H3 | not stated | not stated | PROVED | docs/stages/922_DepreciationGolden.md | FILE-NOT-STATED |
| 923 | formal/DepreciationWage.lean | DepreciationWage.resources_d | H3 | not stated | not stated | PROVED | docs/stages/923_DepreciationWage.md | FILE-NOT-STATED |
| 924 | formal/OnlyTopHolds.lean | OnlyTopHolds.impatient_saves_nothing | H3 | not stated | not stated | NEGATIVE | docs/stages/924_OnlyTopHolds.md | FILE-NOT-STATED |
| 925 | formal/UnequalLabour.lean | UnequalLabour.unequal_stationary | H3 | not stated | not stated | PROVED | docs/stages/925_UnequalLabour.md | FILE-NOT-STATED |
| 926 | formal/SpendDownOneExists.lean | SpendDownOneExists.first_cons | H3 | not stated | not stated | PROVED | docs/stages/926_SpendDownOneExists.md | FILE-NOT-STATED |
| 927 | formal/ClosedLoop.lean | ClosedLoop.closed_loop | H3 | not stated | not stated | PROVED | docs/stages/927_ClosedLoop.md | FILE-NOT-STATED |
| 928 | formal/FactorShares.lean | FactorShares.capital_income | H3 | not stated | not stated | PROVED | docs/stages/928_FactorShares.md | FILE-NOT-STATED |
| 929 | formal/LabourIssuance.lean | LabourIssuance.issueL_simplex | H3 | not stated | not stated | PROVED | docs/stages/929_LabourIssuance.md | FILE-NOT-STATED |
| 930 | formal/TieContinuum.lean | TieContinuum.issue_pos | H3 | not stated | not stated | NEGATIVE | docs/stages/930_TieContinuum.md | FILE-NOT-STATED |
| 931 | formal/LargeEconomy.lean | LargeEconomy.holder_share_falls | H3 | not stated | not stated | PROVED | docs/stages/931_LargeEconomy.md | FILE-NOT-STATED |
| 932 | formal/PatienceSpillover.lean | PatienceSpillover.kstar_mono | H3 | not stated | not stated | PROVED | docs/stages/932_PatienceSpillover.md | FILE-NOT-STATED |
| 933 | formal/IssuanceLevers.lean | floor_levers_witness | H1 | not stated | not stated | PROVED | docs/stages/933_IssuanceLevers.md | FILE-NOT-STATED |
| 934 | formal/LabourAlignment.lean | LabourAlignment.floor_is_income_share | H3 | not stated | not stated | PROVED | docs/stages/934_LabourAlignment.md | FILE-NOT-STATED |
| 935 | formal/TFPSpillover.lean | TFPSpillover.kstar_mono_A | H3 | not stated | not stated | PROVED | docs/stages/935_TFPSpillover.md | FILE-NOT-STATED |
| 936 | formal/CapitalOutput.lean | CapitalOutput.kstar_pow | H3 | not stated | not stated | PROVED | docs/stages/936_CapitalOutput.md | FILE-NOT-STATED |
| 937 | formal/DynamicEfficiency.lean | DynamicEfficiency.net_return | H3 | not stated | not stated | PROVED | docs/stages/937_DynamicEfficiency.md | FILE-NOT-STATED |
| 938 | formal/SavingRate.lean | SavingRate.consumption_share | H3 | not stated | not stated | PROVED | docs/stages/938_SavingRate.md | FILE-NOT-STATED |
| 939 | formal/TieEqualStep.lean | TieEqualStep.kS_out | H3 | not stated | not stated | PROVED | docs/stages/939_TieEqualStep.md | FILE-NOT-STATED |
| 940 | formal/TieConvergence.lean | TieConvergence.mass_pos | H3 | not stated | not stated | PROVED | docs/stages/940_TieConvergence.md | FILE-NOT-STATED |
| 941 | formal/TieLimitShares.lean | TieLimitShares.share_identity | H3 | not stated | not stated | PROVED | docs/stages/941_TieLimitShares.md | FILE-NOT-STATED |
| 942 | formal/TieNoMixing.lean | TieNoMixing.gap_frozen | H3 | not stated | not stated | NEGATIVE | docs/stages/942_TieNoMixing.md | FILE-NOT-STATED |
| 943 | formal/PathResources.lean | PathResources.income_total | H3 | not stated | not stated | PROVED | docs/stages/943_PathResources.md | FILE-NOT-STATED |
| 944 | formal/ClosedLoopLabour.lean | ClosedLoopLabour.resources_labour | H3 | not stated | not stated | PROVED | docs/stages/944_ClosedLoopLabour.md | FILE-NOT-STATED |
| 945 | formal/TransitionPath.lean | TransitionPath.path_pos | H3 | not stated | not stated | PARTIAL | docs/stages/945_TransitionPath.md | FILE-NOT-STATED |
| 946 | formal/TransitionEuler.lean | TransitionEuler.resources | H3 | not stated | not stated | PROVED | docs/stages/946_TransitionEuler.md | FILE-NOT-STATED |
| 947 | formal/TransitionOptimal.lean | TransitionOptimal.rpow_concave | H3 | not stated | not stated | PROVED | docs/stages/947_TransitionOptimal.md | FILE-NOT-STATED |
| 948 | formal/TransitionValue.lean | TransitionValue.log_cons | H3 | not stated | not stated | PROVED | docs/stages/948_TransitionValue.md | FILE-NOT-STATED |
| 949 | formal/TransitionWages.lean | TransitionWages.rgross_one | H3 | not stated | not stated | PROVED | docs/stages/949_TransitionWages.md | FILE-NOT-STATED |
| 950 | formal/TransitionWorkersSave.lean | TransitionWorkersSave.mpk_large | H3 | not stated | not stated | NEGATIVE | docs/stages/950_TransitionWorkersSave.md | FILE-NOT-STATED |
| 951 | formal/SolowStep.lean | SolowStep.kss_pos | H3 | not stated | not stated | PROVED | docs/stages/951_SolowStep.md | FILE-NOT-STATED |
| 952 | formal/SolowConverge.lean | SolowConverge.up | H3 | not stated | not stated | PROVED | docs/stages/952_SolowConverge.md | FILE-NOT-STATED |
| 953 | formal/LabourChoice.lean | LabourChoice.log_diff_le | H3 | not stated | not stated | PROVED | docs/stages/953_LabourChoice.md | FILE-NOT-STATED |
| 954 | formal/LabourIncomeEffect.lean | LabourIncomeEffect.corner | H3 | not stated | not stated | PROVED | docs/stages/954_LabourIncomeEffect.md | FILE-NOT-STATED |
| 955 | formal/UnequalSaveClosed.lean | UnequalSaveClosed.pos_mass | H3 | not stated | not stated | PROVED | docs/stages/955_UnequalSaveClosed.md | FILE-NOT-STATED |
| 956 | formal/UnequalSaveTakeover.lean | UnequalSaveTakeover.bound | H3 | not stated | not stated | PROVED | docs/stages/956_UnequalSaveTakeover.md | FILE-NOT-STATED |
| 957 | formal/WorkersInelastic.lean | WorkersInelastic.wage_free | H3 | not stated | not stated | PROVED | docs/stages/957_WorkersInelastic.md | FILE-NOT-STATED |
| 958 | formal/HolderLabour.lean | HolderLabour.holder_income_pos | H3 | not stated | not stated | PROVED | docs/stages/958_HolderLabour.md | FILE-NOT-STATED |
| 959 | formal/SolowBridge.lean | SolowBridge.step_eq | H3 | not stated | not stated | PROVED | docs/stages/959_SolowBridge.md | FILE-NOT-STATED |
| 960 | formal/SolowGoldenSaving.lean | SolowGoldenSaving.log_cons | H3 | not stated | not stated | PROVED | docs/stages/960_SolowGoldenSaving.md | FILE-NOT-STATED |
| 961 | formal/TwoSaverSplit.lean | TwoSaverSplit.step_fin2 | H3 | not stated | not stated | PROVED | docs/stages/961_TwoSaverSplit.md | FILE-NOT-STATED |
| 962 | formal/TwoSaverUnique.lean | TwoSaverUnique.fixed_poly | H3 | not stated | not stated | PROVED | docs/stages/962_TwoSaverUnique.md | FILE-NOT-STATED |
| 963 | formal/TwoSaverMonotone.lean | TwoSaverMonotone.D_pos | H3 | not stated | not stated | PROVED | docs/stages/963_TwoSaverMonotone.md | FILE-NOT-STATED |
| 964 | formal/TwoSaverConverge.lean | TwoSaverConverge.limit_fixed | H3 | not stated | not stated | PROVED | docs/stages/964_TwoSaverConverge.md | FILE-NOT-STATED |
| 965 | formal/HolderFixedPoint.lean | HolderFixedPoint.den_pos | H3 | not stated | not stated | PROVED | docs/stages/965_HolderFixedPoint.md | FILE-NOT-STATED |
| 966 | formal/LabourCapitalCRS.lean | LabourCapitalCRS.scale | H3 | not stated | not stated | PROVED | docs/stages/966_LabourCapitalCRS.md | FILE-NOT-STATED |
| 967 | formal/ManySaverReduce.lean | ManySaverReduce.cc_pos | H3 | not stated | not stated | PROVED | docs/stages/967_ManySaverReduce.md | FILE-NOT-STATED |
| 968 | formal/ManySaverExist.lean | ManySaverExist.den_mono | H3 | not stated | not stated | PROVED | docs/stages/968_ManySaverExist.md | FILE-NOT-STATED |
| 969 | formal/ManySaverUnique.lean | ManySaverUnique.F_anti | H3 | not stated | not stated | PROVED | docs/stages/969_ManySaverUnique.md | FILE-NOT-STATED |
| 970 | formal/ManySaverOrder.lean | ManySaverOrder.order | H3 | not stated | not stated | PROVED | docs/stages/970_ManySaverOrder.md | FILE-NOT-STATED |
| 971 | formal/ManySaverUnequal.lean | ManySaverUnequal.uniform | H3 | not stated | not stated | PROVED | docs/stages/971_ManySaverUnequal.md | FILE-NOT-STATED |
| 972 | formal/CommonSavingShock.lean | CommonSavingShock.saveStep_scale | H3 | not stated | not stated | PROVED | docs/stages/972_CommonSavingShock.md | FILE-NOT-STATED |
| 973 | formal/ManySaverBounds.lean | ManySaverBounds.ceiling | H3 | not stated | not stated | PROVED | docs/stages/973_ManySaverBounds.md | FILE-NOT-STATED |
| 974 | formal/HolderHoursResponse.lean | HolderHoursResponse.hours_formula | H3 | not stated | not stated | PROVED | docs/stages/974_HolderHoursResponse.md | FILE-NOT-STATED |
| 975 | formal/JointResources.lean | JointResources.resources | H3 | not stated | not stated | PROVED | docs/stages/975_JointResources.md | FILE-NOT-STATED |
| 976 | formal/HolderIdleThreshold.lean | HolderIdleThreshold.ratio | H3 | not stated | not stated | PROVED | docs/stages/976_HolderIdleThreshold.md | FILE-NOT-STATED |
| 977 | formal/JointUnique.lean | JointUnique.unique | H3 | not stated | not stated | PROVED | docs/stages/977_JointUnique.md | FILE-NOT-STATED |
| 978 | formal/JointHolderHours.lean | JointHolderHours.hours_nonneg_iff | H3 | not stated | not stated | PROVED | docs/stages/978_JointHolderHours.md | FILE-NOT-STATED |
| 979 | formal/RamseyConcave.lean | RamseyConcave.fK_concave | H3 | not stated | not stated | PROVED | docs/stages/979_RamseyConcave.md | FILE-NOT-STATED |
| 980 | formal/RamseySufficient.lean | RamseySufficient.gain_bound | H3 | not stated | not stated | PROVED | docs/stages/980_RamseySufficient.md | FILE-NOT-STATED |
| 981 | formal/RamseyStationary.lean | RamseyStationary.cstar_pos | H3 | not stated | not stated | PROVED | docs/stages/981_RamseyStationary.md | FILE-NOT-STATED |
| 982 | formal/GoldenCompare.lean | GoldenCompare.kgold_pos | H3 | not stated | not stated | PROVED | docs/stages/982_GoldenCompare.md | FILE-NOT-STATED |
| 983 | formal/EulerDirection.lean | EulerDirection.mpk_anti | H3 | not stated | not stated | PROVED | docs/stages/983_EulerDirection.md | FILE-NOT-STATED |
| 984 | formal/ManySaverMap.lean | ManySaverMap.lin_eq_mulVec | H3 | not stated | not stated | PROVED | docs/stages/984_ManySaverMap.md | FILE-NOT-STATED |
| 985 | formal/ManySaverInvariant.lean | ManySaverInvariant.path_succ | H3 | not stated | not stated | PROVED | docs/stages/985_ManySaverInvariant.md | FILE-NOT-STATED |
| 986 | formal/ManySaverRatio.lean | ManySaverRatio.weight_pos | H3 | not stated | not stated | PROVED | docs/stages/986_ManySaverRatio.md | FILE-NOT-STATED |
| 987 | formal/ManySaverStable.lean | ManySaverStable.ratio_path | H3 | not stated | not stated | PROVED | docs/stages/987_ManySaverStable.md | FILE-NOT-STATED |
| 988 | formal/ManySaverConverge.lean | ManySaverConverge.path_shift | H3 | not stated | not stated | PROVED | docs/stages/988_ManySaverConverge.md | FILE-NOT-STATED |
| 989 | formal/ManySaverBoundary.lean | ManySaverBoundary.vertex_simplex | H3 | not stated | not stated | PROVED | docs/stages/989_ManySaverBoundary.md | FILE-NOT-STATED |
| 990 | formal/ManySaverRate.lean | ManySaverRate.mass_le_max | H3 | not stated | not stated | PROVED | docs/stages/990_ManySaverRate.md | FILE-NOT-STATED |
| 991 | formal/ManySaverForget.lean | ManySaverForget.pair_step | H3 | not stated | not stated | PROVED | docs/stages/991_ManySaverForget.md | FILE-NOT-STATED |
| 992 | formal/PatienceConverge.lean | PatienceConverge.joint_eq_path | H3 | not stated | not stated | PROVED | docs/stages/992_PatienceConverge.md | FILE-NOT-STATED |
| 993 | formal/TiedSavers.lean | TiedSavers.tie_mass | H3 | not stated | not stated | PROVED | docs/stages/993_TiedSavers.md | FILE-NOT-STATED |
| 994 | formal/ReachableSplits.lean | ReachableSplits.issue_possible | H3 | not stated | not stated | PROVED | docs/stages/994_ReachableSplits.md | FILE-NOT-STATED |
| 995 | formal/RamseyFinite.lean | RamseyFinite.mem_feasible | H3 | not stated | not stated | PROVED | docs/stages/995_RamseyFinite.md | FILE-NOT-STATED |
| 996 | formal/RamseyBounded.lean | RamseyBounded.kbar_fixed | H3 | not stated | not stated | PROVED | docs/stages/996_RamseyBounded.md | FILE-NOT-STATED |
| 997 | formal/RamseyEuler.lean | RamseyEuler.fK_hasDerivAt | H3 | not stated | not stated | PROVED | docs/stages/997_RamseyEuler.md | FILE-NOT-STATED |
| 998 | formal/RamseyUnique.lean | RamseyUnique.fK_mid | H3 | not stated | not stated | PROVED | docs/stages/998_RamseyUnique.md | FILE-NOT-STATED |
| 999 | formal/RamseyConverge.lean | RamseyConverge.step_up | H3 | PARTIAL | not stated | PARTIAL | docs/stages/999_RamseyConverge.md | OK |
| 1000 | formal/RamseySpeed.lean | RamseySpeed.kstar_d_mono_A | H3 | not stated | not stated | PARTIAL | docs/stages/1000_RamseySpeed.md | FILE-NOT-STATED |
| 1001 | formal/RamseyLimits.lean | RamseyLimits.kstar_d_continuousAt_delta | H3 | PROVED | not stated | PROVED | docs/stages/1001_RamseyLimits.md | OK |
| 1002 | formal/RamseyDecentral.lean | RamseyDecentral.rent_marginal | H3 | PROVED | not stated | PROVED | docs/stages/1002_RamseyDecentral.md | OK |
| 1003 | formal/LabourAllTypes.lean | LabourAllTypes.lopt_interior | H3 | not stated | not stated | PROVED | docs/stages/1003_LabourAllTypes.md | FILE-NOT-STATED |
| 1004 | formal/LabourAggregate.lean | LabourAggregate.lopt_continuousOn | H3 | not stated | not stated | PROVED | docs/stages/1004_LabourAggregate.md | FILE-NOT-STATED |
| 1005 | formal/FactorPrices.lean | FactorPrices.hasDerivAt_L | H3 | not stated | not stated | PROVED | docs/stages/1005_FactorPrices.md | FILE-NOT-STATED |
| 1006 | formal/LabourEquilibrium.lean | LabourEquilibrium.wage_continuousOn | H3 | not stated | not stated | PROVED | docs/stages/1006_LabourEquilibrium.md | FILE-NOT-STATED |
| 1007 | formal/LabourCorners.lean | LabourCorners.lo_pos | H3 | PROVED | not stated | PROVED | docs/stages/1007_LabourCorners.md | OK |
| 1008 | formal/LabourTransition.lean | LabourTransition.step_path | H3 | PROVED | not stated | PROVED | docs/stages/1008_LabourTransition.md | OK |
| 1009 | formal/LabourConverge.lean | LabourConverge.ratio_continuousOn | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1009_LabourConverge.md | OK |
| 1010 | formal/HouseholdState.lean | HouseholdState.wealth_sum | H3 | PROVED | not stated | PROVED | docs/stages/1010_HouseholdState.md | OK |
| 1011 | formal/HouseholdPlan.lean | HouseholdPlan.grossReturn_one | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1011_HouseholdPlan.md | OK |
| 1012 | formal/EnterpriseInvest.lean | EnterpriseInvest.rent_mul | H3 | PROVED | not stated | PROVED | docs/stages/1012_EnterpriseInvest.md | OK |
| 1013 | formal/IntegratedIssuance.lean | IntegratedIssuance.price_pos | H3 | PROVED | not stated | PROVED | docs/stages/1013_IntegratedIssuance.md | OK |
| 1014 | formal/IntegratedFinite.lean | IntegratedFinite.Kp_succ | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1014_IntegratedFinite.md | OK |
| 1015 | formal/IntegratedStationary.lean | IntegratedStationary.invest_self | H3 | PROVED | not stated | PROVED | docs/stages/1015_IntegratedStationary.md | OK |
| 1016 | formal/IntegratedStability.lean | IntegratedStability.contract_tendsto | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1016_IntegratedStability.md | OK |
| 1017 | formal/IntegratedWelfare.lean | IntegratedWelfare.fixed | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1017_IntegratedWelfare.md | OK |
| 1018 | formal/DerivedOutput.lean | DerivedOutput.Yd_pos | H3 | PROVED | not stated | PROVED | docs/stages/1018_DerivedOutput.md | OK |
| 1019 | formal/ReproductionBridge.lean | ReproductionBridge.output_ray | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1019_ReproductionBridge.md | OK |
| 1020 | formal/HorizonLimit.lean | HorizonLimit.restrict | H3 | PROVED | not stated | PROVED | docs/stages/1020_HorizonLimit.md | OK |
| 1020 | formal/HorizonOptimal.lean | HorizonOptimal.continuous_maxValue | H3 | PROVED | not stated | PROVED | docs/stages/1020_HorizonOptimal.md | OK |
| 1021 | formal/InfiniteEquilibrium.lean | InfiniteEquilibrium.iff_finite | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1021_InfiniteEquilibrium.md | OK |
| 1021 | formal/InfiniteOptimal.lean | InfiniteOptimal.summable_term | H3 | PROVED | not stated | PROVED | docs/stages/1021_InfiniteOptimal.md | OK |
| 1022 | formal/BalancedGrowthPath.lean | BalancedGrowthPath.tech_pos | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1022_BalancedGrowthPath.md | OK |
| 1023 | formal/InfiniteBoundary.lean | InfiniteBoundary.path_infEq_of | H3 | PROVED | not stated | PROVED | docs/stages/1023_InfiniteBoundary.md | OK |
| 1024 | formal/ProductiveOwnershipEconomy.lean | ProductiveOwnershipEconomy.Valid.hyp | H3 | PROVED | not stated | PARTIAL | docs/stages/1024_ProductiveOwnershipEconomy.md | MISMATCH |
| 1025 | formal/MainExistence.lean | MainExistence.exists_unique | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1025_MainExistence.md | OK |
| 1026 | formal/DecentralWelfare.lean | DecentralWelfare.firm_optimal | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1026_DecentralWelfare.md | OK |
| 1027 | formal/DomainAtlas.lean | DomainAtlas.Domain.set_s | H3 | PROVED | not stated | PROVED | docs/stages/1027_DomainAtlas.md | OK |
| 1028 | formal/EndToEnd.lean | EndToEnd.outputDerived | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1028_EndToEnd.md | OK |
| 1029 | formal/RepeatedContribution.lean | RepeatedContribution.cycle_payoff | H3 | PROVED | not stated | PROVED | docs/stages/1029_RepeatedContribution.md | OK |
| 1030 | formal/SecondaryTrading.lean | SecondaryTrading.wealth_eq | H3 | PROVED | not stated | PROVED | docs/stages/1030_SecondaryTrading.md | OK |
| 1031 | formal/StrategicIssuance.lean | StrategicIssuance.gains_sum_zero | H3 | PROVED | not stated | PROVED | docs/stages/1031_StrategicIssuance.md | OK |
| 1032 | formal/FundingProvider.lean | FundingProvider.repay_split | H3 | PROVED | not stated | PROVED | docs/stages/1032_FundingProvider.md | OK |
| 1033 | formal/ReserveExit.lean | ReserveExit.honoured_iff | H3 | PROVED | not stated | PROVED | docs/stages/1033_ReserveExit.md | OK |
| 1034 | formal/CRRAOverlapSaving.lean | CRRAOverlapSaving.stateW_eq_W | H3 | PROVED | not stated | PROVED | docs/stages/1034_CRRAOverlapSaving.md | OK |
| 1035 | formal/StoneGearyComplements.lean | StoneGearyComplements.les_spending | H3 | PROVED | not stated | PROVED | docs/stages/1035_StoneGearyComplements.md | OK |
| 1036 | formal/ForwardValuation.lean | ForwardValuation.T_apply | H3 | PROVED | not stated | PROVED | docs/stages/1036_ForwardValuation.md | OK |
| 1037 | formal/FiatNoBubble.lean | FiatNoBubble.unroll | H3 | NEGATIVE | not stated | NEGATIVE | docs/stages/1037_FiatNoBubble.md | OK |
| 1038 | formal/NonStationaryEquilibrium.lean | NonStationaryEquilibrium.not_constant | H3 | PROVED | not stated | PROVED | docs/stages/1038_NonStationaryEquilibrium.md | OK |
| 1039 | formal/BoundaryAtlas.lean | BoundaryAtlas.b01_many_saver_not_unique | H3 | PROVED | not stated | PARTIAL | docs/stages/1039_BoundaryAtlas.md | MISMATCH |
| 1040 | formal/StochasticEconomy.lean | StochasticEconomy.kernel_comp | H3 | not stated | not stated | PROVED | docs/stages/1040_StochasticEconomy.md | FILE-NOT-STATED |
| 1041 | formal/MarkovShocks.lean | MarkovShocks.two_state_stochastic | H3 | not stated | not stated | PROVED | docs/stages/1041_MarkovShocks.md | FILE-NOT-STATED |
| 1042 | formal/UncertainChoice.lean | UncertainChoice.U_split | H3 | not stated | not stated | PARTIAL | docs/stages/1042_UncertainChoice.md | FILE-NOT-STATED |
| 1043 | formal/BeliefPrices.lean | BeliefPrices.pibar_common | H3 | not stated | not stated | PROVED | docs/stages/1043_BeliefPrices.md | FILE-NOT-STATED |
| 1044 | formal/DynamicIncomplete.lean | DynamicIncomplete.span_mono | H3 | not stated | not stated | PROVED | docs/stages/1044_DynamicIncomplete.md | FILE-NOT-STATED |
| 1045 | formal/ContingentOwnership.lean | ContingentOwnership.share_optimal | H3 | not stated | not stated | PROVED | docs/stages/1045_ContingentOwnership.md | FILE-NOT-STATED |
| 1046 | formal/StochasticExistence.lean | StochasticExistence.budget_exact | H3 | not stated | not stated | PARTIAL | docs/stages/1046_StochasticExistence.md | FILE-NOT-STATED |
| 1047 | formal/InvariantLaws.lean | InvariantLaws.stationary_convex | H3 | not stated | not stated | PARTIAL | docs/stages/1047_InvariantLaws.md | FILE-NOT-STATED |
| 1048 | formal/RiskWelfare.lean | RiskWelfare.aggregate_risk_uninsurable | H3 | not stated | not stated | PROVED | docs/stages/1048_RiskWelfare.md | FILE-NOT-STATED |
| 1049 | formal/StochasticBoundaries.lean | StochasticBoundaries.ratio_vanishes | H3 | not stated | not stated | PROVED | docs/stages/1049_StochasticBoundaries.md | FILE-NOT-STATED |
| 1050 | formal/EvidenceEconomy.lean | EvidenceEconomy.accuracy_mono_alpha | H3 | not stated | not stated | PROVED | docs/stages/1050_EvidenceEconomy.md | FILE-NOT-STATED |
| 1051 | formal/EvidenceCost.lean | EvidenceCost.deters_iff | H3 | not stated | not stated | PROVED | docs/stages/1051_EvidenceCost.md | FILE-NOT-STATED |
| 1052 | formal/TruthfulReporting.lean | TruthfulReporting.quadratic_proper | H3 | not stated | not stated | PROVED | docs/stages/1052_TruthfulReporting.md | FILE-NOT-STATED |
| 1053 | formal/OptimalAudit.lean | OptimalAudit.deter_all_iff | H3 | not stated | not stated | PROVED | docs/stages/1053_OptimalAudit.md | FILE-NOT-STATED |
| 1054 | formal/CollusionWithholding.lean | CollusionWithholding.skeptical_default_discloses | H3 | not stated | not stated | PROVED | docs/stages/1054_CollusionWithholding.md | FILE-NOT-STATED |
| 1055 | formal/CorrelatedAttesters.lean | CorrelatedAttesters.independent_all_wrong | H3 | not stated | not stated | PROVED | docs/stages/1055_CorrelatedAttesters.md | FILE-NOT-STATED |
| 1056 | formal/AppealsCorrection.lean | AppealsCorrection.appeal_helps | H3 | not stated | not stated | PROVED | docs/stages/1056_AppealsCorrection.md | FILE-NOT-STATED |
| 1057 | formal/EvidenceSafety.lean | EvidenceSafety.invariant_reach | H3 | not stated | not stated | PROVED | docs/stages/1057_EvidenceSafety.md | FILE-NOT-STATED |
| 1058 | formal/ReputationAttestation.lean | ReputationAttestation.honest_value | H3 | not stated | not stated | PROVED | docs/stages/1058_ReputationAttestation.md | FILE-NOT-STATED |
| 1059 | formal/EvidenceFinancing.lean | EvidenceFinancing.financed_honest | H3 | not stated | not stated | PARTIAL | docs/stages/1059_EvidenceFinancing.md | FILE-NOT-STATED |
| 1060 | formal/EscPrimitives.lean | EscPrimitives.triggered_nil | H3 | not stated | not stated | PROVED | docs/stages/1060_EscPrimitives.md | FILE-NOT-STATED |
| 1061 | formal/EventHistory.lean | EventHistory.wf_nil | H3 | not stated | not stated | PROVED | docs/stages/1061_EventHistory.md | FILE-NOT-STATED |
| 1062 | formal/EvidenceAdmission.lean | EvidenceAdmission.admits_quorum | H3 | not stated | not stated | PROVED | docs/stages/1062_EvidenceAdmission.md | FILE-NOT-STATED |
| 1063 | formal/RecognitionTransitions.lean | RecognitionTransitions.reach_nodup | H3 | not stated | not stated | PROVED | docs/stages/1063_RecognitionTransitions.md | FILE-NOT-STATED |
| 1064 | formal/RightsObligations.lean | RightsObligations.triggered_mono | H3 | not stated | not stated | PROVED | docs/stages/1064_RightsObligations.md | FILE-NOT-STATED |
| 1065 | formal/ContractFormation.lean | ContractFormation.forms_both_consent | H3 | not stated | not stated | PROVED | docs/stages/1065_ContractFormation.md | FILE-NOT-STATED |
| 1066 | formal/ContractLifecycle.lean | ContractLifecycle.step_from_active | H3 | not stated | not stated | PROVED | docs/stages/1066_ContractLifecycle.md | FILE-NOT-STATED |
| 1067 | formal/FinancingClaims.lean | FinancingClaims.assign_keeps | H3 | not stated | not stated | PROVED | docs/stages/1067_FinancingClaims.md | FILE-NOT-STATED |
| 1068 | formal/DisputeFinality.lean | DisputeFinality.inv_step | H3 | not stated | not stated | PROVED | docs/stages/1068_DisputeFinality.md | FILE-NOT-STATED |
| 1069 | formal/EscTransition.lean | EscTransition.esc_transition | H3 | PROVED | not stated | PROVED | docs/stages/1069_EscTransition.md | OK |
| 1070 | formal/ProductiveNetwork.lean | ProductiveNetwork.fixed_nonpos | H3 | not stated | not stated | PROVED | docs/stages/1070_ProductiveNetwork.md | FILE-NOT-STATED |
| 1071 | formal/ProductionChains.lean | ProductionChains.tier_total | H3 | not stated | not stated | PROVED | docs/stages/1071_ProductionChains.md | FILE-NOT-STATED |
| 1072 | formal/IntermediateBottlenecks.lean | IntermediateBottlenecks.out_mono | H3 | not stated | not stated | PROVED | docs/stages/1072_IntermediateBottlenecks.md | FILE-NOT-STATED |
| 1073 | formal/CapacityReplacement.lean | CapacityReplacement.replacement_holds | H3 | not stated | not stated | PROVED | docs/stages/1073_CapacityReplacement.md | FILE-NOT-STATED |
| 1074 | formal/SectorInvestment.lean | SectorInvestment.log_allocation | H3 | not stated | not stated | PROVED | docs/stages/1074_SectorInvestment.md | FILE-NOT-STATED |
| 1075 | formal/EnterpriseOwnership.lean | EnterpriseOwnership.values_exist_unique | H3 | not stated | not stated | PROVED | docs/stages/1075_EnterpriseOwnership.md | FILE-NOT-STATED |
| 1076 | formal/SupplyChainRisk.lean | SupplyChainRisk.own_total_le | H3 | not stated | not stated | PROVED | docs/stages/1076_SupplyChainRisk.md | FILE-NOT-STATED |
| 1077 | formal/FactorAllocation.lean | FactorAllocation.factor_optimal | H3 | not stated | not stated | PROVED | docs/stages/1077_FactorAllocation.md | FILE-NOT-STATED |
| 1078 | formal/NetworkResilience.lean | NetworkResilience.output_mono_demand | H3 | not stated | not stated | PROVED | docs/stages/1078_NetworkResilience.md | FILE-NOT-STATED |
| 1079 | formal/IntegratedNetwork.lean | IntegratedNetwork.network_equilibrium | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1079_IntegratedNetwork.md | OK |
| 1080 | formal/ControlRights.lean | ControlRights.aligned_iff | H3 | not stated | not stated | PROVED | docs/stages/1080_ControlRights.md | FILE-NOT-STATED |
| 1081 | formal/VotingPower.lean | VotingPower.quota_proper | H3 | not stated | not stated | PROVED | docs/stages/1081_VotingPower.md | FILE-NOT-STATED |
| 1082 | formal/CoalitionBargaining.lean | CoalitionBargaining.nash_split_best | H3 | not stated | not stated | PROVED | docs/stages/1082_CoalitionBargaining.md | FILE-NOT-STATED |
| 1083 | formal/CaptureConcentration.lean | CaptureConcentration.herfindahl_ge | H3 | not stated | not stated | PROVED | docs/stages/1083_CaptureConcentration.md | FILE-NOT-STATED |
| 1084 | formal/UnilateralControl.lean | UnilateralControl.no_dictator_of_bound | H3 | not stated | not stated | PROVED | docs/stages/1084_UnilateralControl.md | FILE-NOT-STATED |
| 1085 | formal/AccessFinance.lean | AccessFinance.whole_unit_excludes | H3 | not stated | not stated | PROVED | docs/stages/1085_AccessFinance.md | FILE-NOT-STATED |
| 1086 | formal/Inheritance.lean | Inheritance.division_closed | H3 | not stated | not stated | PROVED | docs/stages/1086_Inheritance.md | FILE-NOT-STATED |
| 1087 | formal/TaxRedistribution.lean | TaxRedistribution.post_total | H3 | not stated | not stated | PROVED | docs/stages/1087_TaxRedistribution.md | FILE-NOT-STATED |
| 1088 | formal/GovernanceComparison.lean | GovernanceComparison.mix_total | H3 | not stated | not stated | PROVED | docs/stages/1088_GovernanceComparison.md | FILE-NOT-STATED |
| 1089 | formal/GovernanceWelfareTheorem.lean | GovernanceWelfareTheorem.governance_welfare | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1089_GovernanceWelfareTheorem.md | OK |
| 1090 | formal/CertifiedAlgorithms.lean | CertifiedAlgorithms.lower_certificate | H3 | not stated | not stated | PROVED | docs/stages/1090_CertifiedAlgorithms.md | FILE-NOT-STATED |
| 1091 | formal/ErrorBounds.lean | ErrorBounds.a_posteriori | H3 | not stated | not stated | PROVED | docs/stages/1091_ErrorBounds.md | FILE-NOT-STATED |
| 1092 | formal/IntervalParameters.lean | IntervalParameters.add_mem | H3 | not stated | not stated | PROVED | docs/stages/1092_IntervalParameters.md | FILE-NOT-STATED |
| 1093 | formal/ParameterRobustness.lean | ParameterRobustness.mulVec_add_smul | H3 | not stated | not stated | PROVED | docs/stages/1093_ParameterRobustness.md | FILE-NOT-STATED |
| 1094 | formal/ConstitutionComparison.lean | ConstitutionComparison.no_dominance | H3 | not stated | not stated | PROVED | docs/stages/1094_ConstitutionComparison.md | FILE-NOT-STATED + README-DIFFERS-FROM-NOTE |
| 1097 | formal/SoftwareRefinement.lean | SoftwareRefinement.wfAcc_eq | H3 | not stated | not stated | PROVED | docs/stages/1097_SoftwareRefinement.md | FILE-NOT-STATED |
| 1099 | formal/VerificationAtlas.lean | VerificationAtlas.n01_price_not_probability | H3 | not stated | not stated | PARTIAL | docs/stages/1099_VerificationAtlas.md | FILE-NOT-STATED |
| 1100 | formal/EventEconomy.lean | EventEconomy.paid_without_reach_NEGATIVE | H3 | not stated | not stated | PARTIAL | docs/stages/1100_EventEconomy.md | FILE-NOT-STATED |
| 1101 | formal/EventsToStates.lean | EventsToStates.state_valid | H3 | not stated | not stated | PROVED | docs/stages/1101_EventsToStates.md | FILE-NOT-STATED |
| 1102 | formal/StatesToRights.lean | StatesToRights.settled_falls_without_run_NEGATIVE | H3 | not stated | not stated | PROVED | docs/stages/1102_StatesToRights.md | FILE-NOT-STATED |
| 1103 | formal/ContractsToProduction.lean | ContractsToProduction.scaled_productivity_needed_NEGATIVE | H3 | not stated | not stated | PARTIAL | docs/stages/1103_ContractsToProduction.md | FILE-NOT-STATED |
| 1104 | formal/DynamicSettlement.lean | DynamicSettlement.reversed_paid_without_reach_NEGATIVE | H3 | not stated | not stated | PROVED | docs/stages/1104_DynamicSettlement.md | FILE-NOT-STATED |
| 1105 | formal/InstitutionalFinance.lean | settlement_finances_issuance_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1105_InstitutionalFinance.md | OK |
| 1106 | formal/HouseholdSaving.lean | HouseholdSaving.euler_without_stationary_NEGATIVE | H3 | not stated | not stated | PROVED | docs/stages/1106_HouseholdSaving.md | FILE-NOT-STATED |
| 1107 | formal/DividendHours.lean | DividendHours.no_labour_without_mass_NEGATIVE | H3 | PROVED | not stated | PROVED | docs/stages/1107_DividendHours.md | OK |
| 1108 | formal/StochasticProduction.lean | StochasticProduction.euler_without_kernel_NEGATIVE | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1108_StochasticProduction.md | OK |
| 1109 | formal/ReproductionEquilibrium.lean | ReproductionEquilibrium.impatient_share_NEGATIVE | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1109_ReproductionEquilibrium.md | OK |
| 1110 | formal/MarkovStationary.lean | MarkovStationary.no_stationary_without_rows_NEGATIVE | H3 | not stated | not stated | PROVED | docs/stages/1110_MarkovStationary.md | FILE-NOT-STATED |
| 1111 | formal/CRRAPrecaution.lean | CRRAPrecaution.precautionary_needs_gamma_NEGATIVE | H3 | not stated | not stated | PROVED | docs/stages/1111_CRRAPrecaution.md | FILE-NOT-STATED |
| 1112 | formal/CRRATree.lean | CRRATree.no_ratio_without_discount_NEGATIVE | H3 | not stated | not stated | PARTIAL | docs/stages/1112_CRRATree.md | FILE-NOT-STATED |
| 1113 | formal/CRRADemandContinuity.lean | CRRADemandContinuity.payoff_without_probability_NEGATIVE | H3 | not stated | not stated | PROVED | docs/stages/1113_CRRADemandContinuity.md | FILE-NOT-STATED |
| 1114 | formal/CRRATreeBellman.lean | CRRATreeBellman.K_eq_needs_fixed_point_NEGATIVE | H3 | PROVED | not stated | PROVED | docs/stages/1114_CRRATreeBellman.md | OK |
| 1115 | formal/RetentionLoopCRRA.lean | RetentionLoopCRRA.negative_weight_NEGATIVE | H3 | PROVED | not stated | PROVED | docs/stages/1115_RetentionLoopCRRA.md | OK |
| 1116 | formal/OwnerTransition.lean | OwnerTransition.borrowing_gain_NEGATIVE | H3 | PROVED | not stated | PROVED | docs/stages/1116_OwnerTransition.md | OK |
| 1117 | formal/OwnerSavingPath.lean | OwnerSavingPath.owner_plan_optimal_at_generated_returns | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1117_OwnerSavingPath.md | OK |
| 1118 | formal/StochasticOptimal.lean | StochasticOptimal.log_step | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1118_StochasticOptimal.md | OK |
| 1119 | formal/ConcaveDecentral.lean | ConcaveDecentral.tele_eq | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1119_ConcaveDecentral.md | OK |
| 1120 | formal/NetworkPrices.lean | NetworkPrices.owners_stationary | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1120_NetworkPrices.md | OK |
| 1121 | formal/IssuanceSettlement.lean | settlement_derived_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1121_IssuanceSettlement.md | OK |
| 1122 | formal/OwnerWeights.lean | OwnerWeights.owner_carry | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1122_OwnerWeights.md | OK |
| 1123 | formal/StochasticOwnerSaving.lean | StochasticOwnerSaving.owner_path_eq_policy | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1123_StochasticOwnerSaving.md | OK |
| 1124 | formal/WorkerSaving.lean | WorkerSaving.total_plan | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1124_WorkerSaving.md | OK |
| 1125 | formal/ComputeInvestment.lean | ComputeInvestment.output_eq | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1125_ComputeInvestment.md | OK |
| 1126 | formal/ComputeClaims.lean | ComputeClaims.cash_flow | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1126_ComputeClaims.md | OK |
| 1127 | formal/GovernedEconomy.lean | governed_settlement_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1127_GovernedEconomy.md | OK |
| 1128 | formal/HandToMouth.lean | HandToMouth.tele_bound | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1128_HandToMouth.md | OK + README-DIFFERS-FROM-NOTE |
| 1129 | formal/WorkerCapital.lean | WorkerCapital.value_of_wages | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1129_WorkerCapital.md | OK + README-DIFFERS-FROM-NOTE |
| 1130 | formal/JointHouseholdSaving.lean | JointHouseholdSaving.rent_eq | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1130_JointHouseholdSaving.md | OK + README-DIFFERS-FROM-NOTE |
| 1131 | formal/EndogenousStationaryGE.lean | EndogenousStationaryGE.stationary_iff | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1131_EndogenousStationaryGE.md | OK + README-DIFFERS-FROM-NOTE |
| 1132 | formal/StochasticOwnerWorkerGE.lean | StochasticOwnerWorkerGE.rent_eq | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1132_StochasticOwnerWorkerGE.md | OK |
| 1133 | formal/ComputeDemandClearing.lean | ComputeDemandClearing.long_run_iff | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1133_ComputeDemandClearing.md | OK |
| 1134 | formal/EnergySupplyInvestment.lean | EnergySupplyInvestment.long_run_general | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1134_EnergySupplyInvestment.md | OK |
| 1135 | formal/GridCapacityInvestment.lean | GridCapacityInvestment.zero_profit | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1135_GridCapacityInvestment.md | OK |
| 1136 | formal/JointComputeFactorChoice.lean | JointComputeFactorChoice.cost_bound | H3 | PROVED | not stated | PROVED | docs/stages/1136_JointComputeFactorChoice.md | OK |
| 1137 | formal/ComputeIndustryGE.lean | ComputeIndustryGE.operator_optimal | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1137_ComputeIndustryGE.md | OK |
| 1138 | formal/HardwareObsolescenceShocks.lean | HardwareObsolescenceShocks.value_before | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1138_HardwareObsolescenceShocks.md | OK + README-DIFFERS-FROM-NOTE |
| 1139 | formal/OWRVUpkeepBridge.lean | OWRVUpkeepBridge.sustainable_iff | H3 | PROVED | not stated | PROVED | docs/stages/1139_OWRVUpkeepBridge.md | OK |
| 1140 | formal/ComputeProjectFinanceability.lean | ComputeProjectFinanceability.financeable_iff | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1140_ComputeProjectFinanceability.md | OK + README-DIFFERS-FROM-NOTE |
| 1141 | formal/ComputeLifecycleFinance.lean | ComputeLifecycleFinance.buffer_append | H3 | PROVED | not stated | PROVED | docs/stages/1141_ComputeLifecycleFinance.md | OK |
| 1142 | formal/ComputeEventStateContracts.lean | ComputeEventStateContracts.buyer_owes | H3 | PROVED | not stated | PROVED | docs/stages/1142_ComputeEventStateContracts.md | OK |
| 1143 | formal/AdversarialComputeEvidence.lean | AdversarialComputeEvidence.false_job_unprofitable | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1143_AdversarialComputeEvidence.md | OK + README-DIFFERS-FROM-NOTE |
| 1144 | formal/ComputeOwnershipDistribution.lean | ComputeOwnershipDistribution.fair_issue | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1144_ComputeOwnershipDistribution.md | OK + README-DIFFERS-FROM-NOTE |
| 1145 | formal/ComputeGovernance.lean | ComputeGovernance.cashflow_aligned | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1145_ComputeGovernance.md | OK |
| 1146 | formal/ComputationalOwnershipEquilibrium.lean | ComputationalOwnershipEquilibrium.spending_derived | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1146_ComputationalOwnershipEquilibrium.md | OK |
| 1147 | formal/ComputeCapitalTransition.lean | ComputeCapitalTransition.investment_derived | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1147_ComputeCapitalTransition.md | OK |
| 1148 | formal/ComputeAssetRegister.lean | ComputeAssetRegister.aggregate_transition | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1148_ComputeAssetRegister.md | OK |
| 1149 | formal/ComputeFirmBudgetPath.lean | ComputeFirmBudgetPath.budget_identity | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1149_ComputeFirmBudgetPath.md | OK |
| 1150 | formal/ComputeReplacementPolicy.lean | ComputeReplacementPolicy.required_decomposition | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1150_ComputeReplacementPolicy.md | OK |
| 1151 | formal/ComputeCapacityUtilisation.lean | ComputeCapacityUtilisation.available_bounds | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1151_ComputeCapacityUtilisation.md | OK |
| 1152 | formal/ComputeWorkloadScheduling.lean | ComputeWorkloadScheduling.backlog_accounting | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1152_ComputeWorkloadScheduling.md | OK |
| 1153 | formal/HeterogeneousComputeOperators.lean | HeterogeneousComputeOperators.frontier_cost | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1153_HeterogeneousComputeOperators.md | OK |
| 1154 | formal/CostBasedComputeDispatch.lean | CostBasedComputeDispatch.exchange_improves | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1154_CostBasedComputeDispatch.md | OK |
| 1155 | formal/DynamicOperatorMarketClearing.lean | DynamicOperatorMarketClearing.clearing_identities | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1155_DynamicOperatorMarketClearing.md | OK |
| 1156 | formal/ComputeProjectViabilityPath.lean | viable_iff_cumulative | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1156_ComputeProjectViabilityPath.md | OK |
| 1157 | formal/ComputeOperatorEntryExit.lean | ComputeOperatorEntryExit.entry_threshold | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1157_ComputeOperatorEntryExit.md | OK |
| 1158 | formal/StrategicComputeCompetition.lean | StrategicComputeCompetition.stratProfit_update | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1158_StrategicComputeCompetition.md | OK |
| 1159 | formal/ComputeCapacityRationing.lean | ComputeCapacityRationing.cumDemand_succ | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1159_ComputeCapacityRationing.md | OK |
| 1160 | formal/TiedBottleneckRentAllocation.lean | TiedBottleneckRentAllocation.tied_equilibria_characterised | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1160_TiedBottleneckRentAllocation.md | OK |
| 1161 | formal/OperatorCapacityInvestment.lean | OperatorCapacityInvestment.investPayoff_update | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1161_OperatorCapacityInvestment.md | OK |
| 1162 | formal/ComputeCapacityCycles.lean | ComputeCapacityCycles.gap_multiplier | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1162_ComputeCapacityCycles.md | OK |
| 1163 | formal/LongRunComputeIndustryEquilibrium.lean | replacement_funded_in_long_run | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1163_LongRunComputeIndustryEquilibrium.md | OK |
| 1164 | formal/ComputeDemandGrowthCapacity.lean | ComputeDemandGrowthCapacity.demand_explicit | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1164_ComputeDemandGrowthCapacity.md | OK |
| 1165 | formal/OperatorValueBounds.lean | OperatorValueBounds.value_bounds | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1165_OperatorValueBounds.md | OK |
| 1166 | formal/ComputeCompetitionWelfare.lean | ComputeCompetitionWelfare.rents_decompose | H3 | not stated | not stated | PARTIAL | docs/stages/1166_ComputeCompetitionWelfare.md | FILE-NOT-STATED |
| 1167 | formal/ComputeAugmentedProduction.lean | ComputeAugmentedProduction.output_pos | H3 | PROVED | not stated | PROVED | docs/stages/1167_ComputeAugmentedProduction.md | OK |
| 1168 | formal/NetOutputAfterComputeCosts.lean | NetOutputAfterComputeCosts.net_eq_gross_sub_resource | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1168_NetOutputAfterComputeCosts.md | OK |
| 1169 | formal/FirmOptimalComputeDemand.lean | FirmOptimalComputeDemand.base_pos | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1169_FirmOptimalComputeDemand.md | OK |
| 1170 | formal/ComputeFactorSubstitution.lean | ComputeFactorSubstitution.shares_constant_cd | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1170_ComputeFactorSubstitution.md | OK |
| 1171 | formal/GoodsComputeResourceConstraint.lean | GoodsComputeResourceConstraint.resourceCostOf_eq_inputDiversion | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1171_GoodsComputeResourceConstraint.md | OK |
| 1172 | formal/HouseholdComputeDemand.lean | HouseholdComputeDemand.demand_derived | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1172_HouseholdComputeDemand.md | OK |
| 1173 | formal/FirmComputeInvestmentFunding.lean | FirmComputeInvestmentFunding.funding_identity | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1173_FirmComputeInvestmentFunding.md | OK |
| 1174 | formal/JointGoodsLabourComputeClearing.lean | JointGoodsLabourComputeClearing.joint_clearing_consistent | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1174_JointGoodsLabourComputeClearing.md | OK |
| 1175 | formal/StationaryProductiveComputePath.lean | StationaryProductiveComputePath.Cs_pow | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1175_StationaryProductiveComputePath.md | OK |
| 1176 | formal/ProductiveComputeEquilibrium.lean | productive_compute_assembly_supplied_allocation | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1176_ProductiveComputeEquilibrium.md | OK |
| 1177 | formal/PartialDepreciationHouseholdSaving.lean | PartialDepreciationHouseholdSaving.grossReturn_pos | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1177_PartialDepreciationHouseholdSaving.md | OK |
| 1178 | formal/CRRAComputeHouseholds.lean | CRRAComputeHouseholds.crra_demand | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1178_CRRAComputeHouseholds.md | OK |
| 1179 | formal/TransitionDividendLabour.lean | TransitionDividendLabour.dividend | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1179_TransitionDividendLabour.md | OK |
| 1180 | formal/WorkerSavingPartialDepreciation.lean | saving_feedback | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1180_WorkerSavingPartialDepreciation.md | OK |
| 1181 | formal/UnequalPatienceComputeGE.lean | UnequalPatienceComputeGE.sharePath | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1181_UnequalPatienceComputeGE.md | OK |
| 1182 | formal/HouseholdPortfolioComputeEquilibrium.lean | HouseholdPortfolioComputeEquilibrium.computeReturn | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1182_HouseholdPortfolioComputeEquilibrium.md | OK |
| 1183 | formal/NoBorrowingComputeEquilibrium.lean | NoBorrowingComputeEquilibrium.wedge | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1183_NoBorrowingComputeEquilibrium.md | OK |
| 1184 | formal/StationaryPartialDepreciationComputeGE.lean | stationary_exists | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1184_StationaryPartialDepreciationComputeGE.md | OK |
| 1185 | formal/ComputeTransitionStability.lean | ComputeTransitionStability.transition_unique | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1185_ComputeTransitionStability.md | OK |
| 1186 | formal/EndogenousReproducingEconomy.lean | endogenous_reproduction | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1186_EndogenousReproducingEconomy.md | OK |
| 1187 | formal/ComputeDemandMarkovProcess.lean | ComputeDemandMarkovProcess.demand_admissible | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1187_ComputeDemandMarkovProcess.md | OK |
| 1188 | formal/ComputeTechnologyMarkovShocks.lean | ComputeTechnologyMarkovShocks.transition_statewise | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1188_ComputeTechnologyMarkovShocks.md | OK |
| 1189 | formal/CorrelatedComputeShockLaw.lean | CorrelatedComputeShockLaw.joint_stationary_exists | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1189_CorrelatedComputeShockLaw.md | OK |
| 1190 | formal/StochasticComputeCapitalPolicy.lean | precautionary_replacement | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1190_StochasticComputeCapitalPolicy.md | OK |
| 1191 | formal/StochasticComputeDispatch.lean | StochasticComputeDispatch.dispatchS | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1191_StochasticComputeDispatch.md | OK |
| 1192 | formal/StochasticComputeSolvency.lean | implication_chain | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1192_StochasticComputeSolvency.md | OK |
| 1193 | formal/StochasticWorkerOwnerGEPartialDepreciation.lean | ownership_does_not_insure_wage_risk | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1193_StochasticWorkerOwnerGEPartialDepreciation.md | OK |
| 1194 | formal/ComputeIncomeRiskSharing.lean | wage_risk_insurable_only_contingently | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1194_ComputeIncomeRiskSharing.md | OK |
| 1195 | formal/StationaryDistributionComputeGE.lean | StationaryDistributionComputeGE.stationary_aggregates_exist | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1195_StationaryDistributionComputeGE.md | OK |
| 1196 | formal/StochasticProductiveComputeGE.lean | StochasticProductiveComputeGE.assembly_of_supplied_stochastic_parts | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1196_StochasticProductiveComputeGE.md | OK |
| 1197 | formal/StateContingentComputeClaims.lean | StateContingentComputeClaims.state_prices_compute | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1197_StateContingentComputeClaims.md | OK |
| 1198 | formal/VoluntaryComputeRiskPool.lean | VoluntaryComputeRiskPool.Pool | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1198_VoluntaryComputeRiskPool.md | OK |
| 1199 | formal/ComputeReserveOptimization.lean | ComputeReserveOptimization.optimal_reserve_exists | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1199_ComputeReserveOptimization.md | OK |
| 1200 | formal/IncompleteMarketsComputeGE.lean | IncompleteMarketsComputeGE.equilibrium_exists_restricted | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1200_IncompleteMarketsComputeGE.md | OK |
| 1201 | formal/ComputeLossIncidence.lean | ComputeLossIncidence.Incidence | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1201_ComputeLossIncidence.md | OK |
| 1202 | formal/CommonModeComputeFailures.lean | common_mode_shortfall | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1202_CommonModeComputeFailures.md | OK |
| 1203 | formal/ComputeNetworkShockPropagation.lean | ComputeNetworkShockPropagation.Serves | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1203_ComputeNetworkShockPropagation.md | OK |
| 1204 | formal/ComputeSystemViability.lean | system_viable_iff_cumulative | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1204_ComputeSystemViability.md | OK |
| 1205 | formal/PostShockComputeRecovery.lean | PostShockComputeRecovery.recoveryTime_spec | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1205_PostShockComputeRecovery.md | OK |
| 1206 | formal/ComputeResilienceWelfareBoundary.lean | ComputeResilienceWelfareBoundary.ResiliencePolicy | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1206_ComputeResilienceWelfareBoundary.md | OK |
| 1207 | formal/EndogenousComputeSubscriptions.lean | EndogenousComputeSubscriptions.SubscriptionMarket | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1207_EndogenousComputeSubscriptions.md | OK |
| 1208 | formal/ComputeEquityIssueClearing.lean | ComputeEquityIssueClearing.EquityIssue | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1208_ComputeEquityIssueClearing.md | OK |
| 1209 | formal/ComputeInvestmentFundingClearing.lean | ComputeInvestmentFundingClearing.FundingClearing | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1209_ComputeInvestmentFundingClearing.md | OK |
| 1210 | formal/RiskAdjustedComputeEquityValuation.lean | RiskAdjustedComputeEquityValuation.equityValue | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1210_RiskAdjustedComputeEquityValuation.md | OK |
| 1211 | formal/ComputeLiquidityCapitalCallEquilibrium.lean | ComputeLiquidityCapitalCallEquilibrium.CapitalCall | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1211_ComputeLiquidityCapitalCallEquilibrium.md | OK |
| 1212 | formal/OptimalComputeRetentionPayout.lean | OptimalComputeRetentionPayout.retentionRate | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1212_OptimalComputeRetentionPayout.md | OK |
| 1213 | formal/ComputeSecondaryOwnershipMarket.lean | secondary_creates_no_funding | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1213_ComputeSecondaryOwnershipMarket.md | OK |
| 1214 | formal/ComputeSupplierOwnerLossPriority.lean | ComputeSupplierOwnerLossPriority.Waterfall | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1214_ComputeSupplierOwnerLossPriority.md | OK |
| 1215 | formal/ComputeEnterpriseResolution.lean | ComputeEnterpriseResolution.ResolutionOutcome | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1215_ComputeEnterpriseResolution.md | OK |
| 1216 | formal/MultiProjectComputePortfolioGE.lean | MultiProjectComputePortfolioGE.MultiProjectGE | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1216_MultiProjectComputePortfolioGE.md | OK |
| 1217 | formal/ComputeEventRevenueLedger.lean | ComputeEventRevenueLedger.ledger_decomposition | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1217_ComputeEventRevenueLedger.md | OK |
| 1218 | formal/EndogenousComputeEvidenceQuality.lean | EndogenousComputeEvidenceQuality.EvidenceChoice | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1218_EndogenousComputeEvidenceQuality.md | OK |
| 1219 | formal/DynamicComputeRecognitionAppeals.lean | DynamicComputeRecognitionAppeals.AppealProcess | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1219_DynamicComputeRecognitionAppeals.md | OK |
| 1220 | formal/ComputeAuditBudgetEquilibrium.lean | ComputeAuditBudgetEquilibrium.AuditMarket | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1220_ComputeAuditBudgetEquilibrium.md | OK |
| 1221 | formal/ComputeCommonModeAttestationEquilibrium.lean | ComputeCommonModeAttestationEquilibrium.AttestationRegime | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1221_ComputeCommonModeAttestationEquilibrium.md | OK |
| 1222 | formal/ContingentComputePaymentRights.lean | ContingentComputePaymentRights.PaymentRight | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1222_ContingentComputePaymentRights.md | OK |
| 1223 | formal/ComputeEscrowReserveWaterfall.lean | ComputeEscrowReserveWaterfall.EscrowReserveState | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1223_ComputeEscrowReserveWaterfall.md | OK |
| 1224 | formal/ComputeSettlementReplayConsistency.lean | ComputeSettlementReplayConsistency.replaySettled | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1224_ComputeSettlementReplayConsistency.md | OK |
| 1225 | formal/ComputeClaimsFinanceabilityBridge.lean | ComputeClaimsFinanceabilityBridge.ClaimsFinanceability | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1225_ComputeClaimsFinanceabilityBridge.md | OK |
| 1226 | formal/ESCDerivedComputeFinanceEquilibrium.lean | acceptance_tests_wave8 | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1226_ESCDerivedComputeFinanceEquilibrium.md | OK |
| 1227 | formal/RepeatedComputeIssuanceVoting.lean | RepeatedComputeIssuanceVoting.RepeatedVote | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1227_RepeatedComputeIssuanceVoting.md | OK |
| 1228 | formal/UnequalPatienceComputeVoting.lean | UnequalPatienceComputeVoting.PatienceVote | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1228_UnequalPatienceComputeVoting.md | OK |
| 1229 | formal/ComputeGovernanceCoalitions.lean | ComputeGovernanceCoalitions.Blocking | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1229_ComputeGovernanceCoalitions.md | OK |
| 1230 | formal/ComputeConstitutionalAmendments.lean | ComputeConstitutionalAmendments.Constitution | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1230_ComputeConstitutionalAmendments.md | OK |
| 1231 | formal/DynamicOwnershipVoteCaps.lean | DynamicOwnershipVoteCaps.cappedWeights | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1231_DynamicOwnershipVoteCaps.md | OK |
| 1232 | formal/ComputeControllerPrivateBenefits.lean | ComputeControllerPrivateBenefits.Controller | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1232_ComputeControllerPrivateBenefits.md | OK |
| 1233 | formal/ComputeParticipationAccessGovernance.lean | ComputeParticipationAccessGovernance.AccessRegime | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1233_ComputeParticipationAccessGovernance.md | OK |
| 1234 | formal/ComputeGovernanceAppeals.lean | ComputeGovernanceAppeals.GovernanceAppeal | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1234_ComputeGovernanceAppeals.md | OK |
| 1235 | formal/StateContingentComputeGovernance.lean | StateContingentComputeGovernance.ContingentConstitution | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1235_StateContingentComputeGovernance.md | OK |
| 1236 | formal/SeparationOfComputePowers.lean | acceptance_tests_wave9 | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1236_SeparationOfComputePowers.md | OK |
| 1237 | formal/DynamicComputeEquilibriumState.lean | DynamicComputeEquilibriumState.witnessParamsFin1 | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1237_DynamicComputeEquilibriumState.md | OK |
| 1238 | formal/ComputeFeasibleStateInvariant.lean | ComputeFeasibleStateInvariant.Truncation | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1238_ComputeFeasibleStateInvariant.md | OK |
| 1239 | formal/OperatorBestResponseCorrespondence.lean | OperatorBestResponseCorrespondence.dispatchBR | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1239_OperatorBestResponseCorrespondence.md | OK |
| 1240 | formal/HouseholdBestResponseCorrespondence.lean | HouseholdBestResponseCorrespondence.householdDemandBR | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1240_HouseholdBestResponseCorrespondence.md | OK |
| 1241 | formal/ContractGovernanceCorrespondence.lean | ContractGovernanceCorrespondence.RuleSpace | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1241_ContractGovernanceCorrespondence.md | OK |
| 1242 | formal/ComputeMarketClearingMap.lean | ComputeMarketClearingMap.excessDemand | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1242_ComputeMarketClearingMap.md | OK |
| 1243 | formal/ComputeBudgetWalrasConsistency.lean | ComputeBudgetWalrasConsistency.walrasValue | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1243_ComputeBudgetWalrasConsistency.md | OK |
| 1244 | formal/FiniteHorizonComputeEquilibriumExistence.lean | per_date_clearing_exists | H1 | NEGATIVE | not stated | NEGATIVE | docs/stages/1244_FiniteHorizonComputeEquilibriumExistence.md | OK |
| 1245 | formal/ComputeEquilibriumMultiplicityBoundaries.lean | ComputeEquilibriumMultiplicityBoundaries.observables | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1245_ComputeEquilibriumMultiplicityBoundaries.md | OK |
| 1246 | formal/ComputeEquilibriumViability.lean | viable_iff_cumulative_of_supplied_equilibrium | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1246_ComputeEquilibriumViability.md | OK |
| 1247 | formal/SuppliedConsistencyAudit.lean | hcons_unsatisfiable | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1247_SuppliedConsistencyAudit.md | OK |
| 1248 | formal/EndogenousLabourAndHours.lean | labour_fixed_point_exists_unique_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1248_EndogenousLabourAndHours.md | OK |
| 1249 | formal/EndogenousIncomeExpenditureSaving.lean | distribution_meets_spending_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1249_EndogenousIncomeExpenditureSaving.md | OK |
| 1250 | formal/OperatorSupplyAttainability.lean | OperatorSupplyAttainability.OperatorData | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1250_OperatorSupplyAttainability.md | OK |
| 1251 | formal/FundingPortfolioAndGoodsClosure.lean | funding_by_construction_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1251_FundingPortfolioAndGoodsClosure.md | OK |
| 1252 | formal/ESCBookBudgetDynamics.lean | cumulative_solvency_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1252_ESCBookBudgetDynamics.md | OK |
| 1253 | formal/GovernanceFeedbackAndAmendment.lean | median_policy_equilibrium_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1253_GovernanceFeedbackAndAmendment.md | OK |
| 1254 | formal/InvariantDomainAndTruncation.lean | successor_preserves_domain_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1254_InvariantDomainAndTruncation.md | OK |
| 1255 | formal/EndogenousDateConsistency.lean | EndogenousDateConsistency.DerivedSelection | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1255_EndogenousDateConsistency.md | OK |
| 1256 | formal/EndogenousFiniteHorizonExistence.lean | acceptance_tests_wave11 | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1256_EndogenousFiniteHorizonExistence.md | OK |
| 1257 | formal/OwnershipShareMap.lean | OwnershipShareMap.weightsOf | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1257_OwnershipShareMap.md | OK |
| 1258 | formal/EqualPatienceFrozen.lean | frozen_no_grant | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1258_EqualPatienceFrozen.md | OK |
| 1259 | formal/UnequalPatienceLimit.lean | UnequalPatienceLimit.patientSetOfW | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1259_UnequalPatienceLimit.md | OK |
| 1260 | formal/ZeroCapitalExit.lean | floor_exit_limit | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1260_ZeroCapitalExit.md | OK |
| 1261 | formal/LeviesAndInheritance.lean | levy_interior_limit_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1261_LeviesAndInheritance.md | OK |
| 1262 | formal/ConcentrationBounds.lean | herf_tendsto_one_witness | H1 | not stated | not stated | PARTIAL | docs/stages/1262_ConcentrationBounds.md | FILE-NOT-STATED |
| 1263 | formal/OwnershipCapstone.lean | ownership_capstone | H1 | not stated | not stated | not stated | docs/stages/1263_OwnershipCapstone.md | BOTH-NOT-STATED |
| 1264 | formal/ConstitutionMenu.lean | ConstitutionMenu.singletonMenu | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1264_ConstitutionMenu.md | OK |
| 1265 | formal/VotingRulesOnMenu.lean | VotingRulesOnMenu.VotingRule | H3 | not stated | not stated | PARTIAL | docs/stages/1265_VotingRulesOnMenu.md | FILE-NOT-STATED |
| 1266 | formal/AmendmentBackwardInduction.lean | AmendmentBackwardInduction.GovernanceGame | H3 | not stated | not stated | PARTIAL | docs/stages/1266_AmendmentBackwardInduction.md | FILE-NOT-STATED |
| 1267 | formal/AmendmentCycles.lean | AmendmentCycles.cycleA | H3 | not stated | not stated | PARTIAL | docs/stages/1267_AmendmentCycles.md | FILE-NOT-STATED |
| 1268 | formal/EndogenousAccess.lean | EndogenousAccess.accessPayoff | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1268_EndogenousAccess.md | OK |
| 1269 | formal/ConstitutionalSafeguards.lean | ConstitutionalSafeguards.Safeguards | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1269_ConstitutionalSafeguards.md | OK |
| 1270 | formal/GovernedEconomyFinite.lean | GovernedEconomyFinite.realisedGame | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1270_GovernedEconomyFinite.md | OK |
| 1271 | formal/FiniteToInfinite.lean | finite_family_coherent | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1271_FiniteToInfinite.md | OK |
| 1272 | formal/TransversalityNoBubble.lean | tvc_derived | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1272_TransversalityNoBubble.md | OK |
| 1273 | formal/StationaryIntegratedPath.lean | stationary_path_from_supplied_regime_point | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1273_StationaryIntegratedPath.md | OK |
| 1274 | formal/IntegratedConvergence.lean | integrated_converges | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1274_IntegratedConvergence.md | OK |
| 1275 | formal/ViabilityForever.lean | viable_forever_iff_cumulative | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1275_ViabilityForever.md | OK |
| 1276 | formal/InfiniteCapstone.lean | infinite_capstone | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1276_InfiniteCapstone.md | OK |
| 1277 | formal/FixedPointToolkit.lean | FixedPointToolkit.swapVec | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1277_FixedPointToolkit.md | OK |
| 1278 | formal/StochasticFiniteCRRA.lean | StochasticFiniteCRRA.Economy | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1278_StochasticFiniteCRRA.md | OK |
| 1279 | formal/StochasticContextFromChoices.lean | StochasticContextFromChoices.StochasticDerivedSelection | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1279_StochasticContextFromChoices.md | OK |
| 1280 | formal/StochasticCRRAInfinite.lean | StochasticCRRAInfinite.InfiniteEquilibrium | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1280_StochasticCRRAInfinite.md | OK |
| 1281 | formal/ComputeCapitalInvariantLaw.lean | ComputeCapitalInvariantLaw.gridKernel | H3 | not stated | not stated | PARTIAL | docs/stages/1281_ComputeCapitalInvariantLaw.md | FILE-NOT-STATED |
| 1282 | formal/StochasticOwnershipLimit.lean | luck_concentrates | H1 | not stated | not stated | PARTIAL | docs/stages/1282_StochasticOwnershipLimit.md | FILE-NOT-STATED |
| 1283 | formal/CRRAMultiplicity.lean | CRRAMultiplicity.exhibitExcess | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1283_CRRAMultiplicity.md | OK |
| 1284 | formal/StochasticCapstone.lean | acceptance_tests_m6 | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1284_StochasticCapstone.md | OK |
| 1285 | formal/IssuanceFloorFixedPoint.lean | interior_stationary_iff_constant_rule | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1285_IssuanceFloorFixedPoint.md | OK |
| 1286 | formal/FloorDesignCosts.lean | FloorDesignCosts.patienceWelfare | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1286_FloorDesignCosts.md | OK |
| 1287 | formal/MarkovGovernance.lean | mixed_stationary_equilibrium_exists | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1287_MarkovGovernance.md | OK |
| 1288 | formal/InfiniteAmendmentCycles.lean | InfiniteAmendmentCycles.cycleValueβ | H3 | not stated | not stated | PARTIAL | docs/stages/1288_InfiniteAmendmentCycles.md | FILE-NOT-STATED |
| 1289 | formal/Entrenchment.lean | entrenchment_headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1289_Entrenchment.md | OK |
| 1290 | formal/FinalCapstone.lean | final_assumptions_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1290_FinalCapstone.md | OK |
| 1291 | formal/DebtContractPrimitive.lean | DebtContractPrimitive.debt_split_agree | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1291_DebtContractPrimitive.md | OK |
| 1292 | formal/DebtRegimeEquilibrium.lean | DebtRegimeEquilibrium.interestOn_eq_premium | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1292_DebtRegimeEquilibrium.md | OK |
| 1293 | formal/RegimeComparisonFrame.lean | RegimeComparisonFrame.same_economy_shadow_rate | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1293_RegimeComparisonFrame.md | OK |
| 1294 | formal/InvestmentEquivalence.lean | investment_equivalence_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1294_InvestmentEquivalence.md | OK |
| 1295 | formal/CollateralConstraint.lean | zero_land_investment_r1_zero | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1295_CollateralConstraint.md | OK |
| 1296 | formal/LossIncidenceRegimes.lean | LossIncidenceRegimes.lossOf | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1296_LossIncidenceRegimes.md | OK |
| 1297 | formal/OwnershipDynamicsRegimes.lean | OwnershipDynamicsRegimes.carried | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1297_OwnershipDynamicsRegimes.md | OK |
| 1298 | formal/DefaultFragility.lean | DefaultFragility.DebtChain | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1298_DefaultFragility.md | OK |
| 1299 | formal/WelfareComparison.lean | no_general_ranking | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1299_WelfareComparison.md | OK |
| 1300 | formal/R0DominanceConditions.lean | r0_investment_gt_of_binding | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1300_R0DominanceConditions.md | OK |
| 1301 | formal/EvidenceLayerLink.lean | underaudited_r0_worse | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1301_EvidenceLayerLink.md | OK |
| 1302 | formal/OwnershipDebtCapstone.lean | ownership_debt_capstone | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1302_OwnershipDebtCapstone.md | OK |
| 1303 | formal/ExitPrimitive.lean | ExitPrimitive.gain | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1303_ExitPrimitive.md | OK |
| 1304 | formal/IndividualLockIn.lean | lockedIn_of_cost_gt_gain | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1304_IndividualLockIn.md | OK |
| 1305 | formal/CoordinationLockIn.lean | coordination_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1305_CoordinationLockIn.md | OK |
| 1306 | formal/BufferStarvation.lean | BufferStarvation.CanFund | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1306_BufferStarvation.md | OK |
| 1307 | formal/GovernanceExit.lean | GovernanceExit.BothChannelsClosed | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1307_GovernanceExit.md | OK |
| 1308 | formal/LockInCapstone.lean | LockInCapstone.individual_channel | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1308_LockInCapstone.md | OK |
| 1309 | formal/ObservableMap.lean | ObservableMap.ModelQuantities | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1309_ObservableMap.md | OK |
| 1310 | formal/ComparativeStaticsCollateral.lean | collateral_statics_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1310_ComparativeStaticsCollateral.md | OK |
| 1311 | formal/ComparativeStaticsConcentration.lean | ComparativeStaticsConcentration.lenderShare | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1311_ComparativeStaticsConcentration.md | OK |
| 1312 | formal/ComparativeStaticsRevaluation.lean | revaluation_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1312_ComparativeStaticsRevaluation.md | OK |
| 1313 | formal/IdentificationLimits.lean | binding_share_one | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1313_IdentificationLimits.md | OK |
| 1314 | formal/ParameterBounds.lean | strict_sign_needs_binding_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1314_ParameterBounds.md | OK |
| 1316 | formal/BridgeCapstone.lean | BridgeCapstone.Status | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1316_BridgeCapstone.md | OK |
| 1317 | formal/CanonicalEconomicState.lean | claims_total_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1317_CanonicalEconomicState.md | OK |
| 1318 | formal/HouseholdOptimalityBinding.lean | equilibrium_household_binding_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1318_HouseholdOptimalityBinding.md | OK |
| 1319 | formal/FirmOperatorJointOptimality.lean | joint_pinned_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1319_FirmOperatorJointOptimality.md | OK |
| 1320 | formal/EndogenousFactorPriceClearing.lean | endogenous_clearing_exists | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1320_EndogenousFactorPriceClearing.md | OK |
| 1321 | formal/DeterministicEndogenousEquilibrium.lean | same_tuple_legs | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1321_DeterministicEndogenousEquilibrium.md | OK |
| 1322 | formal/EconomicallyAdmissibleDomain.lean | admissible_implies_feasible_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1322_EconomicallyAdmissibleDomain.md | OK |
| 1323 | formal/ViabilityAndDomainBounds.lean | supplied_path_bounds_iff_cumulative | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1323_ViabilityAndDomainBounds.md | OK |
| 1324 | formal/WholeDomainSuccessorClosure.lean | equilibrium_from_kernel_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1324_WholeDomainSuccessorClosure.md | OK |
| 1325 | formal/EquilibriumCorrespondenceRegularity.lean | economicBR_values_regular_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1325_EquilibriumCorrespondenceRegularity.md | OK |
| 1326 | formal/FiniteHorizonEndogenousExistence.lean | finite_existence_from_kernel_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1326_FiniteHorizonEndogenousExistence.md | OK |
| 1327 | formal/UniformFiniteHorizonBounds.lean | canonical_uniform_bounds | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1327_UniformFiniteHorizonBounds.md | OK |
| 1328 | formal/IntertemporalBudgetAndTVC.lean | intertemporal_budget | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1328_IntertemporalBudgetAndTVC.md | OK |
| 1329 | formal/FundamentalClaimValuation.lean | fundamental_claim_valuation | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1329_FundamentalClaimValuation.md | OK |
| 1330 | formal/EndogenousStationaryConvergence.lean | endogenous_stationary_converges | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1330_EndogenousStationaryConvergence.md | OK |
| 1331 | formal/InfiniteReproducingEconomy.lean | supplied_infinite_economy_projection_bundle | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1331_InfiniteReproducingEconomy.md | OK |
| 1332 | formal/CompactStochasticCapitalState.lean | compact_stochastic_capital_state | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1332_CompactStochasticCapitalState.md | OK |
| 1333 | formal/InvariantLawRefinementLimit.lean | invariant_law_refinement_limit | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1333_InvariantLawRefinementLimit.md | OK |
| 1334 | formal/PathwiseSolvencyAndRiskSharing.lean | supplied_package_solvency_and_accounting_bundle | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1334_PathwiseSolvencyAndRiskSharing.md | OK |
| 1335 | formal/StochasticHouseholdFirmOptimality.lean | joint_stochastic_optimality | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1335_StochasticHouseholdFirmOptimality.md | OK |
| 1336 | formal/StochasticEndogenousEquilibrium.lean | stochastic_endogenous_equilibrium | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1336_StochasticEndogenousEquilibrium.md | OK |
| 1337 | formal/MarkovPerfectGovernanceExistence.lean | admissible_equilibrium_exists | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1337_MarkovPerfectGovernanceExistence.md | OK |
| 1338 | formal/EndogenousParticipationAndVoting.lean | EndogenousParticipationAndVoting.ParticipationEconomy | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1338_EndogenousParticipationAndVoting.md | OK |
| 1339 | formal/GovernanceProductionFeedback.lean | governed_equilibrium_of_feedback_closure_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1339_GovernanceProductionFeedback.md | OK |
| 1340 | formal/ConstitutionalIntegrityAndSafeguards.lean | constitutional_integrity_headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1340_ConstitutionalIntegrityAndSafeguards.md | OK |
| 1341 | formal/StochasticGovernedEconomy.lean | govKernel_stochastic | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1341_StochasticGovernedEconomy.md | OK |
| 1342 | formal/EconomicEventRecognition.lean | economic_event_recognition | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1342_EconomicEventRecognition.md | OK |
| 1343 | formal/AdversarialEvidenceAndTruth.lean | truth_boundary_one_package | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1343_AdversarialEvidenceAndTruth.md | OK |
| 1344 | formal/StateContingentContractFormation.lean | formation_from_recognised_states | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1344_StateContingentContractFormation.md | OK |
| 1345 | formal/DisputeAppealAndResolution.lean | dispute_to_resolution_path | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1345_DisputeAppealAndResolution.md | OK |
| 1346 | formal/ESCIntegratedSettlementEquilibrium.lean | esc_integrated_settlement_equilibrium | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1346_ESCIntegratedSettlementEquilibrium.md | OK |
| 1347 | formal/MultiSectorProductionNetwork.lean | headline_package | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1347_MultiSectorProductionNetwork.md | OK |
| 1348 | formal/EndogenousFactorAndGoodsPrices.lean | derived_vector_prices | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1348_EndogenousFactorAndGoodsPrices.md | OK |
| 1349 | formal/FirmEntryExitAndCapacity.lean | firm_entry_exit_capacity_headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1349_FirmEntryExitAndCapacity.md | OK |
| 1350 | formal/NetworkClearingAndBottlenecks.lean | clearing_headline_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1350_NetworkClearingAndBottlenecks.md | OK |
| 1351 | formal/ProductiveProjectPortfolioEquilibrium.lean | witness_two_projects | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1351_ProductiveProjectPortfolioEquilibrium.md | OK |
| 1352 | formal/EndogenousWealthDistribution.lean | long_run_distribution_characterisation_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1352_EndogenousWealthDistribution.md | OK |
| 1353 | formal/HeterogeneousHouseholdWelfare.lean | witness_two_types | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1353_HeterogeneousHouseholdWelfare.md | OK |
| 1354 | formal/SocialChoiceAndWelfareCriteria.lean | criteria_disagree_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1354_SocialChoiceAndWelfareCriteria.md | OK |
| 1355 | formal/AccessParticipationAndProtection.lean | access_participation_protection_package | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1355_AccessParticipationAndProtection.md | OK |
| 1356 | formal/DistributionalIncidenceAndLossAllocation.lean | headline_joined | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1356_DistributionalIncidenceAndLossAllocation.md | OK |
| 1357 | formal/UnifiedBoundaryAndFailureAtlas.lean | catalogue_length | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1357_UnifiedBoundaryAndFailureAtlas.md | OK |
| 1358 | formal/ComparativeStaticsAndSensitivity.lean | headline_statics | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1358_ComparativeStaticsAndSensitivity.md | OK |
| 1359 | formal/BenchmarkEconomicModels.lean | headline_benchmarks | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1359_BenchmarkEconomicModels.md | OK |
| 1360 | formal/EmpiricalIdentificationAndCalibration.lean | regime_not_identified_from_observables | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1360_EmpiricalIdentificationAndCalibration.md | OK |
| 1361 | formal/ReproducibleEconomicExperiments.lean | recorded_run_replays_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1361_ReproducibleEconomicExperiments.md | OK |
| 1362 | formal/CanonicalModelArchitecture.lean | witness_1362 | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1362_CanonicalModelArchitecture.md | OK |
| 1363 | formal/GlobalAssumptionAndDependencyAudit.lean | proved_label_transitive_clean | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1363_GlobalAssumptionAndDependencyAudit.md | OK |
| 1364 | formal/FullFormalVerificationFreeze.lean | freeze_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1364_FullFormalVerificationFreeze.md | OK |
| 1365 | formal/EndToEndEconomicCaseStudy.lean | ready_case_field_projection_bundle | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1365_EndToEndEconomicCaseStudy.md | OK |
| 1366 | formal/EndogenousReproducingEconomyRelease.lean | release_synthesis_composed | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1366_EndogenousReproducingEconomyRelease.md | OK |
| 1367 | formal/GeneralProductionTechnology.lean | witness_sqrt | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1367_GeneralProductionTechnology.md | OK |
| 1368 | formal/HeterogeneousFirmTechnology.lean | witness_two_firm | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1368_HeterogeneousFirmTechnology.md | OK |
| 1369 | formal/InputSubstitutionAndComplementarity.lean | cross_demand_response | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1369_InputSubstitutionAndComplementarity.md | OK |
| 1370 | formal/EndogenousInnovationAndRND.lean | witness_concrete | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1370_EndogenousInnovationAndRND.md | OK |
| 1371 | formal/GeneralProductionEquilibrium.lean | equilibrium_package | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1371_GeneralProductionEquilibrium.md | OK |
| 1372 | formal/LifecycleHouseholdEconomy.lean | witness_concrete | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1372_LifecycleHouseholdEconomy.md | OK |
| 1373 | formal/EndogenousHumanCapital.lean | witness_concrete | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1373_EndogenousHumanCapital.md | OK |
| 1374 | formal/LabourSearchAndMatching.lean | witness_concrete | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1374_LabourSearchAndMatching.md | OK |
| 1375 | formal/DemographyAndMigration.lean | witness_concrete | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1375_DemographyAndMigration.md | OK |
| 1376 | formal/IntergenerationalOwnershipReproduction.lean | witness_concrete | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1376_IntergenerationalOwnershipReproduction.md | OK |
| 1377 | formal/RealAndNominalEconomy.lean | witness_concrete | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1377_RealAndNominalEconomy.md | OK |
| 1378 | formal/EndogenousLiquidityDemand.lean | witness_concrete | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1378_EndogenousLiquidityDemand.md | OK |
| 1379 | formal/PaymentMediaAndSettlementEquilibrium.lean | witness_concrete | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1379_PaymentMediaAndSettlementEquilibrium.md | OK |
| 1380 | formal/PriceLevelAndInflationDynamics.lean | witness_concrete | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1380_PriceLevelAndInflationDynamics.md | OK |
| 1381 | formal/DebtIndependentMonetaryEquilibrium.lean | equilibrium_characterisation | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1381_DebtIndependentMonetaryEquilibrium.md | OK |
| 1382 | formal/StateContingentOwnershipContracts.lean | state_contingent_ownership_contracts | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1382_StateContingentOwnershipContracts.md | OK |
| 1383 | formal/FinancialScreeningAndMonitoring.lean | financial_screening_and_monitoring | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1383_FinancialScreeningAndMonitoring.md | OK |
| 1384 | formal/AgencyAndMoralHazardEquilibrium.lean | agency_moral_hazard_equilibrium | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1384_AgencyAndMoralHazardEquilibrium.md | OK |
| 1385 | formal/OwnershipBasedFinancialIntermediation.lean | ownership_based_financial_intermediation | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1385_OwnershipBasedFinancialIntermediation.md | OK |
| 1386 | formal/CompetitiveOwnershipFinanceEquilibrium.lean | competitive_ownership_finance_equilibrium | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1386_CompetitiveOwnershipFinanceEquilibrium.md | OK |
| 1387 | formal/DecentralisedEquilibriumImplementation.lean | decentralised_equilibrium_implementation | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1387_DecentralisedEquilibriumImplementation.md | OK |
| 1388 | formal/EndogenousPriceDiscovery.lean | endogenous_price_discovery | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1388_EndogenousPriceDiscovery.md | OK |
| 1389 | formal/IncentiveCompatibleAllocation.lean | incentive_compatible_allocation | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1389_IncentiveCompatibleAllocation.md | OK |
| 1390 | formal/CoalitionStabilityAndMarketEntry.lean | coalition_stability_and_market_entry | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1390_CoalitionStabilityAndMarketEntry.md | OK |
| 1391 | formal/MarketPlannerEquivalenceAndLimits.lean | market_planner_equivalence_and_limits | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1391_MarketPlannerEquivalenceAndLimits.md | OK |
| 1392 | formal/AggregateEconomicFluctuations.lean | aggregate_economic_fluctuations | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1392_AggregateEconomicFluctuations.md | OK |
| 1393 | formal/BusinessCycleRiskSharing.lean | business_cycle_risk_sharing | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1393_BusinessCycleRiskSharing.md | OK |
| 1394 | formal/SystemicCrisisAndContagion.lean | systemic_crisis_and_contagion | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1394_SystemicCrisisAndContagion.md | OK |
| 1395 | formal/DebtIndependentMacroeconomicStabilisation.lean | debt_independent_macroeconomic_stabilisation | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1395_DebtIndependentMacroeconomicStabilisation.md | OK |
| 1396 | formal/MacroeconomicViabilityAndResilience.lean | macroeconomic_viability_and_resilience | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1396_MacroeconomicViabilityAndResilience.md | OK |
| 1397 | formal/PublicGoodsAndCollectiveInvestment.lean | public_goods_and_collective_investment | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1397_PublicGoodsAndCollectiveInvestment.md | OK |
| 1398 | formal/EndogenousFiscalAndLevySystem.lean | endogenous_fiscal_and_levy_system | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1398_EndogenousFiscalAndLevySystem.md | OK |
| 1399 | formal/ExternalitiesAndCommonResources.lean | externalities_and_common_resources | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1399_ExternalitiesAndCommonResources.md | OK |
| 1400 | formal/NaturalCapitalAndClimateTransition.lean | natural_capital_and_climate_transition | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1400_NaturalCapitalAndClimateTransition.md | OK |
| 1401 | formal/IntergenerationalSocialWelfare.lean | intergenerational_social_welfare | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1401_IntergenerationalSocialWelfare.md | OK |
| 1402 | formal/InternationalTradeAndSpecialisation.lean | international_trade_and_specialisation | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1402_InternationalTradeAndSpecialisation.md | OK |
| 1403 | formal/ExchangeRateAndCurrencyEquilibrium.lean | exchange_rate_and_currency_equilibrium | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1403_ExchangeRateAndCurrencyEquilibrium.md | OK |
| 1404 | formal/CrossBorderOwnershipAndSettlement.lean | cross_border_ownership_and_settlement | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1404_CrossBorderOwnershipAndSettlement.md | OK |
| 1405 | formal/SovereignAndCurrencyRisk.lean | sovereign_and_currency_risk | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1405_SovereignAndCurrencyRisk.md | OK |
| 1406 | formal/OpenEconomyProductiveEquilibrium.lean | open_economy_productive_equilibrium | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1406_OpenEconomyProductiveEquilibrium.md | OK |
| 1407 | formal/ObservableImplicationsOfOwnershipEconomies.lean | observable_implications_of_ownership_economies | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1407_ObservableImplicationsOfOwnershipEconomies.md | OK |
| 1408 | formal/StructuralIdentificationAndCalibration.lean | structural_identification_and_calibration | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1408_StructuralIdentificationAndCalibration.md | OK |
| 1409 | formal/InstitutionalEconomicEvidenceDataset.lean | institutional_economic_evidence_dataset | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1409_InstitutionalEconomicEvidenceDataset.md | OK |
| 1410 | formal/ComparativeFinancialArchitecture.lean | comparative_financial_architecture | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1410_ComparativeFinancialArchitecture.md | OK |
| 1411 | formal/OutOfSampleEconomicValidation.lean | out_of_sample_economic_validation | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1411_OutOfSampleEconomicValidation.md | OK |
| 1412 | formal/ComparativeConstitutionalEconomics.lean | comparative_constitutional_economics | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1412_ComparativeConstitutionalEconomics.md | OK |
| 1413 | formal/LegalContractEnforceabilityFramework.lean | legal_contract_enforceability_framework | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1413_LegalContractEnforceabilityFramework.md | OK |
| 1414 | formal/OperationalIntegrityAndAdversarialResilience.lean | operational_integrity_and_adversarial_resilience | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1414_OperationalIntegrityAndAdversarialResilience.md | OK |
| 1415 | formal/ProductiveFinanceTransitionPilots.lean | productive_finance_transition_pilots | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1415_ProductiveFinanceTransitionPilots.md | OK |
| 1416 | formal/GeneralProductiveOwnershipTheoryRelease.lean | release_record_gap_arithmetic | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1416_GeneralProductiveOwnershipTheoryRelease.md | OK |
| 1417 | formal/AIProductiveCapital.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1417_AIProductiveCapital.md | OK |
| 1418 | formal/HumanMachineTaskSubstitution.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1418_HumanMachineTaskSubstitution.md | OK |
| 1419 | formal/EndogenousAutomationChoice.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1419_EndogenousAutomationChoice.md | OK |
| 1420 | formal/LabourShareTransition.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1420_LabourShareTransition.md | OK |
| 1421 | formal/ZeroHumanLabourProduction.lean | headline_bridge | H1 | PROVED | not stated | PROVED | docs/stages/1421_ZeroHumanLabourProduction.md | OK |
| 1422 | formal/AutonomousCapitalInvestment.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1422_AutonomousCapitalInvestment.md | OK |
| 1423 | formal/MachineMaintenanceAndDepreciation.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1423_MachineMaintenanceAndDepreciation.md | OK |
| 1424 | formal/AutonomousEnergyAndComputeSupply.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1424_AutonomousEnergyAndComputeSupply.md | OK |
| 1425 | formal/AutonomousCapitalFinancing.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1425_AutonomousCapitalFinancing.md | OK |
| 1426 | formal/SelfReproducingAutonomousProduction.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1426_SelfReproducingAutonomousProduction.md | OK |
| 1427 | formal/HouseholdIncomeWithoutWages.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1427_HouseholdIncomeWithoutWages.md | OK |
| 1428 | formal/OwnershipDividendDistribution.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1428_OwnershipDividendDistribution.md | OK |
| 1429 | formal/UniversalProductiveOwnership.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1429_UniversalProductiveOwnership.md | OK |
| 1430 | formal/NonEmploymentHouseholdEquilibrium.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1430_NonEmploymentHouseholdEquilibrium.md | OK |
| 1431 | formal/PostWageFiniteEquilibrium.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1431_PostWageFiniteEquilibrium.md | OK |
| 1432 | formal/AutonomousCapitalOwnershipDynamics.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1432_AutonomousCapitalOwnershipDynamics.md | OK |
| 1433 | formal/OwnershipConcentrationUnderAutomation.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1433_OwnershipConcentrationUnderAutomation.md | OK |
| 1434 | formal/EndogenousOwnershipExpansion.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1434_EndogenousOwnershipExpansion.md | OK |
| 1435 | formal/IntergenerationalProductiveOwnership.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1435_IntergenerationalProductiveOwnership.md | OK |
| 1436 | formal/StableBroadBasedOwnership.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1436_StableBroadBasedOwnership.md | OK |
| 1437 | formal/PostWageAggregateDemand.lean | post_wage_aggregate_demand | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1437_PostWageAggregateDemand.md | OK |
| 1438 | formal/OwnershipIncomeAndMarketClearing.lean | ownership_income_and_market_clearing | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1438_OwnershipIncomeAndMarketClearing.md | OK |
| 1439 | formal/DistributionDemandStability.lean | distribution_demand_stability | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1439_DistributionDemandStability.md | OK |
| 1440 | formal/LiquidityWithoutEmploymentIncome.lean | liquidity_without_employment_income | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1440_LiquidityWithoutEmploymentIncome.md | OK |
| 1441 | formal/PostWageGeneralEquilibrium.lean | supplied_good_set_bridge_corollary | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1441_PostWageGeneralEquilibrium.md | OK |
| 1442 | formal/AutomationTransitionPath.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1442_AutomationTransitionPath.md | OK |
| 1443 | formal/WageToOwnershipIncomeTransition.lean | wage_to_ownership_income_transition | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1443_WageToOwnershipIncomeTransition.md | OK |
| 1444 | formal/PostWageCapitalAccumulation.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1444_PostWageCapitalAccumulation.md | OK |
| 1445 | formal/PostWageInfiniteReproduction.lean | post_wage_infinite_reproduction | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1445_PostWageInfiniteReproduction.md | OK |
| 1446 | formal/PostWageDynamicEquilibriumCapstone.lean | supplied_infinite_economy_bridge_corollary | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1446_PostWageDynamicEquilibriumCapstone.md | OK |
| 1447 | formal/ConcentratedPrivateOwnershipRegime.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1447_ConcentratedPrivateOwnershipRegime.md | OK |
| 1448 | formal/UniversalOwnershipRegime.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1448_UniversalOwnershipRegime.md | OK |
| 1449 | formal/PublicProductiveCapitalRegime.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1449_PublicProductiveCapitalRegime.md | OK |
| 1450 | formal/MixedOwnershipRegime.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1450_MixedOwnershipRegime.md | OK |
| 1451 | formal/InstitutionalDistributionComparison.lean | same_economy_shadow_rate_corollary | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1451_InstitutionalDistributionComparison.md | OK |
| 1452 | formal/AutonomousProductionEventRecognition.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1452_AutonomousProductionEventRecognition.md | OK |
| 1453 | formal/MachineAssetOwnershipAndClaims.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1453_MachineAssetOwnershipAndClaims.md | OK |
| 1454 | formal/AutonomousContractFormation.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1454_AutonomousContractFormation.md | OK |
| 1455 | formal/AutonomousEvidenceAndAccountability.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1455_AutonomousEvidenceAndAccountability.md | OK |
| 1456 | formal/PostWageESCSettlementEquilibrium.lean | supplied_esc_bridge_corollary | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1456_PostWageESCSettlementEquilibrium.md | OK |
| 1457 | formal/PostWageOwnershipGovernance.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1457_PostWageOwnershipGovernance.md | OK |
| 1458 | formal/AutonomousProductionSystemicRisk.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1458_AutonomousProductionSystemicRisk.md | OK |
| 1459 | formal/PostWageDistributionalViability.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1459_PostWageDistributionalViability.md | OK |
| 1460 | formal/AutonomousEconomyCrisisRecovery.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1460_AutonomousEconomyCrisisRecovery.md | OK |
| 1461 | formal/PostWageConstitutionalEquilibrium.lean | supplied_constitutional_bridge_corollary | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1461_PostWageConstitutionalEquilibrium.md | OK |
| 1462 | formal/PostWageEconomicIdentification.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1462_PostWageEconomicIdentification.md | OK |
| 1465 | formal/PostWageFormalTheoryCapstone.lean | headline_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1465_PostWageFormalTheoryCapstone.md | OK |
| 1467 | formal/CanonicalFormulaState.lean | CanonicalFormulaState.MeasuredComponents | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1467_CanonicalFormulaState.md | OK |
| 1468 | formal/DerivedDecisionArchitecture.lean | DerivedDecisionArchitecture.JointComponents | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1468_DerivedDecisionArchitecture.md | OK |
| 1469 | formal/AssembledTransition.lean | AssembledTransition.LayerErrors | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1469_AssembledTransition.md | OK |
| 1470 | formal/ViabilityKernelNonempty.lean | ViabilityKernelNonempty.KernelMargins | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1470_ViabilityKernelNonempty.md | OK |
| 1471 | formal/BufferDistance.lean | BufferDistance.bufferDistance | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1471_BufferDistance.md | OK |
| 1472 | formal/RegimeComparisonKernel.lean | RegimeComparisonKernel.RegimeMargins | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1472_RegimeComparisonKernel.md | OK |
| 1473 | formal/ValuationDetachment.lean | ValuationDetachment.detachment | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1473_ValuationDetachment.md | OK |
| 1474 | formal/ReconciliationDelay.lean | ReconciliationDelay.delayDetachment | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1474_ReconciliationDelay.md | OK |
| 1475 | formal/AuditReconciliation.lean | AuditReconciliation.auditedDetachment | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1475_AuditReconciliation.md | OK |
| 1476 | formal/UpstreamRedesignKernel.lean | UpstreamRedesignKernel.redesignedMargin | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1476_UpstreamRedesignKernel.md | OK |
| 1477 | formal/ContestabilityKernel.lean | ContestabilityKernel.contestedError | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1477_ContestabilityKernel.md | OK |
| 1478 | formal/SwitchableUpkeepKernel.lean | SwitchableUpkeepKernel.switchableUpkeep | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1478_SwitchableUpkeepKernel.md | OK |
| 1479 | formal/SparseOrganArchitecture.lean | SparseOrganArchitecture.OrganWeights | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1479_SparseOrganArchitecture.md | OK |
| 1480 | formal/SpotlightAllocation.lean | SpotlightAllocation.allocatedAmount | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1480_SpotlightAllocation.md | OK |
| 1481 | formal/BrakeDelay.lean | BrakeDelay.brakeDelayCost | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1481_BrakeDelay.md | OK |
| 1482 | formal/SkinBoundary.lean | SkinBoundary.netInflux | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1482_SkinBoundary.md | OK |
| 1483 | formal/WatcherAudit.lean | WatcherAudit.watcherRepair | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1483_WatcherAudit.md | OK |
| 1484 | formal/NestedKernelGeometry.lean | NestedKernelGeometry.crossoverGap | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1484_NestedKernelGeometry.md | OK |
| 1485 | formal/OwnershipCommonShock.lean | OwnershipCommonShock.ownershipLoss | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1485_OwnershipCommonShock.md | OK |
| 1486 | formal/ClaimConversionPower.lean | ClaimConversionPower.PowerLevels | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1486_ClaimConversionPower.md | OK |
| 1487 | formal/GatekeeperConversion.lean | GatekeeperConversion.lifecycleMargin | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1487_GatekeeperConversion.md | OK |
| 1488 | formal/InstitutionalPowerMeasure.lean | InstitutionalPowerMeasure.institutionalPowerMeasure | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1488_InstitutionalPowerMeasure.md | OK |
| 1489 | formal/FormulaIdentification.lean | FormulaIdentification.identificationGap | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1489_FormulaIdentification.md | OK |
| 1490 | formal/SimplerBaselineComparison.lean | SimplerBaselineComparison.baselineAdvantage | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1490_SimplerBaselineComparison.md | OK |
| 1491 | formal/PreregisteredFalsifier.lean | PreregisteredFalsifier.falsificationMargin | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1491_PreregisteredFalsifier.md | OK |
| 1492 | formal/HoldoutDiscipline.lean | pass_adjusted_pass_level | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1492_HoldoutDiscipline.md | OK |
| 1493 | formal/PersistencePrediction.lean | remaining_nonneg | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1493_PersistencePrediction.md | OK |
| 1494 | formal/DetachmentPrediction.lean | detachment_le_of_delay | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1494_DetachmentPrediction.md | OK |
| 1495 | formal/KernelEnlargementPrediction.lean | strict_enlargement | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1495_KernelEnlargementPrediction.md | OK |
| 1496 | formal/OWRVFormulaBridge.lean | OWRVFormulaBridge.upkeep_split | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1496_OWRVFormulaBridge.md | OK |
| 1497 | formal/EconomicFormulaBridge.lean | reserve_le_componentSum | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1497_EconomicFormulaBridge.md | OK |
| 1498 | formal/PostWageFormulaBridge.lean | postWageIncome_ge_floor | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1498_PostWageFormulaBridge.md | OK |
| 1499 | formal/TEERFormulaBridge.lean | surplus_nonneg | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1499_TEERFormulaBridge.md | OK |
| 1500 | formal/StochasticFormulaKernel.lean | stochastic_scalar | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1500_StochasticFormulaKernel.md | OK |
| 1501 | formal/GovernanceFormulaKernel.lean | feasible_transport | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1501_GovernanceFormulaKernel.md | OK |
| 1502 | formal/ComputeFormulaState.lean | half_le_computeShare | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1502_ComputeFormulaState.md | OK |
| 1503 | formal/InfiniteFormulaSurvival.lean | halvingBuffer_pos_le | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1503_InfiniteFormulaSurvival.md | OK |
| 1504 | formal/BoundaryCrisisGap.lean | BoundaryCrisisGap.crisisGap | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1504_BoundaryCrisisGap.md | OK |
| 1505 | formal/ReflexiveGamma.lean | iterate_gain_of_strict | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1505_ReflexiveGamma.md | OK |
| 1506 | formal/EmergenceIteration.lean | emergenceGain_pos_of_strict | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1506_EmergenceIteration.md | OK |
| 1507 | formal/MeaningValuation.lean | MeaningValuation.meaningValue | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1507_MeaningValuation.md | OK |
| 1508 | formal/IntelligenceCompression.lean | one_le_compressionRatio | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1508_IntelligenceCompression.md | OK |
| 1509 | formal/AgencyUpstream.lean | upstreamSaving_pos | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1509_AgencyUpstream.md | OK |
| 1510 | formal/LedgerContestability.lean | LedgerContestability.doorTotal | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1510_LedgerContestability.md | OK |
| 1511 | formal/FormulaCapstoneFinite.lean | finite_assembly | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1511_FormulaCapstoneFinite.md | OK |
| 1512 | formal/FormulaCapstoneInfinite.lean | all_horizons_of_nonneg | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1512_FormulaCapstoneInfinite.md | OK |
| 1513 | formal/FormulaNegativeAtlas.lean | negative_atlas_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1513_FormulaNegativeAtlas.md | OK |
| 1514 | formal/FormulaEmpiricalGate.lean | FormulaEmpiricalGate.empiricalGate | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1514_FormulaEmpiricalGate.md | OK |
| 1515 | formal/FormulaReleaseGate.lean | FormulaReleaseGate.releaseGate | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1515_FormulaReleaseGate.md | OK |
| 1516 | formal/FullFormulaCapstone.lean | full_assembly | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1516_FullFormulaCapstone.md | OK |
| 1517 | formal/EconomicActorOntology.lean | EconomicActorOntology.ActorLedger | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1517_EconomicActorOntology.md | OK |
| 1518 | formal/ProductiveAssetOntology.lean | ProductiveAssetOntology.AssetLedger | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1518_ProductiveAssetOntology.md | OK |
| 1519 | formal/CanonicalEconomicStateTEEROntology.lean | CanonicalEconomicStateTEEROntology.supplied_bundle_projection | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1519_CanonicalEconomicStateTEEROntology.md | OK |
| 1520 | formal/EconomicActionAndEventSeparation.lean | EconomicActionAndEventSeparation.SeparationLedger | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1520_EconomicActionAndEventSeparation.md | OK |
| 1521 | formal/OwnershipRightsOntology.lean | OwnershipRightsOntology.RightsLedger | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1521_OwnershipRightsOntology.md | OK |
| 1522 | formal/ContractualClaimOntology.lean | ContractualClaimOntology.ClaimLedger | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1522_ContractualClaimOntology.md | OK |
| 1523 | formal/InstitutionalRuleOntology.lean | hlink_drop_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1523_InstitutionalRuleOntology.md | OK |
| 1524 | formal/FinancialStockOntology.lean | FinancialStockOntology.StockLedger | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1524_FinancialStockOntology.md | OK |
| 1525 | formal/EconomicTransitionSemantics.lean | EconomicTransitionSemantics.TransitionLedger | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1525_EconomicTransitionSemantics.md | OK |
| 1526 | formal/TwoSectorTwoOwnerReferenceEconomy.lean | TwoSectorTwoOwnerReferenceEconomy.ReferenceEconomy | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1526_TwoSectorTwoOwnerReferenceEconomy.md | OK |
| 1527 | formal/TwoSectorProductionTechnology.lean | hlink_drop_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1527_TwoSectorProductionTechnology.md | OK |
| 1528 | formal/InputOutputRequirementMatrix.lean | InputOutputRequirementMatrix.headline | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1528_InputOutputRequirementMatrix.md | OK |
| 1529 | formal/ProductiveCapacityConstraints.lean | ProductiveCapacityConstraints.CapacityLedger | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1529_ProductiveCapacityConstraints.md | OK |
| 1530 | formal/MaterialBalanceEquilibrium.lean | ha_drop_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1530_MaterialBalanceEquilibrium.md | OK |
| 1531 | formal/EndogenousCapitalDepreciation.lean | EndogenousCapitalDepreciation.DepreciationLedger | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1531_EndogenousCapitalDepreciation.md | OK |
| 1532 | formal/MaintenanceAndReplacementProduction.lean | hlink_drop_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1532_MaintenanceAndReplacementProduction.md | OK |
| 1533 | formal/InvestmentGoodsConversion.lean | InvestmentGoodsConversion.ConversionLedger | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1533_InvestmentGoodsConversion.md | OK |
| 1534 | formal/JointCapitalReplacementEquilibrium.lean | JointCapitalReplacementEquilibrium.JointReplacement | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1534_JointCapitalReplacementEquilibrium.md | OK |
| 1535 | formal/PhysicalReproductionExistence.lean | ha0_drop_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1535_PhysicalReproductionExistence.md | OK |
| 1536 | formal/PhysicalViabilityCharacterisation.lean | hall_drop_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1536_PhysicalViabilityCharacterisation.md | OK |
| 1537 | formal/ProductiveOwnershipMatrix.lean | ProductiveOwnershipMatrix.OwnershipMatrixLedger | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1537_ProductiveOwnershipMatrix.md | OK |
| 1538 | formal/OwnershipRightsBundle.lean | OwnershipRightsBundle.BundleLedger | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1538_OwnershipRightsBundle.md | OK |
| 1539 | formal/ResidualControlAllocation.lean | hs_drop_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1539_ResidualControlAllocation.md | OK |
| 1540 | formal/ProductiveIncomeEntitlement.lean | ProductiveIncomeEntitlement.headline | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1540_ProductiveIncomeEntitlement.md | OK |
| 1541 | formal/OwnershipLiabilityAndRiskIncidence.lean | OwnershipLiabilityAndRiskIncidence.LiabilityLedger | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1541_OwnershipLiabilityAndRiskIncidence.md | OK |
| 1542 | formal/OwnershipTransferAndInheritance.lean | OwnershipTransferAndInheritance.sellerAfter | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1542_OwnershipTransferAndInheritance.md | OK |
| 1543 | formal/EndogenousOwnershipIssuance.lean | EndogenousOwnershipIssuance.headline | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1543_EndogenousOwnershipIssuance.md | OK |
| 1544 | formal/OwnershipTransitionFromEconomicEvents.lean | OwnershipTransitionFromEconomicEvents.rightsIncrement | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1544_OwnershipTransitionFromEconomicEvents.md | OK |
| 1545 | formal/OwnershipClaimConsistency.lean | per_person_gap_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1545_OwnershipClaimConsistency.md | OK |
| 1546 | formal/OwnershipReproductionProposition.lean | OwnershipReproductionProposition.shareNext | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1546_OwnershipReproductionProposition.md | OK |
| 1547 | formal/ProductiveEventGeneration.lean | ProductiveEventGeneration.supplied_bundle_projection | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1547_ProductiveEventGeneration.md | OK |
| 1548 | formal/EvidenceRecordAndProvenance.lean | EvidenceRecordAndProvenance.headline | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1548_EvidenceRecordAndProvenance.md | OK |
| 1549 | formal/InstitutionalEventRecognition.lean | InstitutionalEventRecognition.supplied_bundle_projection | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1549_InstitutionalEventRecognition.md | OK |
| 1550 | formal/RecognitionErrorAndContestation.lean | RecognitionErrorAndContestation.contestedError | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1550_RecognitionErrorAndContestation.md | OK |
| 1551 | formal/EventStateTransitionConsistency.lean | unreachable_paid_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1551_EventStateTransitionConsistency.md | OK |
| 1552 | formal/TEERStateContingentContractFormation.lean | TEERStateContingentContractFormation.headline | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1552_TEERStateContingentContractFormation.md | OK |
| 1553 | formal/ContractualClaimFulfilment.lean | ContractualClaimFulfilment.paidAmount | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1553_ContractualClaimFulfilment.md | OK |
| 1554 | formal/ClaimPriorityAndAssetEncumbrance.lean | ClaimPriorityAndAssetEncumbrance.headline | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1554_ClaimPriorityAndAssetEncumbrance.md | OK |
| 1555 | formal/DisputeAppealAndEconomicResolution.lean | DisputeAppealAndEconomicResolution.headline | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1555_DisputeAppealAndEconomicResolution.md | OK |
| 1556 | formal/ESCClaimReconciliation.lean | initial_settled_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1556_ESCClaimReconciliation.md | OK |
| 1557 | formal/HouseholdDecisionCorrespondence.lean | HouseholdDecisionCorrespondence.headline | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1557_HouseholdDecisionCorrespondence.md | OK |
| 1558 | formal/FirmProductionAndInvestmentChoice.lean | FirmProductionAndInvestmentChoice.retainedProfit | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1558_FirmProductionAndInvestmentChoice.md | OK |
| 1559 | formal/SupplierMaintenanceParticipation.lean | SupplierMaintenanceParticipation.supplierNet | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1559_SupplierMaintenanceParticipation.md | OK |
| 1560 | formal/DecentralisedPriceCoordination.lean | DecentralisedPriceCoordination.headline | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1560_DecentralisedPriceCoordination.md | OK |
| 1561 | formal/ContractualCoordinationEquilibrium.lean | ContractualCoordinationEquilibrium.firstGain | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1561_ContractualCoordinationEquilibrium.md | OK |
| 1562 | formal/CooperativeAllocationEquilibrium.lean | CooperativeAllocationEquilibrium.fundingShortfall | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1562_CooperativeAllocationEquilibrium.md | OK |
| 1563 | formal/MultiSectorMarketClearing.lean | MultiSectorMarketClearing.headline | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1563_MultiSectorMarketClearing.md | OK |
| 1564 | formal/InformationAndIncentiveCompatibility.lean | InformationAndIncentiveCompatibility.headline | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1564_InformationAndIncentiveCompatibility.md | OK |
| 1565 | formal/EconomicEquilibriumCorrespondence.lean | EconomicEquilibriumCorrespondence.headline | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1565_EconomicEquilibriumCorrespondence.md | OK |
| 1566 | formal/CoordinationCompatibilityTheorem.lean | CoordinationCompatibilityTheorem.jointSlack | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1566_CoordinationCompatibilityTheorem.md | OK |
| 1567 | formal/IntegratedStockFlowAccounts.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1567_IntegratedStockFlowAccounts.md | OK |
| 1568 | formal/FinancialAssetLiabilityCounterparts.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1568_FinancialAssetLiabilityCounterparts.md | OK |
| 1569 | formal/PaymentInstrumentAndSettlementEquilibrium.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1569_PaymentInstrumentAndSettlementEquilibrium.md | OK |
| 1570 | formal/EndogenousLiquidityAndReserves.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1570_EndogenousLiquidityAndReserves.md | OK |
| 1571 | formal/IntertemporalBudgetConsistency.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1571_IntertemporalBudgetConsistency.md | OK |
| 1572 | formal/OwnershipDebtAndGrantFinancing.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1572_OwnershipDebtAndGrantFinancing.md | OK |
| 1573 | formal/RetainedEarningsAndDistributionChoice.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1573_RetainedEarningsAndDistributionChoice.md | OK |
| 1574 | formal/FinancialClaimNoDoubleCounting.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1574_FinancialClaimNoDoubleCounting.md | OK |
| 1575 | formal/FinancialSolvencyAndEnterpriseResolution.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1575_FinancialSolvencyAndEnterpriseResolution.md | OK |
| 1576 | formal/FinancialViabilityCharacterisation.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1576_FinancialViabilityCharacterisation.md | OK |
| 1577 | formal/InstitutionalStateTransition.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1577_InstitutionalStateTransition.md | OK |
| 1578 | formal/InstitutionalMaintenanceAndCost.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1578_InstitutionalMaintenanceAndCost.md | OK |
| 1579 | formal/EnforcementCapacityAndCompliance.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1579_EnforcementCapacityAndCompliance.md | OK |
| 1580 | formal/CollectiveDecisionAndAmendment.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1580_CollectiveDecisionAndAmendment.md | OK |
| 1581 | formal/GovernancePreferenceAndPayoffEquilibrium.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1581_GovernancePreferenceAndPayoffEquilibrium.md | OK |
| 1582 | formal/OwnershipPowerAndInfluence.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1582_OwnershipPowerAndInfluence.md | OK |
| 1583 | formal/EndogenousInstitutionalRuleEvolution.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1583_EndogenousInstitutionalRuleEvolution.md | OK |
| 1584 | formal/InstitutionalCaptureAndEntrenchment.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1584_InstitutionalCaptureAndEntrenchment.md | OK |
| 1585 | formal/InstitutionalSuccessionAndRecovery.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1585_InstitutionalSuccessionAndRecovery.md | OK |
| 1586 | formal/InstitutionalReproductionProposition.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1586_InstitutionalReproductionProposition.md | OK |
| 1587 | formal/UnifiedReproductiveViabilitySet.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1587_UnifiedReproductiveViabilitySet.md | OK |
| 1588 | formal/EndogenousTransitionCorrespondence.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1588_EndogenousTransitionCorrespondence.md | OK |
| 1589 | formal/JointViabilityInvariance.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1589_JointViabilityInvariance.md | OK |
| 1590 | formal/MaximalReproductiveViabilityKernel.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1590_MaximalReproductiveViabilityKernel.md | OK |
| 1591 | formal/ReproductiveKernelExistence.lean | headline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1591_ReproductiveKernelExistence.md | OK |
| 1592 | formal/InfiniteReproductiveTrajectory.lean | infinite_reproductive_trajectory | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1592_InfiniteReproductiveTrajectory.md | OK |
| 1593 | formal/StationaryReproductiveEquilibrium.lean | stationary_reproductive_equilibrium | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1593_StationaryReproductiveEquilibrium.md | OK |
| 1594 | formal/ReproductiveEquilibriumStability.lean | reproductive_equilibrium_stability | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1594_ReproductiveEquilibriumStability.md | OK |
| 1595 | formal/ReproductiveFeasibilityGapTheorem.lean | reproductive_feasibility_gap_theorem | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1595_ReproductiveFeasibilityGapTheorem.md | OK |
| 1596 | formal/GeneralReproductiveViabilityCapstone.lean | general_reproductive_viability_capstone | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1596_GeneralReproductiveViabilityCapstone.md | OK |
| 1597 | formal/MultiSectorReproductiveEconomy.lean | multi_sector_reproductive_economy | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1597_MultiSectorReproductiveEconomy.md | OK |
| 1598 | formal/HeterogeneousOwnershipAgents.lean | heterogeneous_ownership_agents | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1598_HeterogeneousOwnershipAgents.md | OK |
| 1599 | formal/HumanCapitalAndDemographicReproduction.lean | human_capital_and_demographic_reproduction_margin_projection | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1599_HumanCapitalAndDemographicReproduction.md | OK |
| 1600 | formal/GeneralProductionTechnologyClasses.lean | general_production_technology_classes | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1600_GeneralProductionTechnologyClasses.md | OK |
| 1601 | formal/StochasticReproductiveViability.lean | stochastic_reproductive_viability | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1601_StochasticReproductiveViability.md | OK |
| 1602 | formal/EcologicalAndNaturalCapitalViability.lean | ecological_and_natural_capital_viability | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1602_EcologicalAndNaturalCapitalViability.md | OK |
| 1603 | formal/AutonomousAndAIProductiveCapital.lean | autonomous_and_ai_productive_capital_margin_projection | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1603_AutonomousAndAIProductiveCapital.md | OK |
| 1604 | formal/PostWageDistributionalReproduction.lean | post_wage_distributional_reproduction_margin_projection | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1604_PostWageDistributionalReproduction.md | OK |
| 1605 | formal/ComparativeOwnershipAndFinancialRegimes.lean | comparative_ownership_and_financial_regimes | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1605_ComparativeOwnershipAndFinancialRegimes.md | OK |
| 1606 | formal/GeneralTEERComparativeTheorem.lean | general_teer_comparative_theorem | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1606_GeneralTEERComparativeTheorem.md | OK |
| 1607 | formal/TEERPropositionDependencyMap.lean | teer_proposition_dependency_map | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1607_TEERPropositionDependencyMap.md | OK |
| 1608 | formal/ComparativeTheoryAndLiteratureAudit.lean | comparative_theory_and_literature_audit_margin_projection | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1608_ComparativeTheoryAndLiteratureAudit.md | OK |
| 1609 | formal/ReproductiveEconomyCalibration.lean | reproductive_economy_calibration | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1609_ReproductiveEconomyCalibration.md | OK |
| 1610 | formal/InstitutionalReproductionIdentification.lean | institutional_reproduction_identification | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1610_InstitutionalReproductionIdentification.md | OK |
| 1611 | formal/TEERCadCADExperimentalSystem.lean | teer_cadcad_experimental_system_margin_projection | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1611_TEERCadCADExperimentalSystem.md | OK |
| 1612 | formal/TEERSensitivityAndRobustness.lean | teer_sensitivity_and_robustness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1612_TEERSensitivityAndRobustness.md | OK |
| 1613 | formal/TEERFailureAndBoundaryAtlas.lean | teer_failure_and_boundary_atlas | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1613_TEERFailureAndBoundaryAtlas.md | OK |
| 1614 | formal/IndependentFormalAndEmpiricalAudit.lean | freeze_ready_manifest_projection | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1614_IndependentFormalAndEmpiricalAudit.md | OK |
| 1615 | formal/EndogenousEconomicReproductionFlagshipPaper.lean | release_ready_required_projection | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1615_EndogenousEconomicReproductionFlagshipPaper.md | OK |
| 1616 | formal/GeneralTheoryOfEndogenousEconomicReproductionRelease.lean | release_covered_projection | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1616_GeneralTheoryOfEndogenousEconomicReproductionRelease.md | OK |
| 1617 | formal/JointEquilibriumTuple.lean | joint_tuple_of_endogenous_equilibrium | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1617_JointEquilibriumTuple.md | OK |
| 1618 | formal/SuppliedPrimitiveAudit1028.lean | supplied_primitives_not_pinned_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1618_SuppliedPrimitiveAudit1028.md | OK |
| 1620 | formal/FirmBestResponseCorrespondence.lean | firm_best_response_coordinates_supplied_bundle | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1620_FirmBestResponseCorrespondence.md | OK |
| 1621 | formal/IssuanceAndOwnershipCorrespondence.lean | issuance_and_ownership_coordinates_supplied_bundle | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1621_IssuanceAndOwnershipCorrespondence.md | OK |
| 1622 | formal/MarketClearingResidualMap.lean | market_clearing_residual_map_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1622_MarketClearingResidualMap.md | OK |
| 1623 | formal/FinanceInstitutionConsistencyMap.lean | finance_institution_consistency_map_supplied_bundle | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1623_FinanceInstitutionConsistencyMap.md | OK |
| 1624 | formal/JointDomainCompactConvex.lean | stock_mem_earnedCap | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1624_JointDomainCompactConvex.md | OK |
| 1626 | formal/SubsystemSolutionsNeedNotCompose.lean | subsystem_solutions_need_not_compose_NEGATIVE | H1 | NEGATIVE | not stated | NEGATIVE | docs/stages/1626_SubsystemSolutionsNeedNotCompose.md | OK |
| 1628 | formal/EndogenousNonLabourIncome.lean | dated_nonlabour_income_is_dividend_plus_transfers_supplied_bundle | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1628_EndogenousNonLabourIncome.md | OK |
| 1629 | formal/TransitionSavingRule1117Bridge.lean | transition_saving_rule_budget_and_aggregate_supplied_bundle | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1629_TransitionSavingRule1117Bridge.md | OK |
| 1630 | formal/DerivedHouseholdSavingFractions.lean | saving_fractions_at_supplied_kappa_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1630_DerivedHouseholdSavingFractions.md | OK |
| 1631 | formal/DerivedAggregateSavingShare.lean | derived_aggregate_saving_share_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1631_DerivedAggregateSavingShare.md | OK |
| 1632 | formal/JointConsumptionLabourPortfolio.lean | joint_argmax_of_compatibility | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1632_JointConsumptionLabourPortfolio.md | OK |
| 1634 | formal/EulerSupergradientExistence.lean | crra_planner_is_equilibrium_derived | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1634_EulerSupergradientExistence.md | OK |
| 1635 | formal/HeterogeneousPatienceHouseholdClosure.lean | heterogeneous_patience_household_bridge_supplied_bundle | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1635_HeterogeneousPatienceHouseholdClosure.md | OK |
| 1636 | formal/HouseholdClosureFixedPoint.lean | household_closure_at_supplied_kappa | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1636_HouseholdClosureFixedPoint.md | OK |
| 1637 | formal/EndogenousInvestmentDemand.lean | endogenous_investment_demand_coordinates_supplied_bundle | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1637_EndogenousInvestmentDemand.md | OK |
| 1638 | formal/IssuanceSupplyFromSaving.lean | issuance_supply_at_supplied_saving_identity_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1638_IssuanceSupplyFromSaving.md | OK |
| 1640 | formal/OwnershipTransitionJoint.lean | next_distribution_joint | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1640_OwnershipTransitionJoint.md | OK |
| 1641 | formal/DividendWageDerivationJoint.lean | dividend_wage_from_one_state_supplied_bundle | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1641_DividendWageDerivationJoint.md | OK |
| 1643 | formal/EndogenousPriceClearingJoint.lean | endogenous_price_clearing_joint | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1643_EndogenousPriceClearingJoint.md | OK |
| 1644 | formal/StockFlowSolvencyJoint.lean | stock_flow_solvency_joint | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1644_StockFlowSolvencyJoint.md | OK |
| 1645 | formal/RetainedEarningsDistributionJoint.lean | retained_distribution_joint_supplied_bundle | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1645_RetainedEarningsDistributionJoint.md | OK |
| 1646 | formal/FirmIssuanceOwnershipFixedPoint.lean | firm_issuance_ownership_at_supplied_settlement_join | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1646_FirmIssuanceOwnershipFixedPoint.md | OK |
| 1647 | formal/FiniteHorizonJointEquilibrium.lean | finite_horizon_joint_equilibrium_supplied_bundle | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1647_FiniteHorizonJointEquilibrium.md | OK |
| 1648 | formal/InfiniteHorizonJointLimit.lean | infinite_horizon_joint_limit | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1648_InfiniteHorizonJointLimit.md | OK |
| 1649 | formal/StationaryJointEndogenousEquilibrium.lean | stationary_joint_recovers_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1649_StationaryJointEndogenousEquilibrium.md | OK |
| 1650 | formal/TransitionJointEquilibriumPath.lean | transition_joint_equilibrium_path_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1650_TransitionJointEquilibriumPath.md | OK |
| 1651 | formal/JointEquilibriumUniquenessConditions.lean | joint_uniqueness_conditions_supplied_bundle | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1651_JointEquilibriumUniquenessConditions.md | OK |
| 1652 | formal/JointEquilibriumMultiplicityNegative.lean | joint_multiplicity_negative | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1652_JointEquilibriumMultiplicityNegative.md | OK |
| 1653 | formal/EquilibriumSelectionViabilityKernel.lean | joint_equilibrium_selected_iff_kernel | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1653_EquilibriumSelectionViabilityKernel.md | OK |
| 1654 | formal/JointEquilibriumStability.lean | joint_equilibrium_stability | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1654_JointEquilibriumStability.md | OK |
| 1656 | formal/JointEndogenousEquilibriumCapstone.lean | joint_endogenous_equilibrium_capstone_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1656_JointEndogenousEquilibriumCapstone.md | OK |
| 1657 | formal/GovernanceInsideJointEquilibrium.lean | governance_inside_joint_equilibrium | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1657_GovernanceInsideJointEquilibrium.md | OK |
| 1658 | formal/ClaimConversionPowerJoint.lean | claim_conversion_power_at_equilibrium | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1658_ClaimConversionPowerJoint.md | OK |
| 1659 | formal/ContestabilityEquilibriumBoundary.lean | contestability_equilibrium_boundary | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1659_ContestabilityEquilibriumBoundary.md | OK |
| 1660 | formal/MultiSectorJointEquilibrium.lean | multi_sector_joint_equilibrium_bridge_supplied_bundle | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1660_MultiSectorJointEquilibrium.md | OK |
| 1661 | formal/HeterogeneousJointEquilibrium.lean | heterogeneous_joint_equilibrium_composition_supplied_bundle | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1661_HeterogeneousJointEquilibrium.md | OK |
| 1662 | formal/PostWageJointEquilibriumRegime.lean | post_wage_regime_restriction | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1662_PostWageJointEquilibriumRegime.md | OK |
| 1664 | formal/JointEquilibriumIdentification.lean | joint_equilibrium_falsifiable_predictions | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1664_JointEquilibriumIdentification.md | OK |
| 1665 | formal/JointEquilibriumFlagshipTheorem.lean | joint_equilibrium_flagship_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1665_JointEquilibriumFlagshipTheorem.md | OK |
| 1667 | formal/SuppliedMapAuditClosure.lean | supplied_map_not_pinned_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1667_SuppliedMapAuditClosure.md | OK |
| 1668 | formal/KappaFromEulerBudget.lean | kappa_from_euler_budget_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1668_KappaFromEulerBudget.md | OK |
| 1669 | formal/MFromDividendsOwnership.lean | m_from_dividends_ownership_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1669_MFromDividendsOwnership.md | OK |
| 1670 | formal/SAggregateDerived.lean | s_aggregate_derived_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1670_SAggregateDerived.md | OK |
| 1671 | formal/TransitionLabourDividends.lean | transition_labour_dividends_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1671_TransitionLabourDividends.md | OK |
| 1672 | formal/ReturnsGeneratedNotSupplied.lean | returns_generated_not_supplied_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1672_ReturnsGeneratedNotSupplied.md | OK |
| 1673 | formal/IssuanceFedByDerivedSaving.lean | issuance_fed_by_derived_saving_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1673_IssuanceFedByDerivedSaving.md | OK |
| 1674 | formal/OwnershipSuccessorDerivedKappa.lean | ownership_successor_derived_kappa_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1674_OwnershipSuccessorDerivedKappa.md | OK |
| 1675 | formal/ClearingWithDerivedIncomes.lean | clearing_with_derived_incomes_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1675_ClearingWithDerivedIncomes.md | OK |
| 1676 | formal/ClosureGateObstruction.lean | second_type_drop_NEGATIVE | H1 | NEGATIVE | not stated | NEGATIVE | docs/stages/1676_ClosureGateObstruction.md | OK |
| 1677 | formal/PatienceScaleInvariance.lean | saveStep_scale_invariant | H1 | PROVED | not stated | PROVED | docs/stages/1677_PatienceScaleInvariance.md | OK |
| 1678 | formal/NormalisationIdentification.lean | normalised_unique_in_fibre | H1 | PROVED | not stated | PROVED | docs/stages/1678_NormalisationIdentification.md | OK |
| 1679 | formal/KappaIdentificationConditions.lean | kappa_identified | H1 | PROVED | not stated | PROVED | docs/stages/1679_KappaIdentificationConditions.md | OK |
| 1680 | formal/SupergradientConcaveInterior.lean | concave_interior_supergradient_exists | H1 | PROVED | not stated | PROVED | docs/stages/1680_SupergradientConcaveInterior.md | OK |
| 1681 | formal/BoundarySupergradientNegative.lean | BoundarySupergradientNegative.witness_concrete | H3 | PROVED | not stated | PROVED | docs/stages/1681_BoundarySupergradientNegative.md | OK |
| 1682 | formal/CrraGeneralSigma.lean | crra_supergradient_general | H1 | PROVED | not stated | PROVED | docs/stages/1682_CrraGeneralSigma.md | OK |
| 1683 | formal/LogLimit.lean | crra_tendsto_log | H1 | PROVED | not stated | PROVED | docs/stages/1683_LogLimit.md | OK |
| 1684 | formal/TransversalityDerived.lean | transversality_derived_on_tuple | H1 | PROVED | not stated | PROVED | docs/stages/1684_TransversalityDerived.md | OK |
| 1685 | formal/Decentralisation1119Discharged.lean | decentralisation_derived | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1685_Decentralisation1119Discharged.md | OK |
| 1686 | formal/IdentificationSupergradientGate.lean | m47_gate_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1686_IdentificationSupergradientGate.md | OK |
| 1687 | formal/Scarcity1320Compose.lean | scarcity_clearing_exists | H1 | PROVED | not stated | PROVED | docs/stages/1687_Scarcity1320Compose.md | OK |
| 1688 | formal/SlackBindingDisjunction.lean | slack_xor_binding | H1 | PROVED | not stated | PROVED | docs/stages/1688_SlackBindingDisjunction.md | OK |
| 1689 | formal/FactorPricesDerived.lean | factor_prices_derived | H1 | PROVED | not stated | PROVED | docs/stages/1689_FactorPricesDerived.md | OK |
| 1690 | formal/PriceDiscoveryFixedPoint.lean | clearing_is_unique_fixed_point | H1 | PROVED | not stated | PROVED | docs/stages/1690_PriceDiscoveryFixedPoint.md | OK |
| 1691 | formal/MultiplicityBoundary1283.lean | multiplicity_boundary | H1 | PROVED | not stated | PROVED | docs/stages/1691_MultiplicityBoundary1283.md | OK |
| 1692 | formal/WalrasClearingDerivedIncomes.lean | walras_clearing_derived_incomes | H1 | PROVED | not stated | PROVED | docs/stages/1692_WalrasClearingDerivedIncomes.md | OK |
| 1693 | formal/ComputePriceGeneral.lean | compute_price_general | H1 | PROVED | not stated | PROVED | docs/stages/1693_ComputePriceGeneral.md | OK |
| 1694 | formal/OwnershipPriceDividendYield.lean | ownership_price_yield | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1694_OwnershipPriceDividendYield.md | OK |
| 1695 | formal/PriceViabilityJoin.lean | price_viability_join_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1695_PriceViabilityJoin.md | OK |
| 1696 | formal/PriceGate.lean | m48_gate_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1696_PriceGate.md | OK |
| 1697 | formal/DeterministicTupleDegenerateStochastic.lean | deterministic_as_degenerate_stochastic_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1697_DeterministicTupleDegenerateStochastic.md | OK |
| 1698 | formal/Markov1118Joint.lean | markov1118_joint_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1698_Markov1118Joint.md | OK |
| 1699 | formal/PartialDepreciationStochasticJoint.lean | partial_depreciation_stochastic_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1699_PartialDepreciationStochasticJoint.md | OK |
| 1700 | formal/PathIdentification1650.lean | headline_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1700_PathIdentification1650.md | OK |
| 1701 | formal/RetainedEarningsDerivedRule.lean | retained_earnings_derived_rule_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1701_RetainedEarningsDerivedRule.md | OK |
| 1702 | formal/InstitutionalSelectionDerived.lean | institutional_selection_derived_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1702_InstitutionalSelectionDerived.md | OK |
| 1703 | formal/GovernanceP9Coordinates.lean | governance_p9_coordinates_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1703_GovernanceP9Coordinates.md | OK |
| 1704 | formal/ContestabilityInTuple.lean | headline_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1704_ContestabilityInTuple.md | OK |
| 1705 | formal/InfiniteViabilityStochastic.lean | infinite_viability_stochastic_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1705_InfiniteViabilityStochastic.md | OK |
| 1706 | formal/StochasticInstitutionsGate.lean | stochastic_institutions_gate_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1706_StochasticInstitutionsGate.md | OK |
| 1707 | formal/CommonCorrespondence.lean | common_correspondence_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1707_CommonCorrespondence.md | OK |
| 1708 | formal/JointExistenceKernel.lean | joint_existence_kernel_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1708_JointExistenceKernel.md | OK |
| 1709 | formal/UniquenessMultiplicity.lean | uniqueness_multiplicity_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1709_UniquenessMultiplicity.md | OK |
| 1710 | formal/Original1028Instantiation.lean | original1028_instantiation_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1710_Original1028Instantiation.md | OK |
| 1711 | formal/Compute1656Strengthened.lean | compute1656_strengthened_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1711_Compute1656Strengthened.md | OK |
| 1712 | formal/SuppliedDerivedFinalAudit.lean | supplied_derived_final_audit_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1712_SuppliedDerivedFinalAudit.md | OK |
| 1713 | formal/NegativeAtlas.lean | negative_atlas | H1 | PROVED | not stated | PROVED | docs/stages/1713_NegativeAtlas.md | OK |
| 1714 | formal/WitnessPanel.lean | witness_panel | H1 | PROVED | not stated | PROVED | docs/stages/1714_WitnessPanel.md | OK |
| 1715 | formal/ReleaseBridge1665.lean | release_bridge1665_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1715_ReleaseBridge1665.md | OK |
| 1716 | formal/ClosureCapstone.lean | closure_capstone_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1716_ClosureCapstone.md | OK |
| 1717 | formal/UniquenessConditionsJoint.lean | joint_uniqueness_conditions_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1717_UniquenessConditionsJoint.md | OK |
| 1718 | formal/HeterogeneousAgentsJoint.lean | heterogeneous_agents_joint_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1718_HeterogeneousAgentsJoint.md | OK |
| 1719 | formal/EntryExitJoint.lean | entry_exit_joint_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1719_EntryExitJoint.md | OK |
| 1720 | formal/StochasticPartialDepreciationGeneral.lean | stochastic_partial_depreciation_general_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1720_StochasticPartialDepreciationGeneral.md | OK |
| 1721 | formal/GovernanceBallotEquilibrium.lean | governance_ballot_equilibrium_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1721_GovernanceBallotEquilibrium.md | OK |
| 1722 | formal/ESCCanonicalJoin.lean | esc_canonical_join_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1722_ESCCanonicalJoin.md | OK |
| 1723 | formal/MultiSectorDerivedCoordinates.lean | multi_sector_derived_coordinates_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1723_MultiSectorDerivedCoordinates.md | OK |
| 1724 | formal/PostWageDerivedCoordinates.lean | post_wage_derived_coordinates_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1724_PostWageDerivedCoordinates.md | OK |
| 1725 | formal/StabilityConvergenceShareOwnershipPrice.lean | share_tendsto_iff_sstar | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1725_StabilityConvergenceShareOwnershipPrice.md | OK |
| 1726 | formal/TatonnementComputePrice.lean | tatonnement_tendsto_clearing | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1726_TatonnementComputePrice.md | OK |
| 1727 | formal/WelfareSelectionMultiplicityRanking.lean | pareto_ranked_multiplicity | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1727_WelfareSelectionMultiplicityRanking.md | OK |
| 1728 | formal/GateNegativeAtlasUpdate.lean | negative_atlas_update | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1728_GateNegativeAtlasUpdate.md | OK |
| 1729 | formal/ContinuumInvariantLawBridge.lean | invariant_law_refinement_limit | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1729_ContinuumInvariantLawBridge.md | OK |
| 1730 | formal/MoneyBankingSettlement.lean | money_price_return | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1730_MoneyBankingSettlement.md | OK |
| 1731 | formal/OpenEconomyTrade.lean | overall_balances_mirror | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1731_OpenEconomyTrade.md | OK |
| 1732 | formal/DemographicsGenerational.lean | replacement_threshold_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1732_DemographicsGenerational.md | OK |
| 1733 | formal/ResourceClimateConstraints.lean | critical_and_carbon_constraints | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1733_ResourceClimateConstraints.md | OK |
| 1734 | formal/AIAutonomousAgents.lean | ai_agent_income_floor | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1734_AIAutonomousAgents.md | OK |
| 1735 | formal/CalibrationIdentification.lean | calibration_bounds_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1735_CalibrationIdentification.md | OK |
| 1736 | formal/MeasurementDataBridge.lean | coverage_and_reproduction | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1736_MeasurementDataBridge.md | OK |
| 1737 | formal/ComplexityImplementation.lean | certified_bounds_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1737_ComplexityImplementation.md | OK |
| 1738 | formal/ScopeGateNegative.lean | headline_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1738_ScopeGateNegative.md | OK |
| 1739 | formal/GeneralUtilityClass.lean | general_utility_household_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1739_GeneralUtilityClass.md | OK |
| 1740 | formal/GeneralProduction.lean | general_production_exhaustion_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1740_GeneralProduction.md | OK |
| 1741 | formal/GeneralDepreciation.lean | general_depreciation_golden_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1741_GeneralDepreciation.md | OK |
| 1742 | formal/GeneralShocks.lean | general_shocks_clearing_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1742_GeneralShocks.md | OK |
| 1743 | formal/GeneralGovernance.lean | general_governance_exists_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1743_GeneralGovernance.md | OK |
| 1744 | formal/GeneralOwnershipRights.lean | general_ownership_rights_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1744_GeneralOwnershipRights.md | OK |
| 1745 | formal/GeneralPriceSystem.lean | general_price_exists_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1745_GeneralPriceSystem.md | OK |
| 1746 | formal/GeneralViabilityKernel.lean | general_viability_kernel_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1746_GeneralViabilityKernel.md | OK |
| 1747 | formal/RegimeComparisonAtlas.lean | headline_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1747_RegimeComparisonAtlas.md | OK |
| 1748 | formal/GeneralityGate.lean | unconditional_generality_NEGATIVE | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1748_GeneralityGate.md | OK |
| 1749 | formal/SuppliedDerivedZeroAudit.lean | supplied_derived_zero_audit_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1749_SuppliedDerivedZeroAudit.md | OK |
| 1750 | formal/DuplicateReuseZeroAudit.lean | duplicate_reuse_zero_audit_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1750_DuplicateReuseZeroAudit.md | OK |
| 1751 | formal/WitnessPanelFinal.lean | witness_panel_final | H1 | PROVED | not stated | PROVED | docs/stages/1751_WitnessPanelFinal.md | OK |
| 1752 | formal/NegativeAtlasFinal.lean | negative_atlas_final | H1 | PROVED | not stated | PROVED | docs/stages/1752_NegativeAtlasFinal.md | OK |
| 1753 | formal/DocsAboutSync.lean | docs_about_sync_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1753_DocsAboutSync.md | OK |
| 1754 | formal/CiCacheSequence.lean | ci_cache_sequence_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1754_CiCacheSequence.md | OK |
| 1755 | formal/ExternalReviewPackage.lean | external_review_package_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1755_ExternalReviewPackage.md | OK |
| 1756 | formal/EmpiricalProtocolGate.lean | empirical_protocol_gate_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1756_EmpiricalProtocolGate.md | OK |
| 1757 | formal/ReleaseBridgeFinal.lean | release_bridge_final_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1757_ReleaseBridgeFinal.md | OK |
| 1758 | formal/CompleteCapstone.lean | complete_capstone_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1758_CompleteCapstone.md | OK |
| 1759 | formal/EstimatorConsistencyBridge.lean | headline_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1759_EstimatorConsistencyBridge.md | OK |
| 1760 | formal/MeasurementErrorIdentification.lean | bounded_error_interval | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1760_MeasurementErrorIdentification.md | OK |
| 1761 | formal/ContinuumLimitIdentification.lean | headline_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1761_ContinuumLimitIdentification.md | OK |
| 1762 | formal/BankingReentryNegative.lean | headline_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1762_BankingReentryNegative.md | OK |
| 1763 | formal/ForeignInterestArbitrage.lean | inflow_offset_by_repatriation | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1763_ForeignInterestArbitrage.md | OK |
| 1764 | formal/EntrantDilutionRace.lean | issuance_race_threshold | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1764_EntrantDilutionRace.md | OK |
| 1765 | formal/AIAgentMisalignmentEquilibrium.lean | control_cap_and_majority | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1765_AIAgentMisalignmentEquilibrium.md | OK |
| 1766 | formal/EquilibriumComputationComplexity.lean | bisection_reaches_epsilon | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1766_EquilibriumComputationComplexity.md | OK |
| 1767 | formal/ClimateStockCoupling.lean | carbon_path_closed_form | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1767_ClimateStockCoupling.md | OK |
| 1768 | formal/ZakatLevyCoordinate.lean | zakat_coordinate | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1768_ZakatLevyCoordinate.md | OK |
| 1769 | formal/ScopeCapstone1759.lean | scope_capstone_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1769_ScopeCapstone1759.md | OK |
| 1770 | formal/CanonicalJointTuple.lean | canonical_joint_tuple_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1770_CanonicalJointTuple.md | OK |
| 1771 | formal/DatedJointExistence.lean | dated_joint_existence_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1771_DatedJointExistence.md | OK |
| 1772 | formal/PathIdentificationCanonical.lean | canonical_coordinates_dated | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1772_PathIdentificationCanonical.md | OK |
| 1773 | formal/BindingPriceOwnershipPrice.lean | binding_price_in_tuple_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1773_BindingPriceOwnershipPrice.md | OK |
| 1774 | formal/EnvelopeInteriorityTVC.lean | canonical_tuple_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1774_EnvelopeInteriorityTVC.md | OK |
| 1775 | formal/UniquenessMultiplicityDichotomy.lean | canonical_tuple_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1775_UniquenessMultiplicityDichotomy.md | OK |
| 1776 | formal/BallotRetainedContestability.lean | canonical_tuple_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1776_BallotRetainedContestability.md | OK |
| 1777 | formal/HeterogeneityEntryExitESC.lean | heterogeneity_entry_exit_esc_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1777_HeterogeneityEntryExitESC.md | OK |
| 1778 | formal/MultiSectorPostWageStability.lean | multi_sector_post_wage_stability_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1778_MultiSectorPostWageStability.md | OK |
| 1779 | formal/StochasticJointGeneral.lean | stochastic_joint_general_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1779_StochasticJointGeneral.md | OK |
| 1780 | formal/ScopeProcessReaudit.lean | allStages_numbers | H1 | not stated | not stated | PARTIAL | docs/stages/1780_ScopeProcessReaudit.md | FILE-NOT-STATED |
| 1781 | formal/ClosedConditionalCapstone.lean | partial_of_missing_scope_or_process | H1 | not stated | not stated | PARTIAL | docs/stages/1781_ClosedConditionalCapstone.md | FILE-NOT-STATED |
| 1782 | formal/StrongSavingImpossibility.lean | interior_no_strong_saving_NEGATIVE | H1 | NEGATIVE | not stated | NEGATIVE | docs/stages/1782_StrongSavingImpossibility.md | OK |
| 1783 | formal/CorrectedSavingLeg.lean | dated_path_corrected_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1783_CorrectedSavingLeg.md | OK |
| 1784 | formal/StrongSavingDisposition.lean | disposition_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1784_StrongSavingDisposition.md | OK |
| 1785 | formal/OnePathObstruction.lean | one_path_obstruction_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1785_OnePathObstruction.md | OK |
| 1786 | formal/HouseholdOptimalityDerived.lean | household_optimality_same_path_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1786_HouseholdOptimalityDerived.md | OK |
| 1787 | formal/FirmPriceSamePath.lean | firm_price_same_path_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1787_FirmPriceSamePath.md | OK |
| 1788 | formal/GovernanceSamePath.lean | governance_same_path_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1788_GovernanceSamePath.md | OK |
| 1789 | formal/ViabilitySamePath.lean | viability_same_path_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1789_ViabilitySamePath.md | OK |
| 1790 | formal/OnePathCapstone.lean | one_path_capstone_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1790_OnePathCapstone.md | OK |
| 1791 | formal/KappaCompatibilityAudit.lean | kappa_compatibility_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1791_KappaCompatibilityAudit.md | OK |
| 1792 | formal/SectorAllocationDerived.lean | sectorAlloc_sum | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1792_SectorAllocationDerived.md | OK |
| 1793 | formal/CanonicalIdentification1793.lean | canonical_identification_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1793_CanonicalIdentification1793.md | OK |
| 1794 | formal/BindingPriceSamePath1794.lean | binding_price_same_path_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1794_BindingPriceSamePath1794.md | OK |
| 1795 | formal/GovernanceMenuDerived1795.lean | governance_menu_same_path_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1795_GovernanceMenuDerived1795.md | OK |
| 1796 | formal/ViabilityKernelTVC1796.lean | viability_kernel_same_path_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1796_ViabilityKernelTVC1796.md | OK |
| 1797 | formal/OnePathIdentification1797.lean | one_path_identification_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1797_OnePathIdentification1797.md | OK |
| 1798 | formal/CanonicalObstructionAtlas1798.lean | obstruction_atlas_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1798_CanonicalObstructionAtlas1798.md | OK |
| 1799 | formal/PrimitiveMap1799.lean | primitive_map_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1799_PrimitiveMap1799.md | OK |
| 1800 | formal/GoodsIssuanceAccounting1800.lean | goods_issuance_accounting_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1800_GoodsIssuanceAccounting1800.md | OK |
| 1801 | formal/EntryContestabilityStrong1801.lean | headline_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1801_EntryContestabilityStrong1801.md | OK |
| 1802 | formal/RestatedCanonicalSemantics1802.lean | restated_semantics_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1802_RestatedCanonicalSemantics1802.md | OK |
| 1803 | formal/ConstructiveDatedEconomy1803.lean | constructive_step_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1803_ConstructiveDatedEconomy1803.md | OK |
| 1804 | formal/CanonicalBridge1804.lean | omega_sum_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1804_CanonicalBridge1804.md | OK |
| 1805 | formal/FirmEntryContestability1805.lean | headline_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1805_FirmEntryContestability1805.md | OK |
| 1806 | formal/ViabilityTVCStrong1806.lean | restricted_strong_PARTIAL | H2 | PARTIAL | not stated | PARTIAL | docs/stages/1806_ViabilityTVCStrong1806.md | OK |
| 1807 | formal/RestatedStrongTarget1807.lean | restated_target_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1807_RestatedStrongTarget1807.md | OK |
| 1808 | formal/FirmContestability1808.lean | headline_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1808_FirmContestability1808.md | OK |
| 1809 | formal/EulerGovernanceTVC1809.lean | euler_governance_tvc_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1809_EulerGovernanceTVC1809.md | OK |
| 1810 | formal/JointMarketOwnershipBalance1810.lean | headline_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1810_JointMarketOwnershipBalance1810.md | OK |
| 1811 | formal/ProductionSavingDecision1811.lean | headline_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1811_ProductionSavingDecision1811.md | OK |
| 1812 | formal/GovernmentPolicyConditioned1812.lean | headline_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1812_GovernmentPolicyConditioned1812.md | OK |
| 1813 | formal/RealityObservationRecord1813.lean | reality_is_not_recognition | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1813_RealityObservationRecord1813.md | OK |
| 1814 | formal/EvidenceProvenance1814.lean | evidenceFromRecord_preserves | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1814_EvidenceProvenance1814.md | OK |
| 1815 | formal/EvidenceAdmissibility1815.lean | admissibility_rule_dependent | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1815_EvidenceAdmissibility1815.md | OK |
| 1816 | formal/RecognitionStateMachine1816.lean | recognized_requires_pipeline | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1816_RecognitionStateMachine1816.md | OK |
| 1817 | formal/RecognizedClaimsRights1817.lean | recognized_attaches_rights | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1817_RecognizedClaimsRights1817.md | OK |
| 1818 | formal/InstitutionalGateCore1818.lean | evaluate_trace_complete | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1818_InstitutionalGateCore1818.md | OK |
| 1819 | formal/DecisionCorrectness1819.lean | correct_but_factually_wrong | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1819_DecisionCorrectness1819.md | OK |
| 1820 | formal/RecognitionGateFoundation1820.lean | recognition_gate_foundation_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1820_RecognitionGateFoundation1820.md | OK |
| 1821 | formal/SingleGateSemantics1821.lean | approved_application_requires | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1821_SingleGateSemantics1821.md | OK |
| 1822 | formal/GateOutcomeSemantics1822.lean | outcome_semantics_partition | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1822_GateOutcomeSemantics1822.md | OK |
| 1823 | formal/ModularClassification1823.lean | modular_classification_differs | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1823_ModularClassification1823.md | OK |
| 1824 | formal/ContextualDataProjection1824.lean | lending_projection_invariant | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1824_ContextualDataProjection1824.md | OK |
| 1825 | formal/RuleVersionedThresholds1825.lean | versioned_classification_differs | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1825_RuleVersionedThresholds1825.md | OK |
| 1826 | formal/ClassificationCorrectness1826.lean | threshold_correct_relative | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1826_ClassificationCorrectness1826.md | OK |
| 1827 | formal/InstitutionalDataBoundary1827.lean | data_boundary_no_cross_purpose | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1827_InstitutionalDataBoundary1827.md | OK |
| 1828 | formal/ModularGateComposition1828.lean | modular_composition_canonical | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1828_ModularGateComposition1828.md | OK |
| 1829 | formal/GateNetwork1829.lean | gateNetwork1829_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1829_GateNetwork1829.md | OK |
| 1830 | formal/SequentialGateComposition1830.lean | sequential_three_iff | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1830_SequentialGateComposition1830.md | OK |
| 1831 | formal/AlternativeGatePaths1831.lean | alternative_two_iff | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1831_AlternativeGatePaths1831.md | OK |
| 1832 | formal/ConditionalGatePaths1832.lean | branch_requirement_cases | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1832_ConditionalGatePaths1832.md | OK |
| 1833 | formal/PathEligibility1833.lean | pathEligible_imp_pathway | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1833_PathEligibility1833.md | OK |
| 1834 | formal/CriticalGateIdentification1834.lean | critical_failure_blocks_eligibility | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1834_CriticalGateIdentification1834.md | OK |
| 1835 | formal/AlternativePathResilience1835.lean | resilient_of_eligible_alternative | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1835_AlternativePathResilience1835.md | OK |
| 1836 | formal/GateNetworkComposition1836.lean | gateNetworkComposition1836_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1836_GateNetworkComposition1836.md | OK |
| 1837 | formal/AppealObject1837.lean | canonicalAppeal_wellFormed | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1837_AppealObject1837.md | OK |
| 1838 | formal/EvidenceCorrection1838.lean | correction_recovers_faithful_record | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1838_EvidenceCorrection1838.md | OK |
| 1839 | formal/IndependentReview1839.lean | canonical_reviewer_independent | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1839_IndependentReview1839.md | OK |
| 1840 | formal/AppealOutcome1840.lean | reversal_changes_incorrect_denial | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1840_AppealOutcome1840.md | OK |
| 1841 | formal/AppealTimeliness1841.lean | canonicalAppeal_timely | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1841_AppealTimeliness1841.md | OK |
| 1842 | formal/DecisionTraceDisclosure1842.lean | evaluate_disclosure_sufficient | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1842_DecisionTraceDisclosure1842.md | OK |
| 1843 | formal/MeaningfulAppeal1843.lean | canonical_meaningful_appeal | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1843_MeaningfulAppeal1843.md | OK |
| 1844 | formal/EndToEndAppealWitness1844.lean | appeal_mechanism_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1844_EndToEndAppealWitness1844.md | OK |
| 1845 | formal/AuthorityCapabilityMatrix1845.lean | canonical_matrix_coverage | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1845_AuthorityCapabilityMatrix1845.md | OK |
| 1846 | formal/SeparationOfAuthority1846.lean | canonical_separation | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1846_SeparationOfAuthority1846.md | OK |
| 1847 | formal/IndependentVerification1847.lean | canonical_independent_verification | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1847_IndependentVerification1847.md | OK |
| 1848 | formal/ImmutableRuleVersion1848.lean | canonical_archive_preservation | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1848_ImmutableRuleVersion1848.md | OK |
| 1849 | formal/LegitimateRuleAmendment1849.lean | canonical_amendment_procedure | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1849_LegitimateRuleAmendment1849.md | OK |
| 1850 | formal/CommonStandardsInteroperability1850.lean | canonical_interoperability | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1850_CommonStandardsInteroperability1850.md | OK |
| 1851 | formal/GatekeeperConcentration1851.lean | canonical_concentration | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1851_GatekeeperConcentration1851.md | OK |
| 1852 | formal/InstitutionalChecksAndBalances1852.lean | canonical_checks_and_balances | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1852_InstitutionalChecksAndBalances1852.md | OK |
| 1853 | formal/DynamicAccessState1853.lean | mkDynamicState_coherent | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1853_DynamicAccessState1853.md | OK |
| 1854 | formal/ClassificationFeedback1854.lean | stepState_coherent | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1854_ClassificationFeedback1854.md | OK |
| 1855 | formal/EndogenousClassificationLoop1855.lean | endogenous_loop_persists | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1855_EndogenousClassificationLoop1855.md | OK |
| 1856 | formal/StateChangeVsClassification1856.lean | classification_change_attribution | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1856_StateChangeVsClassification1856.md | OK |
| 1857 | formal/ClassifierDrift1857.lean | classifier_drift_canonical | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1857_ClassifierDrift1857.md | OK |
| 1858 | formal/ThresholdRevision1858.lean | revision_before_effective | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1858_ThresholdRevision1858.md | OK |
| 1859 | formal/AntiSelfConfirmingControl1859.lean | canonical_self_confirming | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1859_AntiSelfConfirmingControl1859.md | OK |
| 1860 | formal/ModulationFeedbackProperties1860.lean | modulation_feedback_properties | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1860_ModulationFeedbackProperties1860.md | OK |
| 1861 | formal/InstitutionalViabilitySet1861.lean | canonical_institutional_viability | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1861_InstitutionalViabilitySet1861.md | OK |
| 1862 | formal/InstitutionalViabilityPreservation1862.lean | successor_preserves_viability | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1862_InstitutionalViabilityPreservation1862.md | OK |
| 1863 | formal/ContestabilityAccessPreservation1863.lean | contestability_access_preservation | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1863_ContestabilityAccessPreservation1863.md | OK |
| 1864 | formal/InstitutionalAccessCapstone1864.lean | institutional_access_capstone_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1864_InstitutionalAccessCapstone1864.md | OK |
| 1865 | formal/InstitutionalControlResources1865.lean | convert_total_preserved | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1865_InstitutionalControlResources1865.md | OK |
| 1866 | formal/GateControlConcentration1866.lean | gateControlConcentration1866_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1866_GateControlConcentration1866.md | OK |
| 1867 | formal/AccessRentMechanics1867.lean | accessRentMechanics1867_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1867_AccessRentMechanics1867.md | OK |
| 1868 | formal/InformationPowerAccumulation1868.lean | informationPowerAccumulation1868_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1868_InformationPowerAccumulation1868.md | OK |
| 1869 | formal/RuleWritingInfluence1869.lean | ruleWritingInfluence1869_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1869_RuleWritingInfluence1869.md | OK |
| 1870 | formal/L8InstitutionalInterventions1870.lean | l8InstitutionalInterventions1870_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1870_L8InstitutionalInterventions1870.md | OK |
| 1871 | formal/CountervailingCapacity1871.lean | countervailingCapacity1871_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1871_CountervailingCapacity1871.md | OK |
| 1872 | formal/EndogenousRuleTransition1872.lean | endogenousRuleTransition1872_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1872_EndogenousRuleTransition1872.md | OK |
| 1873 | formal/GovernmentPolicyChoice1873.lean | governmentPolicyChoice1873_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1873_GovernmentPolicyChoice1873.md | OK |
| 1874 | formal/ConstitutionalChoiceAggregation1874.lean | constitutionalChoiceAggregation1874_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1874_ConstitutionalChoiceAggregation1874.md | OK |
| 1875 | formal/PublicGovernanceCapacity1875.lean | publicGovernanceCapacity1875_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1875_PublicGovernanceCapacity1875.md | OK |
| 1876 | formal/GovernmentPrivateInstitutionInteraction1876.lean | governmentPrivateInteraction1876_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1876_GovernmentPrivateInstitutionInteraction1876.md | OK |
| 1877 | formal/InstitutionalConfigurationDynamics1877.lean | institutionalConfigurationDynamics1877_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1877_InstitutionalConfigurationDynamics1877.md | OK |
| 1878 | formal/PoliticalEconomicFixedPoint1878.lean | politicalEconomicFixedPoint1878_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1878_PoliticalEconomicFixedPoint1878.md | OK |
| 1879 | formal/InstitutionalStabilityAndBasins1879.lean | institutionalStabilityAndBasins1879_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1879_InstitutionalStabilityAndBasins1879.md | OK |
| 1880 | formal/RecursivePoliticalEconomyCapstone1880.lean | recursivePoliticalEconomyCapstone1880_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1880_RecursivePoliticalEconomyCapstone1880.md | OK |
| 1881 | formal/VerifiableClaimSemantics1881.lean | verifiableClaimSemantics1881_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1881_VerifiableClaimSemantics1881.md | OK |
| 1882 | formal/CredentialSchemaVersioning1882.lean | credentialSchemaVersioning1882_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1882_CredentialSchemaVersioning1882.md | OK |
| 1883 | formal/IssuerAuthorityRegistry1883.lean | issuerAuthorityRegistry1883_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1883_IssuerAuthorityRegistry1883.md | OK |
| 1884 | formal/CredentialIssuance1884.lean | credentialIssuance1884_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1884_CredentialIssuance1884.md | OK |
| 1885 | formal/ClaimProvenanceBinding1885.lean | claimProvenanceBinding1885_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1885_ClaimProvenanceBinding1885.md | OK |
| 1886 | formal/CredentialValidity1886.lean | credentialValidity1886_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1886_CredentialValidity1886.md | OK |
| 1887 | formal/IssuerTrustPolicy1887.lean | issuerTrustPolicy1887_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1887_IssuerTrustPolicy1887.md | OK |
| 1888 | formal/CredentialFoundationCapstone1888.lean | credentialFoundationCapstone1888_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1888_CredentialFoundationCapstone1888.md | OK |
| 1889 | formal/PublicPrivateStatementSplit1889.lean | publicPrivateStatementSplit1889_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1889_PublicPrivateStatementSplit1889.md | OK |
| 1890 | formal/CommitmentSchemeAbstraction1890.lean | commitmentSchemeAbstraction1890_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1890_CommitmentSchemeAbstraction1890.md | OK |
| 1891 | formal/ProofRelation1891.lean | proofRelation1891_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1891_ProofRelation1891.md | OK |
| 1892 | formal/ProofCompleteness1892.lean | completeness_exists_accepting | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1892_ProofCompleteness1892.md | OK |
| 1893 | formal/ProofSoundness1893.lean | soundness_exists_rejecting | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1893_ProofSoundness1893.md | OK |
| 1894 | formal/ZeroKnowledgeSimulation1894.lean | zeroKnowledge_zero_advantage | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1894_ZeroKnowledgeSimulation1894.md | OK |
| 1895 | formal/ProofCompositionAndDomainSeparation1895.lean | proofComposition1895_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1895_ProofCompositionAndDomainSeparation1895.md | OK |
| 1896 | formal/CryptographicAssumptionRegistry1896.lean | cryptographicAssumptionRegistry1896_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1896_CryptographicAssumptionRegistry1896.md | OK |
| 1897 | formal/HolderProofOfPossession1897.lean | holderProofOfPossession1897_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1897_HolderProofOfPossession1897.md | OK |
| 1898 | formal/SelectiveDisclosure1898.lean | selectiveDisclosure1898_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1898_SelectiveDisclosure1898.md | OK |
| 1899 | formal/PredicateEligibilityProof1899.lean | predicateEligibilityProof1899_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1899_PredicateEligibilityProof1899.md | OK |
| 1900 | formal/RangeAndThresholdProof1900.lean | rangeAndThresholdProof1900_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1900_RangeAndThresholdProof1900.md | OK |
| 1901 | formal/CredentialSignatureProof1901.lean | credentialSignatureProof1901_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1901_CredentialSignatureProof1901.md | OK |
| 1902 | formal/ContextBindingAndAntiReplay1902.lean | contextBindingAndAntiReplay1902_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1902_ContextBindingAndAntiReplay1902.md | OK |
| 1903 | formal/PrivacyPreservingRevocation1903.lean | privacyPreservingRevocation1903_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1903_PrivacyPreservingRevocation1903.md | OK |
| 1904 | formal/PrivateEligibilityCapstone1904.lean | privateEligibilityCapstone1904_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1904_PrivateEligibilityCapstone1904.md | OK |
| 1905 | formal/ProofRequestSemantics1905.lean | proofRequestSemantics1905_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1905_ProofRequestSemantics1905.md | OK |
| 1906 | formal/PurposeBoundProofRequest1906.lean | purposeBoundProofRequest1906_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1906_PurposeBoundProofRequest1906.md | OK |
| 1907 | formal/MinimumDisclosurePolicy1907.lean | minimumDisclosurePolicy1907_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1907_MinimumDisclosurePolicy1907.md | OK |
| 1908 | formal/RuleVersionBoundVerification1908.lean | ruleVersionBoundVerification1908_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1908_RuleVersionBoundVerification1908.md | OK |
| 1909 | formal/GateDecisionFromProof1909.lean | gateDecisionFromProof1909_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1909_GateDecisionFromProof1909.md | OK |
| 1910 | formal/ReasonedDecisionReceipt1910.lean | reasonedDecisionReceipt1910_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1910_ReasonedDecisionReceipt1910.md | OK |
| 1911 | formal/ProofDecisionAppeal1911.lean | proofDecisionAppeal1911_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1911_ProofDecisionAppeal1911.md | OK |
| 1912 | formal/PrivacyPreservingGateCapstone1912.lean | privacyPreservingGateCapstone1912_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1912_PrivacyPreservingGateCapstone1912.md | OK |
| 1913 | formal/PairwisePseudonymousIdentifiers1913.lean | pairwisePseudonymousIdentifiers1913_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1913_PairwisePseudonymousIdentifiers1913.md | OK |
| 1914 | formal/PresentationDomainSeparation1914.lean | presentationDomainSeparation1914_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1914_PresentationDomainSeparation1914.md | OK |
| 1915 | formal/ScopedNullifiers1915.lean | scopedNullifiers1915_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1915_ScopedNullifiers1915.md | OK |
| 1916 | formal/IssuerVerifierCollusionModel1916.lean | issuerVerifierCollusionModel1916_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1916_IssuerVerifierCollusionModel1916.md | OK |
| 1917 | formal/MetadataCorrelationResistance1917.lean | metadataCorrelationResistance1917_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1917_MetadataCorrelationResistance1917.md | OK |
| 1918 | formal/CredentialRecoveryAndKeyRotation1918.lean | credentialRecoveryAndKeyRotation1918_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1918_CredentialRecoveryAndKeyRotation1918.md | OK |
| 1919 | formal/HolderWalletSecurity1919.lean | holderWalletSecurity1919_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1919_HolderWalletSecurity1919.md | OK |
| 1920 | formal/CrossInstitutionalPrivacyCapstone1920.lean | crossInstitutionalPrivacyCapstone1920_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1920_CrossInstitutionalPrivacyCapstone1920.md | OK |
| 1921 | formal/ModelManifestCommitment1921.lean | modelManifestCommitment1921_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1921_ModelManifestCommitment1921.md | OK |
| 1922 | formal/ModelIdentityAndVersion1922.lean | modelIdentityAndVersion1922_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1922_ModelIdentityAndVersion1922.md | OK |
| 1923 | formal/InputRequestCommitment1923.lean | inputRequestCommitment1923_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1923_InputRequestCommitment1923.md | OK |
| 1924 | formal/InferenceArithmeticSemantics1924.lean | inferenceArithmeticSemantics1924_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1924_InferenceArithmeticSemantics1924.md | OK |
| 1925 | formal/ModelInferenceRelation1925.lean | modelInferenceRelation1925_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1925_ModelInferenceRelation1925.md | OK |
| 1926 | formal/OutputTranscriptBinding1926.lean | outputTranscriptBinding1926_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1926_OutputTranscriptBinding1926.md | OK |
| 1927 | formal/VerifiableInferenceProtocol1927.lean | verifiableInferenceProtocol1927_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1927_VerifiableInferenceProtocol1927.md | OK |
| 1928 | formal/VerifiableInferenceCapstone1928.lean | verifiableInferenceCapstone1928_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1928_VerifiableInferenceCapstone1928.md | OK |
| 1929 | formal/AIDataSourceProvenance1929.lean | aiDataSourceProvenance1929_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1929_AIDataSourceProvenance1929.md | OK |
| 1930 | formal/DatasetAndCorpusSnapshot1930.lean | datasetAndCorpusSnapshot1930_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1930_DatasetAndCorpusSnapshot1930.md | OK |
| 1931 | formal/RetrievalAndCitationTrace1931.lean | retrievalAndCitationTrace1931_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1931_RetrievalAndCitationTrace1931.md | OK |
| 1932 | formal/ToolExecutionProvenance1932.lean | toolExecutionProvenance1932_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1932_ToolExecutionProvenance1932.md | OK |
| 1933 | formal/ClaimEvidenceGraph1933.lean | claimEvidenceGraph1933_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1933_ClaimEvidenceGraph1933.md | OK |
| 1934 | formal/CitationIntegrityVsSupport1934.lean | citationIntegrityVsSupport1934_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1934_CitationIntegrityVsSupport1934.md | OK |
| 1935 | formal/ContradictionUncertaintyAndAbstention1935.lean | contradictionUncertaintyAndAbstention1935_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1935_ContradictionUncertaintyAndAbstention1935.md | OK |
| 1936 | formal/EvidenceGroundedOutputCapstone1936.lean | evidenceGroundedOutputCapstone1936_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1936_EvidenceGroundedOutputCapstone1936.md | OK |
| 1937 | formal/TrainingDataLineage1937.lean | trainingDataLineage1937_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1937_TrainingDataLineage1937.md | OK |
| 1938 | formal/TrainingProcessAttestation1938.lean | trainingProcessAttestation1938_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1938_TrainingProcessAttestation1938.md | OK |
| 1939 | formal/EvaluationIntegrity1939.lean | evaluationIntegrity1939_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1939_EvaluationIntegrity1939.md | OK |
| 1940 | formal/ModelRoutingAndSelectionProof1940.lean | modelRoutingAndSelectionProof1940_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1940_ModelRoutingAndSelectionProof1940.md | OK |
| 1941 | formal/StochasticExecutionSemantics1941.lean | stochasticExecutionSemantics1941_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1941_StochasticExecutionSemantics1941.md | OK |
| 1942 | formal/RuntimeAndCompilerAssurance1942.lean | runtimeAndCompilerAssurance1942_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1942_RuntimeAndCompilerAssurance1942.md | OK |
| 1943 | formal/PostHocAndOnlineProofSemantics1943.lean | postHocAndOnlineProofSemantics1943_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1943_PostHocAndOnlineProofSemantics1943.md | OK |
| 1944 | formal/AIExecutionCertificateCapstone1944.lean | aiExecutionCertificateCapstone1944_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1944_AIExecutionCertificateCapstone1944.md | OK |
| 1945 | formal/PrivacyByDefault1945.lean | privacyByDefault1945_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1945_PrivacyByDefault1945.md | OK |
| 1946 | formal/PurposeLimitedProcessing1946.lean | purposeLimitedProcessing1946_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1946_PurposeLimitedProcessing1946.md | OK |
| 1947 | formal/NoUniversalPersonalProfile1947.lean | noUniversalPersonalProfile1947_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1947_NoUniversalPersonalProfile1947.md | OK |
| 1948 | formal/AntiCoerciveDisclosure1948.lean | antiCoerciveDisclosure1948_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1948_AntiCoerciveDisclosure1948.md | OK |
| 1949 | formal/HumanReviewForAdverseDecisions1949.lean | humanReviewForAdverseDecisions1949_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1949_HumanReviewForAdverseDecisions1949.md | OK |
| 1950 | formal/IndependentVerificationAndAudit1950.lean | independentVerificationAndAudit1950_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1950_IndependentVerificationAndAudit1950.md | OK |
| 1951 | formal/InstitutionalPrivacyViability1951.lean | institutionalPrivacyViability1951_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1951_InstitutionalPrivacyViability1951.md | OK |
| 1952 | formal/PrivacyConstitutionCapstone1952.lean | privacyConstitutionCapstone1952_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1952_PrivacyConstitutionCapstone1952.md | OK |
| 1953 | formal/AssetProvenanceCredential1953.lean | accepted_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1953_AssetProvenanceCredential1953.md | OK |
| 1954 | formal/PrivateOwnershipProof1954.lean | valid_range_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1954_PrivateOwnershipProof1954.md | OK |
| 1955 | formal/CollateralEligibilityProof1955.lean | eligible_predicate_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1955_CollateralEligibilityProof1955.md | OK |
| 1956 | formal/IncomeAndCapacityProof1956.lean | capacity_range_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1956_IncomeAndCapacityProof1956.md | OK |
| 1957 | formal/VersionedContractComplianceProof1957.lean | compliant_exact_version_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1957_VersionedContractComplianceProof1957.md | OK |
| 1958 | formal/MilestoneEvidenceAndPayment1958.lean | Stage1958.payment_spec | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1958_MilestoneEvidenceAndPayment1958.md | OK |
| 1959 | formal/ESCPrivacyPreservingTransaction1959.lean | executed_gate_bridge | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1959_ESCPrivacyPreservingTransaction1959.md | OK |
| 1960 | formal/PrivacyPreservingProductiveFinanceCapstone1960.lean | Stage1960.capstone_spec | H3 | PARTIAL | not stated | PARTIAL | docs/stages/1960_PrivacyPreservingProductiveFinanceCapstone1960.md | OK |
| 1961 | formal/PowerObjectOntology1961.lean | power_object_ontology1961_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1961_PowerObjectOntology1961.md | OK |
| 1962 | formal/ActorCollectiveAgency1962.lean | actor_collective_agency1962_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1962_ActorCollectiveAgency1962.md | OK |
| 1963 | formal/PowerTargetAndDomain1963.lean | power_target_domain1963_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1963_PowerTargetAndDomain1963.md | OK |
| 1964 | formal/PowerResourceAuthorityCapability1964.lean | resource_authority_capability1964_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1964_PowerResourceAuthorityCapability1964.md | OK |
| 1965 | formal/LatentPowerAndExercise1965.lean | latent_exercise1965_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1965_LatentPowerAndExercise1965.md | OK |
| 1966 | formal/PowerEffectCounterfactual1966.lean | power_effect_counterfactual1966_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1966_PowerEffectCounterfactual1966.md | OK |
| 1967 | formal/PowerModeSemantics1967.lean | power_mode_semantics1967_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1967_PowerModeSemantics1967.md | OK |
| 1968 | formal/PowerTaxonomyCapstone1968.lean | power_taxonomy_capstone1968_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1968_PowerTaxonomyCapstone1968.md | OK |
| 1969 | formal/ProductivePower1969.lean | taxonomy1968_bridge_witness | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1969_ProductivePower1969.md | OK |
| 1970 | formal/OwnershipPower1970.lean | ownershipPower1970_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1970_OwnershipPower1970.md | OK |
| 1971 | formal/FinancialPower1971.lean | financialPower1971_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1971_FinancialPower1971.md | OK |
| 1972 | formal/InfrastructuralPower1972.lean | infrastructuralPower1972_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1972_InfrastructuralPower1972.md | OK |
| 1973 | formal/MaterialDependency1973.lean | materialDependency1973_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1973_MaterialDependency1973.md | OK |
| 1974 | formal/ControlRightsVsTitle1974.lean | ownership_not_equivalent_effective_control1974_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1974_ControlRightsVsTitle1974.md | OK |
| 1975 | formal/MaterialPowerConversion1975.lean | materialPowerConversion1975_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1975_MaterialPowerConversion1975.md | OK |
| 1976 | formal/MaterialPowerCapstone1976.lean | materialPowerCapstone1976_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1976_MaterialPowerCapstone1976.md | OK |
| 1977 | formal/ObservationalPower1977.lean | observationalPower1977_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1977_ObservationalPower1977.md | OK |
| 1978 | formal/DataAccessAndSurveillance1978.lean | dataAccessAndSurveillance1978_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1978_DataAccessAndSurveillance1978.md | OK |
| 1979 | formal/EpistemicAuthority1979.lean | epistemicAuthority1979_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1979_EpistemicAuthority1979.md | OK |
| 1980 | formal/ClassificationPower1980.lean | classificationPower1980_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1980_ClassificationPower1980.md | OK |
| 1981 | formal/VerificationAndCredentialPower1981.lean | verificationAndCredentialPower1981_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1981_VerificationAndCredentialPower1981.md | OK |
| 1982 | formal/StandardsAndMeasurementPower1982.lean | standardsAndMeasurementPower1982_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1982_StandardsAndMeasurementPower1982.md | OK |
| 1983 | formal/EpistemicDependencyAndOpacity1983.lean | health_sole_provider | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1983_EpistemicDependencyAndOpacity1983.md | OK |
| 1984 | formal/EpistemicPowerCapstone1984.lean | material_capstone1976_composed | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1984_EpistemicPowerCapstone1984.md | OK |
| 1985 | formal/ContractualLegalPower1985.lean | contractualLegalPower1985_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1985_ContractualLegalPower1985.md | OK |
| 1986 | formal/ConstitutionalRulemakingPower1986.lean | constitutionalRulemakingPower1986_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1986_ConstitutionalRulemakingPower1986.md | OK |
| 1987 | formal/EnforcementCoercivePower1987.lean | enforcementCoercivePower1987_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1987_EnforcementCoercivePower1987.md | OK |
| 1988 | formal/OrganisationalCoordinationPower1988.lean | organisationalCoordinationPower1988_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1988_OrganisationalCoordinationPower1988.md | OK |
| 1989 | formal/DelegatedAndJurisdictionalAuthority1989.lean | delegatedAndJurisdictionalAuthority1989_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1989_DelegatedAndJurisdictionalAuthority1989.md | OK |
| 1990 | formal/AuthoritySeparation1990.lean | authoritySeparation1990_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1990_AuthoritySeparation1990.md | OK |
| 1991 | formal/InstitutionalDependenceAndVeto1991.lean | institutionalDependenceAndVeto1991_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1991_InstitutionalDependenceAndVeto1991.md | OK |
| 1992 | formal/InstitutionalPowerCapstone1992.lean | epistemic_capstone1984_composed | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1992_InstitutionalPowerCapstone1992.md | OK |
| 1993 | formal/AgendaAttentionPower1993.lean | agendaAttentionPower1993_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1993_AgendaAttentionPower1993.md | OK |
| 1994 | formal/CulturalNormativePower1994.lean | culturalNormativePower1994_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1994_CulturalNormativePower1994.md | OK |
| 1995 | formal/BiopoliticalPopulationPower1995.lean | biopoliticalPopulationPower1995_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1995_BiopoliticalPopulationPower1995.md | OK |
| 1996 | formal/TemporalOptionSettingPower1996.lean | temporalOptionSettingPower1996_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1996_TemporalOptionSettingPower1996.md | OK |
| 1997 | formal/SocialReproductionMechanisms1997.lean | socialReproductionMechanisms1997_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1997_SocialReproductionMechanisms1997.md | OK |
| 1998 | formal/CollectiveActionAndCounterpower1998.lean | collectiveActionAndCounterpower1998_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1998_CollectiveActionAndCounterpower1998.md | OK |
| 1999 | formal/AgencyAndPreferenceFormation1999.lean | agencyAndPreferenceFormation1999_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/1999_AgencyAndPreferenceFormation1999.md | OK |
| 2000 | formal/SocialTemporalPowerCapstone2000.lean | institutional_capstone1992_composed | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2000_SocialTemporalPowerCapstone2000.md | OK |
| 2001 | formal/PowerConversionRelation2001.lean | powerConversionRelation2001_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2001_PowerConversionRelation2001.md | OK |
| 2002 | formal/MaterialToFinancialPower2002.lean | materialToFinancialPower2002_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2002_MaterialToFinancialPower2002.md | OK |
| 2003 | formal/WealthToInstitutionalInfluence2003.lean | wealthToInstitutionalInfluence2003_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2003_WealthToInstitutionalInfluence2003.md | OK |
| 2004 | formal/InformationToAccessPower2004.lean | informationToAccessPower2004_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2004_InformationToAccessPower2004.md | OK |
| 2005 | formal/VerificationToRecognitionPower2005.lean | verificationToRecognitionPower2005_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2005_VerificationToRecognitionPower2005.md | OK |
| 2006 | formal/InstitutionalToEconomicPower2006.lean | institutionalToEconomicPower2006_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2006_InstitutionalToEconomicPower2006.md | OK |
| 2007 | formal/CrossDomainPowerFeedback2007.lean | phi_productive | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2007_CrossDomainPowerFeedback2007.md | OK |
| 2008 | formal/PowerConversionCapstone2008.lean | social_temporal_capstone2000_composed | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2008_PowerConversionCapstone2008.md | OK |
| 2009 | formal/MultilayerPowerNetwork2009.lean | multilayerPowerNetwork2009_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2009_MultilayerPowerNetwork2009.md | OK |
| 2010 | formal/PowerDependencyAsymmetry2010.lean | powerDependencyAsymmetry2010_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2010_PowerDependencyAsymmetry2010.md | OK |
| 2011 | formal/InfluenceCentralityVsControl2011.lean | influenceCentralityVsControl2011_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2011_InfluenceCentralityVsControl2011.md | OK |
| 2012 | formal/InstitutionalChokepointsAndCutSets2012.lean | institutionalChokepointsAndCutSets2012_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2012_InstitutionalChokepointsAndCutSets2012.md | OK |
| 2013 | formal/DomainSpecificPowerConcentration2013.lean | domainSpecificPowerConcentration2013_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2013_DomainSpecificPowerConcentration2013.md | OK |
| 2014 | formal/CrossDomainPowerConcentration2014.lean | crossDomainPowerConcentration2014_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2014_CrossDomainPowerConcentration2014.md | OK |
| 2015 | formal/InstitutionalCaptureAndRentExtraction2015.lean | institutionalCaptureAndRentExtraction2015_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2015_InstitutionalCaptureAndRentExtraction2015.md | OK |
| 2016 | formal/PowerNetworkCapstone2016.lean | power_conversion_capstone2008_composed | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2016_PowerNetworkCapstone2016.md | OK |
| 2017 | formal/PowerDistributionAcrossActors2017.lean | power_conversion_capstone2008_composed | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2017_PowerDistributionAcrossActors2017.md | OK |
| 2018 | formal/WithinGroupAndBetweenGroupPower2018.lean | withinGroupAndBetweenGroupPower2018_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2018_WithinGroupAndBetweenGroupPower2018.md | OK |
| 2019 | formal/CapabilityVsFormalRights2019.lean | capabilityVsFormalRights2019_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2019_CapabilityVsFormalRights2019.md | OK |
| 2020 | formal/IndividualFeasibleOptionSet2020.lean | individualFeasibleOptionSet2020_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2020_IndividualFeasibleOptionSet2020.md | OK |
| 2021 | formal/OptionExpansionAndForeclosure2021.lean | optionExpansionAndForeclosure2021_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2021_OptionExpansionAndForeclosure2021.md | OK |
| 2022 | formal/IntergenerationalPowerTransmission2022.lean | social_reproduction1997_composed | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2022_IntergenerationalPowerTransmission2022.md | OK |
| 2023 | formal/PopulationCohortPowerOutcomes2023.lean | populationCohortPowerOutcomes2023_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2023_PopulationCohortPowerOutcomes2023.md | OK |
| 2024 | formal/PowerDistributionViabilityCapstone2024.lean | powerDistributionViabilityCapstone2024_PARTIAL | H2 | PARTIAL | not stated | PARTIAL | docs/stages/2024_PowerDistributionViabilityCapstone2024.md | OK |
| 2025 | formal/CollectiveBargainingAndWorkerPower2025.lean | power_distribution_capstone2024_composed | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2025_CollectiveBargainingAndWorkerPower2025.md | OK |
| 2026 | formal/CompetitionAndInteroperabilityPower2026.lean | competitionAndInteroperabilityPower2026_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2026_CompetitionAndInteroperabilityPower2026.md | OK |
| 2027 | formal/PublicInformationAndDataRights2027.lean | publicInformationAndDataRights2027_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2027_PublicInformationAndDataRights2027.md | OK |
| 2028 | formal/IndependentAuditAndVerificationCapacity2028.lean | independentAuditAndVerificationCapacity2028_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2028_IndependentAuditAndVerificationCapacity2028.md | OK |
| 2029 | formal/ConstitutionalDivisionOfPower2029.lean | constitutionalDivisionOfPower2029_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2029_ConstitutionalDivisionOfPower2029.md | OK |
| 2030 | formal/DemocraticAgendaAndParticipation2030.lean | democraticAgendaAndParticipation2030_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2030_DemocraticAgendaAndParticipation2030.md | OK |
| 2031 | formal/AppealCorrectionAndRemedy2031.lean | appealCorrectionAndRemedy2031_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2031_AppealCorrectionAndRemedy2031.md | OK |
| 2032 | formal/CountervailingPowerCapstone2032.lean | countervailingPowerCapstone2032_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2032_CountervailingPowerCapstone2032.md | OK |
| 2033 | formal/PowerMeasurementOntology2033.lean | countervailing_capstone2032_composed | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2033_PowerMeasurementOntology2033.md | OK |
| 2034 | formal/PowerEvidenceAndDataProvenance2034.lean | powerEvidenceAndDataProvenance2034_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2034_PowerEvidenceAndDataProvenance2034.md | OK |
| 2035 | formal/PowerCausalIdentification2035.lean | powerCausalIdentification2035_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2035_PowerCausalIdentification2035.md | OK |
| 2036 | formal/FinancialGatePowerCaseStudy2036.lean | financialGatePowerCaseStudy2036_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2036_FinancialGatePowerCaseStudy2036.md | OK |
| 2037 | formal/AIPlatformAndVerificationPowerCaseStudy2037.lean | aiPlatformAndVerificationPowerCaseStudy2037_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2037_AIPlatformAndVerificationPowerCaseStudy2037.md | OK |
| 2038 | formal/ProductiveInfrastructurePowerCaseStudy2038.lean | productiveInfrastructurePowerCaseStudy2038_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2038_ProductiveInfrastructurePowerCaseStudy2038.md | OK |
| 2039 | formal/IntergenerationalPowerOutcomes2039.lean | intergenerationalPowerOutcomes2039_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2039_IntergenerationalPowerOutcomes2039.md | OK |
| 2040 | formal/RecursivePowerPoliticalEconomyCapstone2040.lean | recursivePowerPoliticalEconomyCapstone2040_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/2040_RecursivePowerPoliticalEconomyCapstone2040.md | OK |
| 397a | formal/Laguerre.lean | Laguerre.alt_deriv | H3 | not stated | not stated | PROVED | docs/stages/397a_Laguerre.md | FILE-NOT-STATED |
| 533b | formal/CombinedGrid.lean | CombinedGrid.vc_grid_condorcet | H3 | not stated | not stated | PROVED | docs/stages/533b_CombinedGrid.md | FILE-NOT-STATED |
| 754b | formal/ReserveNetMaster.lean | ReserveNetMaster.nvstep_exists | H3 | PROVED | not stated | PARTIAL | docs/stages/754b_ReserveNetMaster.md | MISMATCH |
| A1 | formal/StationaryDividendEquilibrium.lean | StationaryDividendEquilibrium.hoursAt_eq | H3 | PROVED | not stated | PROVED | docs/stages/A1_StationaryDividendEquilibrium.md | OK |
| A2 | formal/StationaryDividendBoundaries.lean | StationaryDividendBoundaries.no_wage_only_type | H3 | PARTIAL | not stated | PARTIAL | docs/stages/A2_StationaryDividendBoundaries.md | OK |
| B1 | formal/RecognisedReceipts.lean | RecognisedReceipts.settledDone_eq | H3 | PARTIAL | not stated | PARTIAL | docs/stages/B1_RecognisedReceipts.md | OK |
| B2 | formal/EscFinancedProject.lean | financeable_from_activity | H1 | PARTIAL | not stated | PARTIAL | docs/stages/B2_EscFinancedProject.md | OK |
| B3 | formal/EscReplacementAndDistribution.lean | replacement_funded_from_receipts | H1 | PARTIAL | not stated | PARTIAL | docs/stages/B3_EscReplacementAndDistribution.md | OK |
| LOOP | formal/EndogenousLoopClosure.lean | econPath_equilibrium | H1 | PARTIAL | not stated | PARTIAL | docs/stages/LOOP_EndogenousLoopClosure.md | OK |
| LOOP | formal/EndogenousLoopGaps.lean | endogenous_loop_closes_active_PARTIAL | H1 | PARTIAL | not stated | PARTIAL | docs/stages/LOOP_EndogenousLoopGaps.md | OK |
| bridge | formal/Connect1811_1812.lean | headline_PARTIAL | H1 | PARTIAL | not stated | not stated | none | NOTE-NOT-STATED |
| bridge | formal/ContestabilityIdentification.lean | contest_gain_nonneg_transport | H1 | PARTIAL | not stated | not stated | none | NOTE-NOT-STATED |
| bridge | formal/EligibilityIdentification.lean | ConnectDuplicates.Eligibility.claimPrice_eq_1803 | H3 | PARTIAL | not stated | not stated | none | NOTE-NOT-STATED |
| bridge | formal/EscIdentification.lean | ConnectDuplicates.Esc.settleEquiv | H3 | PARTIAL | not stated | not stated | none | NOTE-NOT-STATED |
| bridge | formal/Join1806To1810Path.lean | restricted_strong_on_1810_path_PARTIAL | H2 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| bridge | formal/Join1812PolicyOwnership.lean | Join1812PolicyOwnership.policySuccessor_no_policy | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| bridge | formal/RecognitionIdentification.lean | ConnectDuplicates.Recognition.admittedId | H3 | PARTIAL | not stated | not stated | none | NOTE-NOT-STATED |
| bridge | formal/SuppliedOutcomeObstructions.lean | SuppliedOutcomeObstructions.stochastic_paths_not_pinned_NEGATIVE | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| bridge | formal/ViabilityIdentification.lean | ConnectDuplicates.Viability.kernel1806_eq_orbit | H3 | PARTIAL | not stated | not stated | none | NOTE-NOT-STATED |
| common | formal/InstitutionalAccessControlCommon.lean | canonical_institutions_distinct | H1 | PARTIAL | not stated | not stated | none | NOTE-NOT-STATED |
| witness | formal/Witness1028.lean | witness_productive_ownership | H1 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| witness | formal/Witness260.lean | CapstoneWitness260.witness_equilibrium_exists | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| witness | formal/Witness703_711_754.lean | CapstoneWitness703.witness703 | H3 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
| witness | formal/Witness832.lean | witness_unified_constitution | H1 | not stated | not stated | not stated | none | BOTH-NOT-STATED |
