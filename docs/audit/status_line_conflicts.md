# Status line conflicts

Files below had no `Status:` line in the first 80 lines of the Lean header at base `95a7015e`, and no status line was added: the stage note and the Lean header do not give one agreed label to copy, or there is no stage note label to copy. No label was chosen where the note and the Lean disagree.

| File | Note label | Lean label | Reason |
|---|---|---|---|
| `formal/AccessFinance.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/AggregateSets.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/AnticipatedCycle.lean` | PROVED | OPEN (see reason) | Note says PROVED; Lean header says whole-cycle infinite-horizon fixed point remains OPEN. |
| `formal/AppealsCorrection.lean` | none asserted (previously PROVED) | no overall label in header; header mentions PARTIAL, OPEN | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/AtomicEscrow.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/AutomaticFloorChoice.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/BallotRetainedContestability.lean` | none (no single primary label) | no overall label in header; header mentions OPEN | Stage note gives no single primary label to copy. |
| `formal/BeliefPrices.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE, PARTIAL | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/BergeArgmax.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/BridgeControls.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/BudgetLHCGeneral.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/CRRAFeasibleTrades.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/CRRAFloorExclusion.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/CRRALotsExecution.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/CRRAOverlapMarginalBounds.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/CRRAOwnershipLimit.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/CRRAOwnershipObjective.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/CRRAPositiveOwnershipExistence.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/CRRAScalar.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/CRRAUnflooredDomain.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/CRRAUniformEquilibriumBounds.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/CanonicalJointTuple.lean` | none (no single primary label) | no overall label in header; header mentions PARTIAL | Stage note gives no single primary label to copy. |
| `formal/CapacityReplacement.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/CaptureConcentration.lean` | none asserted (previously PROVED) | no overall label in header | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/CoalitionBargaining.lean` | none asserted (previously PROVED) | no overall label in header; header mentions PARTIAL | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/CollusionWithholding.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE, PARTIAL | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/CompleteLoopAmendFloor.lean` | none (no stage note) | PROVED (per-result section); no overall Status line | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopAmendForever.lean` | none (no stage note) | PROVED (per-result section); no overall Status line | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopAmendGuard.lean` | none (no stage note) | PROVED (per-result section); no overall Status line | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopAmendMotion.lean` | none (no stage note) | PROVED (per-result section); no overall Status line | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopAmendShare.lean` | none (no stage note) | PROVED (per-result section); no overall Status line | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopAmendSize.lean` | none (no stage note) | PROVED (per-result section); no overall Status line | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopAmendSizeExact.lean` | none (no stage note) | PROVED (per-result section); no overall Status line | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopAmendValue.lean` | none (no stage note) | PROVED (per-result section); no overall Status line | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopCRRASummable.lean` | none (no stage note) | no overall label in header; header mentions PROVED | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopComputeRent.lean` | none (no stage note) | no overall label in header; header mentions PROVED | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopNodeRange.lean` | none (no single primary label) | no overall label in header; header mentions PROVED, NEGATIVE | Stage note gives no single primary label to copy. |
| `formal/CompleteLoopSurpriseInfinite.lean` | none (no stage note) | no overall label in header; header mentions PROVED, PARTIAL | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopTreeRangeInfinite.lean` | none (no stage note) | no overall label in header; header mentions PROVED, NEGATIVE | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopTreeRangeInfiniteWitness.lean` | none (no stage note) | no overall label in header; header mentions NEGATIVE, PROVED | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopTreeRangeWitness.lean` | none (no stage note) | no overall label in header; header mentions PROVED, NEGATIVE | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteBallot.lean` | none (no stage note) | no overall label in header; header mentions PROVED, OPEN | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteCRRAChain.lean` | none (no stage note) | no overall label in header; header mentions PROVED | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteCRRAExistence.lean` | none (no stage note) | no overall label in header; header mentions PROVED | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteCRRAWitness.lean` | none (no stage note) | no overall label in header; header mentions PROVED | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteChain.lean` | none (no stage note) | no overall label in header; header mentions PROVED | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteEconomy.lean` | none (no stage note) | no overall label in header; header mentions PROVED | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteEffects.lean` | none (no stage note) | no overall label in header; header mentions PROVED | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteExistence.lean` | none (no stage note) | no overall label in header; header mentions PROVED | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteHours.lean` | none (no single primary label) | no overall label in header; header mentions OPEN, PROVED | Stage note gives no single primary label to copy. |
| `formal/CompleteLoopVoteHoursWitness.lean` | none (no stage note) | no overall label in header; header mentions PROVED | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteMarket.lean` | none (no stage note) | no overall label in header; header mentions PROVED | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteRange.lean` | none (no single primary label) | no overall label in header; header mentions PROVED, NEGATIVE, OPEN | Stage note gives no single primary label to copy. |
| `formal/CompleteLoopVoteShares.lean` | none (no stage note) | no overall label in header; header mentions PROVED | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteTree.lean` | none (no single primary label) | no overall label in header; header mentions PROVED, PARTIAL | Stage note gives no single primary label to copy. |
| `formal/CompleteLoopVoteTreeBounds.lean` | none (no stage note) | no overall label in header; header mentions PROVED | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteTreeChain.lean` | none (no stage note) | no overall label in header; header mentions PROVED, PARTIAL, NEGATIVE | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteTreeHours.lean` | none (no stage note) | no overall label in header; header mentions PROVED, OPEN | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteTreeHouse.lean` | none (no stage note) | no overall label in header; header mentions PROVED, NEGATIVE | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteTreeOwners.lean` | none (no stage note) | no overall label in header; header mentions PROVED, NEGATIVE, OPEN | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteTreeRange.lean` | none (no stage note) | no overall label in header; header mentions PROVED, NEGATIVE | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteTreeWitness.lean` | none (no stage note) | no overall label in header; header mentions PROVED | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopVoteWitness.lean` | none (no stage note) | no overall label in header; header mentions PROVED | No stage note at base, so no note label to copy. |
| `formal/CompleteLoopWitnesses.lean` | PROVED + NEGATIVE | no overall label in header | Note asserts PROVED for witnesses and NEGATIVE for dropped-hypothesis results; no one primary label. |
| `formal/CompleteLoopWorkers.lean` | PROVED + NEGATIVE | no overall label in header; header mentions NEGATIVE, PROVED | Note asserts PROVED and NEGATIVE per result; no one primary label. |
| `formal/ConnectedEnterpriseDemo.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/ConnectedPayoutPrice.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/ContingentOwnership.lean` | none asserted (previously PROVED) | no overall label in header | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/ContractFormation.lean` | none asserted (previously PROVED) | no overall label in header | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/ContractLifecycle.lean` | none asserted (previously PROVED) | no overall label in header | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/ControlRights.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE, PARTIAL | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/DisputeFinality.lean` | none asserted (previously PROVED) | no overall label in header | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/DomainBoundsControls.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/DynamicIncomplete.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE, PARTIAL, OPEN | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/EndogenousLoopKappa.lean` | none overall; per-gap PROVED/NEGATIVE | no overall label in header; header mentions PROVED, NEGATIVE | Note gives per-gap PROVED/NEGATIVE table; no primary stage label. |
| `formal/EndogenousProfitEquilibrium.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/EnergyComputeOwnership.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/EnterpriseOwnership.lean` | none asserted (previously PROVED) | no overall label in header; header mentions PARTIAL | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/EscPrimitives.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/EscReplacementAndDistribution.lean` | none (no stage note) | no overall label in header; header mentions NEGATIVE | No stage note at base, so no note label to copy. |
| `formal/EscTransition.lean` | PROVED for ESC chain; PARTIAL for roadmap goal | no overall label in header; header mentions PROVED, PARTIAL | Note and Lean both give dual PROVED/PARTIAL labels; no single primary label to copy. |
| `formal/EscrowDispatcher.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/EscrowFundingBridge.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/EscrowSnapshot.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/EventHistory.lean` | none asserted (previously PROVED) | no overall label in header | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/EvidenceAdmission.lean` | none asserted (previously PROVED) | no overall label in header | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/EvidenceCost.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/EvidenceEconomy.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/EvidenceSafety.lean` | none asserted (previously PROVED) | no overall label in header; header mentions PARTIAL | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/ExpenditureMin.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/FactorAllocation.lean` | none asserted (previously PROVED) | no overall label in header; header mentions PARTIAL | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/FeasibleRayCalculus.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/FinanceabilityFrontier.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/FinancingClaims.lean` | none asserted (previously PROVED) | no overall label in header | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/FirmSupply.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/FormationEscrowConnection.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/FormationLedgerBridge.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/FormationLedgerCore.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/FrontierResults.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/FundedProtection.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/HeterogeneousOverlapBridge.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/Inheritance.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/IntegerEscrowCore.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/IntegerEscrowRefinement.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/InteractingFormation.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/IntermediateBottlenecks.lean` | none asserted (previously PROVED) | no overall label in header | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/InvariantLaws.lean` | none asserted (previously PARTIAL) | no overall label in header; header mentions PARTIAL, OPEN | Note asserts no label beyond the Lean header; previous label has no counterpart. |
| `formal/Join1806To1810Path.lean` | none (no stage note) | no overall label in header; header mentions PARTIAL, NEGATIVE | No stage note at base, so no note label to copy. |
| `formal/Join1812PolicyOwnership.lean` | none (no stage note) | no overall label in header; header mentions PARTIAL, OPEN, NEGATIVE | No stage note at base, so no note label to copy. |
| `formal/JointPrimitiveEconomy.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/LaterAssembly.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/LaterClose.lean` | none (no stage note) | no overall label in header; header mentions NEGATIVE | No stage note at base, so no note label to copy. |
| `formal/LaterJoint.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/ManyBuyerEscrow.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/MarkovShocks.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/MultiHouseholdEquilibrium.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/NashBargaining.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/NetworkResilience.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/NewFrontier.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/NonlinearPhysicalBoundary.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/NormalizedCRRAPreferences.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/ObjectiveControls.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OptimalAudit.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/OptimalLotsExecution.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OverlapAllocationStability.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OverlapBoundaryExistence.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OverlapBoundaryStability.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OverlapBoundaryTangent.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OverlapEulerDerivative.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OverlapGlobalWeightUniqueness.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OverlapJointWeightFamily.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OverlapJointWeightGlobal.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OverlapLocalWeightFamily.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OverlapMultipleEquilibria.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OverlapPayoffDomain.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OverlapPayoffFamily.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OverlapPayoffGlobal.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OverlapReferenceLinearization.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OverlapResourceFamily.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OverlapResourceGlobal.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OwnershipCertificates.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OwnershipKKTSufficiency.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OwnershipLimitTools.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/OwnershipStrictSupport.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/PersistentWire.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/PriceCornerCertificates.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/PriceSeparation.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/PrimaryCRRADemand.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/PrimaryCRRAFormation.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/PrimaryCRRAObjective.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/PrimaryEscrow.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/PrimaryLogDemand.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/ProductionChains.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE, PARTIAL | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/ProductionEconomy.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/ProductionProfitEquilibrium.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/ProductiveNetwork.lean` | none asserted (previously PROVED) | no overall label in header | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/RecognitionTransitions.lean` | none asserted (previously PROVED) | no overall label in header | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/ReducedBox.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/ReducedContinuity.lean` | PROVED | OPEN (see reason) | Note PROVED is for seven-file Stage 800 as a whole, retained only as flagged; this file says continuity theorem itself not yet proved. |
| `formal/ReducedGraph.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/ReducedJoint.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/ReputationAttestation.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/RightsObligations.lean` | none asserted (previously PROVED) | no overall label in header | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/RiskWelfare.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/SMDRealization.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/SecondWelfare.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/SecondWelfareWrapper.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/SectorInvestment.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE, PARTIAL | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/SeededClaim.lean` | PROVED | OPEN (see reason) | Note says PROVED; Lean header says deriving continuous continuation map stays OPEN. |
| `formal/SetValuedGND.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/SimultaneousFormation.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/SlackBoundTransfer.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/StochasticEconomy.lean` | none asserted (previously PROVED) | no overall label in header | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/StrictPrimaryParticipation.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/SuppliedOutcomeObstructions.lean` | none (no stage note) | no overall label in header; header mentions NEGATIVE, PARTIAL | No stage note at base, so no note label to copy. |
| `formal/SupplyChainRisk.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE, PARTIAL | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/SupportedOwnershipUniqueness.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/TangentMarketExistence.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/TangentProjection.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/TangentSolverStability.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/TruthfulReporting.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/UncertainChoice.lean` | none asserted (previously PARTIAL, with log utility PROVED) | no overall label in header | Note asserts no label beyond the Lean header; previous label has no counterpart. |
| `formal/UnilateralControl.lean` | none asserted (previously PROVED) | no overall label in header; header mentions NEGATIVE | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/VerificationAtlas.lean` | DOC | no overall label in header; header mentions NEGATIVE, PARTIAL | Note label is DOC, not one of PROVED/PARTIAL/OPEN/NEGATIVE; no primary label among the four. |
| `formal/VoluntaryPrimaryMarket.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/VotingPower.lean` | none asserted (previously PROVED) | no overall label in header | Note asserts no label beyond the Lean header; previous label has no counterpart in the header. |
| `formal/WalrasLNS.lean` | none (no stage note) | no overall label in header | No stage note at base, so no note label to copy. |
| `formal/Witness1028.lean` | none (no stage note) | no overall label in header; header mentions NEGATIVE, PARTIAL | No stage note at base, so no note label to copy. |
| `formal/Witness260.lean` | none (no stage note) | no overall label in header; header mentions NEGATIVE, PARTIAL | No stage note at base, so no note label to copy. |
| `formal/Witness703_711_754.lean` | none (no stage note) | no overall label in header; header mentions PARTIAL | No stage note at base, so no note label to copy. |
| `formal/Witness832.lean` | none (no stage note) | no overall label in header; header mentions NEGATIVE, PARTIAL | No stage note at base, so no note label to copy. |
