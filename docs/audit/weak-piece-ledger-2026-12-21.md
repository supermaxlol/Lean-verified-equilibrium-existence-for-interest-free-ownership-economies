# Weak-piece ledger — archive scan, 2026-12-21

Source: read-only scan of `closure-backfill-archive-019abda`, reported 12:54 Dhaka.
Scope: 808 changed formal files, 1,712 added theorems (791 NEGATIVE-type, 806 witness-named).
Method: syntactic/conservative — counts below are a floor, not a semantic census.
Witness application-by-name is otherwise strong: 755/806 claim a theorem and apply at least one claimed name.

Status note: stages 1050 (EvidenceEconomy) and 1052 (TruthfulReporting) already received
composition NEGATIVEs in re-add commit `8505856` (`EvidenceEconomy.lean:86-96` dropping `hp`;
`TruthfulReporting.lean:88-102` dropping `hk2`), pending CI `50746128612`. They are marked
FIXED-PENDING-CI below and should not be re-queued unless that CI fails on them.
Everything else is OPEN, unfixed, report-only per instruction.

## 1. Pure-arithmetic NEGATIVEs (18) — drop no named hypothesis

| File (formal/) | Line | Stage | Status |
|---|---|---|---|
| AdversarialComputeEvidence | 125 | 1143 | OPEN |
| AppealsCorrection | 87 | 1056 | OPEN |
| CollusionWithholding | 91 | 1054 | OPEN |
| DividendFloor | 239 | 792 | OPEN |
| DomainAtlas | 415 | 1027 | OPEN |
| EndogenousEntryScale | 864 | 854 | OPEN |
| EnergyFundEquilibrium | 96 | 817 | OPEN |
| EvidenceCost | 78 | 1051 | OPEN |
| EvidenceFinancing | 73 | 1059 | OPEN |
| IntervalParameters | 71 | 1092 | OPEN |
| OwnerSavingPath | 231 | 1117 | OPEN |
| RecurrentFloor | 289 | 796 | OPEN |
| ReducedContinuity | 199 | 800 | OPEN |
| RiskAdjustedComputeEquityValuation | 585 | 1210 | OPEN |
| RiskTransfer | 80 | 808 | OPEN |
| SavingRate | 56 | 938 | OPEN |
| TruthfulReporting | 79 | 1052 | FIXED-PENDING-CI (8505856) |
| VerificationAtlas | 115 | 1099 | OPEN |

## 2. Concrete single-conclusion NEGATIVEs, no retained hypotheses, tactic-only (38)

BeliefPrices:111 st1043 · CapacityReplacement:119 st1073 · CaptureConcentration:116 st1083 ·
ChosenContributions:169 st819 · ComputeControllerPrivateBenefits:726 st1232 ·
ComputeEquityIssueClearing:421 st1208 · ConstitutionEquilibrium:150 st806 ·
ConstraintLowersShares:91 st918 · ContingentOwnership:120 st1045 · ControlRights:91 st1080 ·
DisputedFund:321 st790 · DynamicOwnershipVoteCaps:992 st1231 · EscPrimitives:190 st1060 ·
EventHistory:118 st1061 · EvidenceAdmission:153 st1062 · FactorShares:102 st928 ·
FinancingClaims:218 st1067 · GovernanceComparison:104 st1088 · HolderFixedPoint:108 st965 ·
HolderHoursResponse:76 st974 · HolderLabour:70 st958 · HorizonGap:131 st889 ·
JointResources:61 st975 · LabourIncomeEffect:77 st954 · ManySaverExist:136 st968 ·
ManySaverMap:128 st984 · MarkovShocks:159 st1041 · PatienceSpillover:80 st932 ·
ProductiveConstitution:280 st823 · SeededClaim:145 st797 · ShockIncidence:133 st807 ·
StochasticExistence:144 st1046 · SystemicCrisisAndContagion:992 st1394 ·
TaxRedistribution:103 st1087 · TrancheContract:108 st803 · TrancheFromProduction:127 st820 ·
TwoSaverMonotone:128 st963 · UnequalSaveClosed:89 st955. All OPEN.

## 3. Numeric-retained NEGATIVEs (13)

AccessFinance:78 st1085 · CRRAOverlapSaving:315 st1034 ·
ComputeBudgetWalrasConsistency:995 st1243 · EvidenceEconomy:81 st1050 (FIXED-PENDING-CI) ·
ForeseenPool:354 st503 · HonestPool:179 st500 · Inheritance:120 st1086 ·
IntermediateBottlenecks:121 st1072 · OperatorCapacityInvestment:569 st1161 ·
RecognitionTransitions:133 st1063 · ReputationAttestation:87 st1058 ·
ReserveExit:226 st1033 · SoftwareRefinement:84 st1097. Rest OPEN.

## 4. Component-target NEGATIVEs (4) — test a component, not the composition headline

EvidenceEconomy:81 st1050 (FIXED-PENDING-CI) · TruthfulReporting:79 st1052 (FIXED-PENDING-CI) ·
RiskWelfare:101 st1048 OPEN · MarkovShocks:175 st1041 OPEN.

## 5. Component-only witnesses (3)

AnticipatedCycle:201 st794 · ExpectedFloor:148 st798 · LaterClaims:210 st799. All OPEN.

## 6. Pure-arithmetic witness statements (17)

OnlyTopHolds:80 st924 · LemonsLoop:67 st760 · RamseySufficient:130 st980 ·
CostFloor:158 st709 · IncomeFloor:307 st688 · SelfSustaining:172 st687 ·
DomainAtlas:407 st1027 · SavingRate:46 st938 · PriceMonotone:74 st558 ·
ManySaverOrder:122 st970 · AdversarialComputeEvidence:114 st1143 ·
IntervalParameters:58 st1092 · RiskTransfer:66 st808 · VerificationAtlas:102 st1099 ·
OwnerSavingPath:217 st1117 · RiskAdjustedComputeEquityValuation:567 st1210 ·
LogCapFloor:123 st571. All OPEN.

## Totals

- Flagged entries: 93 (18 + 38 + 13 + 4 + 3 + 17); some stages appear in two classes
  (e.g. 1050, 1052, 1027, 938, 1117, 1143, 1092, 808, 1099, 1210), so unique stages < 93.
- Already addressed in 8505856 pending CI: 1050, 1052.
- Fix standard per stage: NEGATIVE retains every other headline hypothesis and drops
  exactly one named hypothesis; witness applies the stage's own headline by name.
  A rename or weaker lemma does not count as fixed.
- Suggested order after a green head + harvest: class 1 first (clearest failures),
  then 4/5 (headline mismatch), then 2/3/6 in stage order, batched ≤25 stages per CI cycle.
