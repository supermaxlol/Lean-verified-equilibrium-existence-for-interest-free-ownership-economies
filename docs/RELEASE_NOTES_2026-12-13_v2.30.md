# Release notes: 13 December 2026 (v2.30)

Extends v2.29 (884 modules, 6,453 audited declarations) with Stages 1040–1119 (77 modules, 465 audited
declarations). Stages 1095, 1096 and 1098 are data and simulation work and are not in Lean, so 77 stages
give 77 modules.

- Modules: 961 (was 884). Audited declarations: 6,918 (was 6,453).
- Labels from the stage notes: 63 PROVED, 13 PARTIAL, and one atlas (1099). Several PROVED stages prove
  NEGATIVE statements; 1099 indexes 22 of them.
- One earlier module changed: `ArrowDebreuGeneral` (Stage 261) now imports `MaximumTheorem` instead of
  holding its own copy, so both can be imported together. Its axiom log is byte-identical. Earlier stage
  notes received dated "Update (Stage N)" lines where a new stage closes or narrows their gaps.
- The new modules build with 0 errors and 0 warnings, no `sorryAx`, and every audited declaration
  depends only on `propext`, `Classical.choice` and `Quot.sound`.

**Verification.** The repository's CI workflow, run on the release branch head, did a `lake build` of
the whole library and checked every audited declaration's axioms in the build log, and ran
`scripts/verify_release.py` on the retained evidence. Each of the 77 new modules has its axiom log in
`evidence/axioms/` and its source hash, log hash and audited names in `evidence/verification-manifest.json`.

## Why this release

v2.29 froze the end-to-end theorem at Stage 1028, with the saving share, the saving fractions and the
hours incomes given. This release does two things. It opens new areas around the core: uncertainty,
evidence, Event-State-Contract (ESC) finance, productive networks, governance and verification tools,
and it joins the ESC chain to production and issuance (1100–1105). And it starts deriving the given
parts from households' own choices: saving and dividends in hours at the stationary state, saving
along the transition, CRRA households, optimal saving under shocks, and decentralisation with any
concave utility. Each stage states where it stops.

Each stage below gives its label as its note states it. The number in brackets is the count of
audited declarations.

## What is new

### Part I. Stochastic economics (1040–1049, 10 modules, 74 declarations)

- **1040** `StochasticEconomy` (13): canonical stochastic economy. Status: PROVED.
- **1041** `MarkovShocks` (11): Markov productivity and depreciation shocks. Status: PROVED.
- **1042** `UncertainChoice` (8): consumption, saving and labour under uncertainty. Status: PARTIAL. PROVED for log utility; precautionary saving for other CRRA utility and labour that reacts to future risk are OPEN.
- **1043** `BeliefPrices` (7): heterogeneous beliefs and prices. Status: PROVED.
- **1044** `DynamicIncomplete` (6): dynamic incomplete markets. Status: PROVED.
- **1045** `ContingentOwnership` (6): state-contingent ownership and risk sharing. Status: PROVED.
- **1046** `StochasticExistence` (5): stochastic multi-household equilibrium. Status: PARTIAL. PROVED for the exchange economy above; existence for the dynamic stochastic economy with production and saving is OPEN.
- **1047** `InvariantLaws` (7): stationary distributions. Status: PARTIAL here; existence is closed by Stage 1110 (`MarkovStationary.exists_stationary`). Together the two stages give existence for every finite kernel.
- **1048** `RiskWelfare` (6): welfare under idiosyncratic and correlated shocks. Status: PROVED.
- **1049** `StochasticBoundaries` (5): stochastic stability boundaries. Status: PROVED for the statements; they mark where stability needs contributions, ergodicity and a non-flipping chain.

### Part II. Evidence and trust (1050–1059, 10 modules, 60 declarations)

- **1050** `EvidenceEconomy` (6): the information and evidence economy. Status: PROVED.
- **1051** `EvidenceCost` (9): the cost and incentives of evidence. Status: PROVED.
- **1052** `TruthfulReporting` (6): truthful reporting. Status: PROVED.
- **1053** `OptimalAudit` (3): optimal audit under a budget. Status: PROVED.
- **1054** `CollusionWithholding` (9): collusion, manipulation and withholding. Status: PROVED.
- **1055** `CorrelatedAttesters` (6): multiple attesters and correlated errors. Status: PROVED.
- **1056** `AppealsCorrection` (7): disputes, appeals and correction. Status: PROVED.
- **1057** `EvidenceSafety` (5): safety of evidence-dependent transitions. Status: PROVED.
- **1058** `ReputationAttestation` (5): reputation and repeated attestation. Status: PROVED.
- **1059** `EvidenceFinancing` (4): evidence, verification and financing together. Status: PARTIAL. One equilibrium determining evidence quality, audit rates and the financing of the Stage 1024 economy together is OPEN.

### Part III. Event-State-Contract finance (1060–1069, 10 modules, 97 declarations)

- **1060** `EscPrimitives` (9): ESC primitives. Status: PROVED.
- **1061** `EventHistory` (10): Event histories. Status: PROVED.
- **1062** `EvidenceAdmission` (10): Evidence admission. Status: PROVED.
- **1063** `RecognitionTransitions` (7): Recognition transitions. Status: PROVED.
- **1064** `RightsObligations` (7): Rights and obligations. Status: PROVED.
- **1065** `ContractFormation` (7): Contract formation. Status: PROVED.
- **1066** `ContractLifecycle` (8): Contract lifecycle. Status: PROVED.
- **1067** `FinancingClaims` (21): Financing claims, waterfalls and loss. Status: PROVED.
- **1068** `DisputeFinality` (12): Disputes and finality. Status: PROVED.
- **1069** `EscTransition` (6): The ESC transition theorem. Status: PROVED for the ESC chain. PARTIAL for the roadmap goal. Stages 1100-1105 link the chain to the productive network economy of Stage 1079. Stage 1105 (`settlement_finances_issuance`) links settlement to Stage 1024 issuance, assuming the settled amount matches investment.

### Part IV. Productive networks (1070–1079, 10 modules, 38 declarations)

- **1070** `ProductiveNetwork` (5): a general productive network. Status: PROVED.
- **1071** `ProductionChains` (4): equilibrium across production chains. Status: PROVED.
- **1072** `IntermediateBottlenecks` (4): intermediate goods, inventories and bottlenecks. Status: PROVED.
- **1073** `CapacityReplacement` (4): capacity, replacement and obsolescence. Status: PROVED.
- **1074** `SectorInvestment` (5): investment allocation across sectors. Status: PROVED.
- **1075** `EnterpriseOwnership` (3): ownership and finance across enterprises. Status: PROVED.
- **1076** `SupplyChainRisk` (3): supply-chain risk sharing and default transmission. Status: PROVED.
- **1077** `FactorAllocation` (3): allocation across energy, land, labour and capital. Status: PROVED.
- **1078** `NetworkResilience` (4): network resilience. Status: PROVED.
- **1079** `IntegratedNetwork` (3): integrated network equilibrium. Status: PARTIAL. One theorem in which enterprises, cross-holdings, factor choice and household saving are all chosen together is OPEN.

### Part V. Governance (1080–1089, 10 modules, 39 declarations)

- **1080** `ControlRights` (4): control versus financial rights. Status: PROVED.
- **1081** `VotingPower` (4): voting power rules. Status: PROVED.
- **1082** `CoalitionBargaining` (4): coalitions and bargaining. Status: PROVED.
- **1083** `CaptureConcentration` (4): capture and concentration. Status: PROVED.
- **1084** `UnilateralControl` (3): mechanisms against unilateral control. Status: PROVED.
- **1085** `AccessFinance` (4): access to assets and finance. Status: PROVED.
- **1086** `Inheritance` (6): inheritance and intergenerational distribution. Status: PROVED.
- **1087** `TaxRedistribution` (4): taxation, redistribution and common infrastructure. Status: PROVED.
- **1088** `GovernanceComparison` (4): comparing governance systems. Status: PROVED.
- **1089** `GovernanceWelfareTheorem` (2): ownership, control, governance and welfare. Status: PARTIAL. The parts are joined by conjunction; deriving the rules as households' own choice, or ranking whole systems by welfare, is OPEN.

### Part VI. Verification tools (1090–1099, 7 modules, 50 declarations)

- **1090** `CertifiedAlgorithms` (5): certified algorithms with error bounds. Status: PROVED.
- **1091** `ErrorBounds` (3): error bounds for numerical fixed points. Status: PROVED.
- **1092** `IntervalParameters` (4): interval parameters. Status: PROVED.
- **1093** `ParameterRobustness` (4): robustness to parameter error. Status: PROVED.
- **1094** `ConstitutionComparison` (2): comparison of constitutions. Status: PROVED.
- **1097** `SoftwareRefinement` (6): refinement from specification to executable code. Status: PROVED (for these two functions only).
- **1099** `VerificationAtlas` (26): verification, replication and empirical-boundary atlas. Status: atlas.

### Part VII. ESC finance in the productive economy (1100–1105, 6 modules, 22 declarations)

- **1100** `EventEconomy` (4): a unified event-driven economy. Status: PROVED.
- **1101** `EventsToStates` (3): events and evidence to valid recognised states. Status: PROVED.
- **1102** `StatesToRights` (6): recognised states to consistent rights and obligations. Status: PROVED.
- **1103** `ContractsToProduction` (2): contracts to funding, ownership, investment and production. Status: PROVED.
- **1104** `DynamicSettlement` (4): execution, settlement, disputes and governance over time. Status: PROVED.
- **1105** `InstitutionalFinance` (3): end-to-end institutional-finance theorem. Status: PARTIAL.

### Part VIII. Household choice, stochastic production, stationary laws (1106–1110, 5 modules, 29 declarations)

- **1106** `HouseholdSaving` (5): saving from household choice at the stationary state. Status: PROVED (stationary state).
- **1107** `DividendHours` (6): dividend income inside the hours decision. Status: PROVED (stationary state).
- **1108** `StochasticProduction` (12): a stochastic economy with production and saving. Status: PARTIAL.
- **1109** `ReproductionEquilibrium` (4): the infinite-horizon equilibrium path is the reproduction path. Status: PARTIAL.
- **1110** `MarkovStationary` (2): stationary laws for every finite Markov kernel. Status: PROVED.

### Part IX. CRRA households (1111–1115, 5 modules, 33 declarations)

- **1111** `CRRAPrecaution` (8): precautionary saving for every CRRA level. Status: PROVED.
- **1112** `CRRATree` (8): the ownership tree with CRRA households. Status: PARTIAL.
- **1113** `CRRADemandContinuity` (6): CRRA demand moves continuously with state prices. Status: PROVED.
- **1114** `CRRATreeBellman` (9): holding the CRRA tree is optimal. Status: PROVED.
- **1115** `RetentionLoopCRRA` (2): the retention vote inside the infinite loop, for CRRA households. Status: PROVED.

### Part X. Saving along the path and decentralisation (1116–1119, 4 modules, 23 declarations)

- **1116** `OwnerTransition` (4): a log owner saves the share β along any return path. Status: PROVED.
- **1117** `OwnerSavingPath` (5): saving chosen by owners along the transition. Status: PARTIAL.
- **1118** `StochasticOptimal` (7): saving `α β` under shocks is optimal against every plan. Status: PROVED.
- **1119** `ConcaveDecentral` (7): decentralising the optimum with any concave utility. Status: PARTIAL.

## What is closed

- The 1047 gap: every finite Markov kernel has a stationary law (1110).
- Saving and dividend income in hours derived at the stationary state (1106, 1107).
- Holding the ownership tree is optimal for every CRRA level `γ ≠ 1` (1114), and the retention vote
  works inside the infinite loop for CRRA households (1115).
- Under Markov shocks with full depreciation and log utility, saving `αβ` of output is optimal against
  every plan that meets transversality (1118).
- A log owner's saving rule is optimal for any path of returns (1116), and owners' saving along the
  transition is derived in closed form (1117).
- The planner-market equivalence of Stage 1002 holds for any concave utility (1119).

## Open after v2.30

- One dynamic equilibrium that joins ESC claims, production, household choice and governance.
- The settled amount derived from claims and market clearing, rather than assumed equal to the
  investment it funds (1105).
- The holdings `κ_i`, which the Euler equality leaves undetermined.
- The return and wage in the productive network from households' choices (1079).
- Optimal saving under shocks with partial depreciation `δ < 1` (1108), and multi-household
  existence with production under uncertainty (1046).
- Euler supergradients for the Class B optimum of 1038 (1119), and convergence of the owner path for
  `δ < 1` (1117).
- Software refinement beyond the two functions of 1097.
