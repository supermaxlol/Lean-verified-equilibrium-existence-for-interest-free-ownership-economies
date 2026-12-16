# Overlap audit — Stages 1467–1516 Full Formula drafts vs published formal + post-wage drafts

Date: 2026-12-16. Separate audit only: no draft, repo, or status file was
edited, nothing integrated or pushed.

Scope audited, read-only:

- Drafts: `~/workspace/drafts-1467-1516/` — all 50 Lean files
  (1467–1516) plus `ROADMAP_FULL_FORMULA_1467_1516.md`.
- Published formal base: `~/workspace/lean-local-check/repo/formal/`
  (1,261 modules).
- Post-wage drafts: `~/workspace/drafts-1417-1466/` (47 Lean files +
  3 notes), including its `OVERLAP_AUDIT_1417_1466.md`.

Method: per draft, (a) actual `import`s, (b) qualified existing names
referenced in code outside the header docstring and `#print axioms`
lines, split by whether the use is inside a `cited_*` declaration or in
a theorem feeding the headline, (c) its own new structures/definitions/
headline, (d) nearest existing module and nearest sibling/post-wage
draft by mechanism. Every qualified name below was grep-verified to
exist as a declaration in `formal/` (66 distinct qualified names; all
66 exist, including `noncomputable def`/`abbrev` cases such as
`BenchmarkEconomicModels.ramseyNetRate`,
`IdentificationLimits.r0Economy/r1Economy/regimeObservables`,
`OWRVUpkeepBridge.projectSys`,
`RegimeComparisonFrame.replacementShare`). No citation is broken; the
problem is not existence, it is non-use.

## Classification definitions

- **COMPOSE** — an existing theorem/type is actually used in a
  non-`cited_*` theorem that feeds the stage headline/bridge headline.
  Keep, deleting the redundant `cited_*` token.
- **BRIDGE-INTERFACE** — the stage names a genuinely new interface
  quantity/definition for the formula layer (detachment, buffer,
  falsifier, crisis gap, …) with no exact counterpart already proved,
  but as drafted it is a scalar layer beside the base: the cited leg
  is token and the quantity is not derived from the imported object.
  Keep only after wiring: derive the quantity from, or state the
  headline over, the named existing module, and put the cited theorem
  inside the headline proof.
- **DROP-DUPLICATE** — the headline is generic scalar/set arithmetic,
  a scalar restatement of a stronger existing result, a copy of a
  sibling draft in this branch or of a post-wage draft, or a capstone
  conjunction of supplied legs. Drop as a stage; fold any residual
  definition into the named keeper.

## Counts

| Class | Count | Stages |
| --- | ---: | --- |
| COMPOSE | 3 | 1477, 1496, 1497 |
| BRIDGE-INTERFACE | 24 | 1468, 1469, 1471, 1473, 1474, 1475, 1476, 1478, 1479, 1480, 1482, 1484, 1486, 1487, 1488, 1490, 1491, 1492, 1504, 1505, 1507, 1510, 1514, 1515 |
| DROP-DUPLICATE | 23 | 1467, 1470, 1472, 1481, 1483, 1485, 1489, 1493, 1494, 1495, 1498, 1499, 1500, 1501, 1502, 1503, 1506, 1508, 1509, 1511, 1512, 1513, 1516 |
| Total | 50 | 1467–1516 |

## Systemic findings

### 1. Token `cited_*`: 51 of 51 unused in any headline

There are 51 `cited_*` declarations (1467–1491: 21 `theorem cited_leg`,
4 `abbrev cited_leg`, plus 1478's extra `cited_sustainable_leg`;
1492–1516: 25 `abbrev citedX`). Grep over code bodies, excluding the
declaration itself and `#print axioms`: **zero** of the 51 is referenced
anywhere else, in particular in no `headline`/bridge headline. The
second half repeats the same five tokens: `citedAccessors`
(`@CanonicalEconomicState.accessors_eq_fields`) ×7, `citedKernelMono`
(`@FiniteHorizonEndogenousExistence.kernelAt_mono`) ×5,
`citedKernelSubset` (`@WholeDomainSuccessorClosure.kernel_subset_domain`)
×5, `citedApproxAntitone` (`@WholeDomainSuccessorClosure.approx_antitone`)
×3, `citedKernelMaximal` (`@WholeDomainSuccessorClosure.kernel_maximal`)
×2 — mostly in stages whose scalar headline has nothing to do with that
theorem (e.g. `kernelAt_mono` cited by 1492 holdout, 1499 TEER, 1505
reflexive Γ, 1508 compression, 1513 negative atlas; `accessors_eq_fields`
by 1494 detachment, 1498 post-wage income, 1502 compute share, 1507
meaning, 1510 doors, 1514 empirical gate). This is the same token-citation
pattern the 1417–1466 audit found in `cited_distribution_leg`, now
universal. It also means the 1467–1491 header template claim — "It
composes the existing base named under Built on; it does not redefine
the state, the viability kernel, ESC settlement, or any organ" — is
false in substance for 24 of those 25 stages (all but 1477; 1480
composes only outside its headline): they import and cite, they do not
compose, and several do redefine (below). Headers should be corrected
at integration, not before.

### 2. Only 4 of 50 drafts use the base outside `cited_*`; only 3 in the headline

- 1477: `contested_le_error` is proved by
  `AppealsCorrection.appeal_helps` and feeds `headline`. COMPOSE.
- 1480: `ranking_preserved` is proved by `AllocationVote.same_ranking`,
  but `headline` is only `allocated_mono_value` + zero-weight; the
  composed leg is excluded from the headline. BRIDGE-INTERFACE until
  the headline includes it.
- 1496: `upkeep_split` invokes `OWRVUpkeepBridge.owners_surplus`
  (`have h := …; linarith`) and feeds `owrv_formula_bridge` — real
  composition, but the identity is ring-trivial, so the composition
  carries no mathematical weight. COMPOSE, thin.
- 1497: `componentTotal` is defined over
  `CanonicalEconomicState.State` via `capital/cash/reserve` accessors
  and `component_total_eq_fields`/`economic_formula_bridge` rewrite
  with `accessors_eq_fields`. The only draft whose headline is stated
  over an imported type. COMPOSE.

Every other draft's headline is proved from its own scalar definitions
alone. Imports total 53 lines over 22 distinct formal modules
(`WholeDomainSuccessorClosure` ×12, `CanonicalEconomicState` ×10,
`FiniteHorizonEndogenousExistence` ×7, `DelayedClaims`,
`ConstitutionComparison`, `OWRVUpkeepBridge`, `IdentificationLimits`
×2 each, 15 modules ×1; all 22 exist in `formal/`). No draft imports
another 1467–1516 draft, any post-wage draft, or any TEER draft:
neighbours are prose-cited only, by the headers' own admission. Hence
the capstones (1511, 1512, 1513, 1516) cannot and do not assemble the
branch — they restate supplied legs over fresh scalars/sets.

### 3. Redefinitions, by primitive

- **State S**: 1467 `MeasuredComponents` (capital/compute/cash/reserve/
  escrow/claimsMeasured) is a parallel state record with no map from
  or to `CanonicalEconomicState.State` (1317); 1502 `computeShare K Kc`
  takes bare scalars, not `State.computeCapacity`; 1497 is the correct
  pattern but `componentTotal` omits compute/escrow/ownership/
  institutional, so even it is a partial total. 1467 also shadows
  claims (`claimsMeasured`) with no link to `FinancingClaims`/
  `ExactClaims`/`ComputeClaims`.
- **Kernel V∞**: never defined. No draft defines `V∞ = ⋂ₙ Vₙ`,
  `Pre`, or instantiates `SuccessorViabilityKernel` (1324) /
  `KernelAt` (1326); kernel stages substitute margins (1470, 1472),
  generic set inclusion (1495, 1499 `regime_transport`, 1501, 1511,
  1516), survival scalars (1500, 1503), or an assumed `∀ n, 0 ≤ buffer n`
  (1512). `kernel_subset_domain`/`kernel_maximal`/`approx_antitone`/
  `mem_kernel_iff_path`/`kernelAt_mono` appear only as tokens.
- **ESC**: no draft imports `EscPrimitives`, `ESCIntegratedSettlementEquilibrium`,
  `EconomicEventRecognition`, or `ESCBookBudgetDynamics` (the last is
  mentioned only inside 1469's `cited_leg` statement types, via the
  transitive import). Shadows: 1469 `settlementError`, 1474/1481
  delay-cost over `DelayedClaims` scalars, 1510 six door scalars
  (recognise/finance/allocate/transfer/enforce/contest) with no ESC
  object behind any door.
- **Organs**: `formal/` contains no organ module (grep for
  five-organ/spotlight/watcher: no matches), so there is nothing to
  compose — but 1479 `OrganWeights` redefines the organs as five
  weights (two memories collapsed to one `memoryWeight`, then omitted
  from `sparseScore`, making memory-independence true by construction,
  not a finding), and 1480 spotlight / 1481 brake / 1482 skin / 1483
  watcher are scalar shadows (`weight*value`, `rate*delay`,
  `capacity-inflow`, `detachment*auditRate`). The withdrawn
  memory-benefit and reflexive-feedback claims are not revived as
  theorems — 1479/1505 preserve the NEGATIVE — but 1479's construction
  must not be cited as evidence for sparseness.
- **Γ (decision architecture)**: 1468 `JointComponents` (labour/
  distribution/allocation/issuance/retained, summed) is a scalar Γ
  with no derivation from `EndogenousDateConsistency.DerivedSelection`
  (cited token only); 1501 governance Γ is generic menu inclusion;
  1505 reflexive Γ is `iterateRedesign (g : ℝ → ℝ)`, function iteration
  over scalars. "Γ derived jointly, not supplied" (roadmap 1468) is
  not proved anywhere in the branch.
- **Rights / claims / power**: 1486 `PowerLevels`
  (productive/institutional/constitutional) is a fresh record not
  derived from `ControlRights`, `VotingPower`, or
  `PowerConcentration` (all cited as tokens in 1486–1488); 1487
  gatekeeper margin does not use `ControlRights.gain` in its headline;
  1488 `institutionalPowerMeasure = weight/total` is not derived from
  `VotingPower.Decisive`. P9's separation is asserted by record layout,
  not proved against the base.

### 4. Scalar-copy families (intra-branch duplication)

The 50 headlines reduce to a handful of arithmetic shapes, repeated
under formula names: difference (`a-b`: 1467 slack, 1471, 1473/1494
detachment — defined identically twice — 1482, 1486 gaps, 1490, 1499,
1509), product (`a*b`: 1474/1481 `rate*delay` — identical — 1475/1483
audit shrinkage `d*(1-a)` vs `d-d*a` — algebraically identical — 1480,
1485, 1507), ratio (`a/b`: 1488, 1492, 1502, 1508), sum (1467, 1468,
1469, 1487, 1510), min-of-margins (1470, 1472), set inclusion
(1495, 1499, 1501, 1511, 1516), decay (1500 `p^(n+1)`, 1503 halving).
Keeping one canonical copy of each shape and dropping the rest is
where most of the 23 DROP-DUPLICATE verdicts come from.

### 5. Post-wage (1417–1466) overlap

Direct overlap is narrow but real: 1498 `postWageIncome dividend =
dividend + 0` duplicates post-wage `HouseholdIncomeWithoutWages.income`
/ `income_zero_wage` / `income_floor_of_dividend_floor` and
`OwnershipDividendDistribution.dividend_floor`, without importing
either; 1472's `postWageMargin` field and 1499's TEER bridge name the
neighbouring regimes without composing 1447–1451 (regimes) or any TEER
draft. No other 1467–1516 draft duplicates a post-wage mechanism; the
branches are disjoint scalar layers, which is itself the finding —
the roadmap's "post-wage as regime inside the formula" is not
formalised by 1498/1472 as drafted. Status labels in-branch: 31
PARTIAL, 19 "PROVED (as stated)" — the latter are exactly the generic
scalar/set stages, so PROVED-as-stated must not be read as formula
content proved.

## Per-stage audit

"Imported + composed" lists the exact grep-verified existing names in
code; **token** = appears only inside `cited_*`, unused in headline.

| Stage | Class | Imported + composed (exact) | Flags |
| --- | --- | --- | --- |
| 1467 CanonicalFormulaState | DROP-DUPLICATE | `CanonicalEconomicState` — token: `Coherent`, `capital`, `witnessState`, `witness_coherent_and_values` | **State+claims redefined**: `MeasuredComponents` parallel record, no map to `State`; total/slack generic; superseded by 1497 done properly. Fold measurement reading into 1497. |
| 1468 DerivedDecisionArchitecture | BRIDGE-INTERFACE | `EndogenousDateConsistency` — token: `derived_selection_exists` | **Γ redefined** as `JointComponents` sum; "derived jointly" not proved. Keep only if components are derived from `DerivedSelection`/`ctxOf`. |
| 1469 AssembledTransition | BRIDGE-INTERFACE | `CanonicalEconomicState` — token: `CanonicalStep`, `State`, `canonicalStep_projects`, `projectDynamic` (+ transitive `DynamicComputeEquilibriumState.Step`, `ESCBookBudgetDynamics.stepStocks` in cited statement) | **T/ESC shadow**: `LayerErrors` sum incl. `settlementError`; no transition composed. Wire error bound to `CanonicalStep`. |
| 1470 ViabilityKernelNonempty | DROP-DUPLICATE | `WholeDomainSuccessorClosure` — token: `kernel_nonempty_witness` | **Kernel shadow**: `KernelMargins`/`weakestMargin` min-arithmetic; headline does not prove kernel nonempty (cited witness does). Duplicate shape of 1472; buffer interface is 1471. |
| 1471 BufferDistance | BRIDGE-INTERFACE | `BufferStarvation` — token: `buffer_starvation_witness` | Buffer/persistence-margin definition is new vocabulary; derive distance from kernel/domain (1324/`ViabilityForever`) instead of supplied threshold; cited starvation witness is tangential. |
| 1472 RegimeComparisonKernel | DROP-DUPLICATE | `RegimeComparisonFrame` — token: `regime_comparison_witness`, `replacementShare` | **Kernel+regime shadow**: supplied `RegimeMargins`, no kernel inclusion proved; min duplicate of 1470; post-wage regime named, not composed (cf. 1447–1451). Existing frame is stronger. |
| 1473 ValuationDetachment | BRIDGE-INTERFACE | `FundamentalClaimValuation` — token: `bubble_boundary_negative` | Canonical `detachment = valuation - reconciled` definition; keep as the one copy (1494 redefines it). Wire to `fundamental_claim_valuation`/`ForwardValuation`. |
| 1474 ReconciliationDelay | BRIDGE-INTERFACE | `DelayedClaims` — token: `due`, `paid`, `sum_paid` (+ `ClaimsCycle.frac`) | Canonical delay→detachment `rate*delay`; **claims/settlement shadow**. Keep one copy (1481 identical); derive rate/delay from `DelayedClaims`. |
| 1475 AuditReconciliation | BRIDGE-INTERFACE | `OptimalAudit` — token: `deter_all_iff` | Canonical audit shrinkage `d*(1-a)`; keep one copy (1483 identical algebra). Compose `deter_all_iff`/`budget_short` in headline. |
| 1476 UpstreamRedesignKernel | BRIDGE-INTERFACE | `ConstitutionComparison` — token: `no_dominance` | Redesign margin `margin+gain-cost`; keep one copy (1509 duplicate). Note cited `no_dominance` cuts against unconditional enlargement — headline assumes gain>cost; state that honestly when wiring. |
| 1477 ContestabilityKernel | COMPOSE | `AppealsCorrection.appeal_helps` — **composed in headline** via `contested_le_error`; `cited_leg` repeats it, token | Scalar `contestedError = error*appealEffect` is exactly `appeal_helps`'s statement; keep, delete duplicate `cited_leg`. Kernel enlargement itself not proved — headline is error shrinkage only. |
| 1478 SwitchableUpkeepKernel | BRIDGE-INTERFACE | `OWRVUpkeepBridge` — tokens: `owners_surplus`, `sustainable_iff`, `projectSys` (+ `OWRV.RecursiveViability`) | Switchable-vs-fixed upkeep is new interface; two cited legs, both token. Wire `sustainable_iff` with switchable upkeep substituted; overlaps 1496. |
| 1479 SparseOrganArchitecture | BRIDGE-INTERFACE | `SeparationOfComputePowers` — token: `Powers`, `Separated`, `separation_not_stability` | **Organs redefined** as weights; memory omitted by construction (tautology, not evidence); two memories collapsed; cited separation result unrelated. Keep only with organ-capacity mapping + NEGATIVE preserved. |
| 1480 SpotlightAllocation | BRIDGE-INTERFACE | `AllocationVote.same_ranking` — composed in `ranking_preserved`, **excluded from headline**; `cited_leg` token | **Organ shadow**: `allocatedAmount = weight*value`. Promote to COMPOSE by putting `ranking_preserved` in headline. |
| 1481 BrakeDelay | DROP-DUPLICATE | `DelayedClaims` — token: `net`, `net_eq` | **Organ shadow + scalar copy**: `brakeDelayCost = rate*delay` identical to 1474; `remainingMargin` duplicate of 1471 shape. Fold brake reading into 1474. |
| 1482 SkinBoundary | BRIDGE-INTERFACE | `BoundaryInterior` — token: `sqrt_lip` | **Organ shadow**: `netInflux`/`skinSlack = capacity-inflow`; cited boundary-optimum leg irrelevant. Keep only if capacity/inflow derived from domain boundary (1324). |
| 1483 WatcherAudit | DROP-DUPLICATE | `RandomAudit` — token: `ic_pair_iff` | **Organ shadow + scalar copy**: `residualDetachment = d - d*a` identical to 1475. Fold watcher reading into 1475. |
| 1484 NestedKernelGeometry | BRIDGE-INTERFACE | `ConstitutionComparison` — token: `ownership_vs_debt` (+ `DebtCascade.pD/pO`) | Crossover gap `slope*(share-crossover)` is new interface (empirical a*); no nested/flat kernels present. Instantiate with actual kernel sets or label PARTIAL-scalar. |
| 1485 OwnershipCommonShock | DROP-DUPLICATE | `ShockSharing` — token: `eqEntrepreneur`, `eqOutsider`, `equity_conserves` | Scalar copy: `ownershipLoss = share*shock`; existing `equity_proportional`/`equity_conserves`/`debt_shifts_to_entrepreneur` stronger. Fold as corollary there if wanted. |
| 1486 ClaimConversionPower | BRIDGE-INTERFACE | `PowerConcentration` — token: `gap_mono` | **Rights/power redefined**: `PowerLevels` record, P9 separation by layout. Derive levels from `ControlRights`/`VotingPower`/`PowerConcentration`. |
| 1487 GatekeeperConversion | BRIDGE-INTERFACE | `ControlRights` — token: `gain`, `aligned_iff` | Lifecycle margin sum generic; keep only if `entryGain` is `ControlRights.gain` composed in headline. |
| 1488 InstitutionalPowerMeasure | BRIDGE-INTERFACE | `VotingPower` — token: `Decisive`, `decisive_mono` | **Rights shadow**: `weight/total` ratio (duplicate shape 1492/1502/1508), not derived from `Decisive`. Wire measure to decisive sets. |
| 1489 FormulaIdentification | DROP-DUPLICATE | `IdentificationLimits` — token: `RegimeValid`, `r0Economy`, `r1Economy`, `regime_not_identified_from_observables` | Scalar copy: `identificationGap = observed-predicted` (1473 shape), `observableOf = x^2` toy; cited non-identification result is the real content. Fold tolerance into 1491. |
| 1490 SimplerBaselineComparison | BRIDGE-INTERFACE | `BenchmarkEconomicModels` — token: `ramseyNetRate`, `ramsey_net_rate_pos` | Baseline-advantage definition is new interface; cited Ramsey leg irrelevant. Wire to `matched_primitives` comparison. |
| 1491 PreregisteredFalsifier | BRIDGE-INTERFACE | `IdentificationLimits` — token: `more_of_same_data_no_help`, `r0Economy`, `r1Economy`, `regimeObservables` (+ `ObservableMap.ObservableVector`) | Falsifier/tolerance definition is new interface; keep as formal statement only, no empirical claim. Absorb 1489's gap. |
| 1492 HoldoutDiscipline | BRIDGE-INTERFACE | `FiniteHorizonEndogenousExistence` — token: `citedKernelMono = kernelAt_mono` | Bonferroni-style `adjustedThreshold = a/m` interface; cited kernel leg wholly irrelevant — replace citation. Ratio shape duplicates 1488/1502/1508. |
| 1493 PersistencePrediction | DROP-DUPLICATE | `WholeDomainSuccessorClosure` — token: `citedKernelSubset = kernel_subset_domain` | Scalar copy: `remainingBuffer = b - n*d` duplicates 1471 persistence margin; no kernel/persistence composed. Fold into 1471. |
| 1494 DetachmentPrediction | DROP-DUPLICATE | `CanonicalEconomicState` — token: `citedAccessors = accessors_eq_fields` | **Redefines `detachment`** identically to 1473; `detachment_bound_of_delay` assumes its conclusion (`:= h`). Import 1473/1474 instead. |
| 1495 KernelEnlargementPrediction | DROP-DUPLICATE | `WholeDomainSuccessorClosure` — token: `citedKernelMaximal = kernel_maximal` | **Kernel shadow**: generic `V ⊆ W → s ∈ W`, `V ⊂ W` set lemmas; duplicate of 1499/1501/1511/1516 inclusion shape. No kernel present. |
| 1496 OWRVFormulaBridge | COMPOSE | `OWRVUpkeepBridge.owners_surplus` — **composed in headline** via `upkeep_split`; `citedOwnersSurplus` token duplicate | Thin: identity is ring-trivial, composition carries no weight; overlaps 1478 upkeep. Keep as the OWRV bridge, delete token abbrev, ideally state via `sustainable_iff`. |
| 1497 EconomicFormulaBridge | COMPOSE | `CanonicalEconomicState.State`, `capital`, `cash`, `reserve`, `accessors_eq_fields` — **composed in headline**; `citedAccessors` token | Only headline over imported type. Flag: `componentTotal` omits compute/escrow/ownership/institutional — partial total, not S. Absorb 1467/1502 readings here. |
| 1498 PostWageFormulaBridge | DROP-DUPLICATE | `CanonicalEconomicState` — token: `citedAccessors = accessors_eq_fields` | **Post-wage duplicate**: `postWageIncome = dividend + 0` restates `HouseholdIncomeWithoutWages.income_zero_wage`/`income_floor_of_dividend_floor` + `OwnershipDividendDistribution.dividend_floor`; imports neither post-wage draft nor state content. |
| 1499 TEERFormulaBridge | DROP-DUPLICATE | `FiniteHorizonEndogenousExistence` — token: `citedKernelMono = kernelAt_mono` | Scalar copy: `reproductionSurplus = output-upkeep` (difference family) + generic `regime_transport` inclusion (1495 shape); no TEER/regime object composed. |
| 1500 StochasticFormulaKernel | DROP-DUPLICATE | `WholeDomainSuccessorClosure` — token: `citedApproxAntitone = approx_antitone` | **Kernel shadow**: `p^(n+1) ≤ p` + convex-combination bound; no stochastic process/kernel, despite extensive formal `Stochastic*` layer. Duplicate decay shape of 1503. |
| 1501 GovernanceFormulaKernel | DROP-DUPLICATE | `FiniteHorizonEndogenousExistence` — token: `citedViableForever = viableForever_greatest_good_of_closure` | **Γ/kernel shadow**: generic menu inclusion, duplicate of 1495; governance already in formal (`Governance*`, `ConstitutionMenu`) uncomposed. |
| 1502 ComputeFormulaState | DROP-DUPLICATE | `CanonicalEconomicState` — token: `citedAccessors = accessors_eq_fields` | **State shadow + ratio copy**: `computeShare Kc/(K+Kc)` on bare scalars, not `State.computeCapacity`; compute-ownership formal layer uncomposed. Fold into 1497 via accessors. |
| 1503 InfiniteFormulaSurvival | DROP-DUPLICATE | `WholeDomainSuccessorClosure` — token: `citedMemKernelPath = mem_kernel_iff_path` | **Kernel shadow**: `halvingBuffer = b*(1/2)^n` decay duplicate of 1500; infinite survival not proved (own NEGATIVE: falls below any floor). |
| 1504 BoundaryCrisisGap | BRIDGE-INTERFACE | `WholeDomainSuccessorClosure` — token: `citedKernelSubset = kernel_subset_domain` | `crisisGap = Vp \ Vstar` definition is new interface (G = V_P \ V*); theorems definitional. Instantiate Vp/Vstar with domain/kernel via cited subset leg in headline. |
| 1505 ReflexiveGamma | BRIDGE-INTERFACE | `FiniteHorizonEndogenousExistence` — token: `citedKernelMono = kernelAt_mono` | **Γ shadow**: `iterateRedesign (g : ℝ → ℝ)` scalar iteration; reflexive NEGATIVE (identity = no gain) correctly preserved. Keep only mapped to Γ-redesign, cited leg replaced. |
| 1506 EmergenceIteration | DROP-DUPLICATE | `WholeDomainSuccessorClosure` — token: `citedApproxAntitone = approx_antitone` | Scalar copy: `emergenceIndex = n^2`; no T iteration, no emergence content. |
| 1507 MeaningValuation | BRIDGE-INTERFACE | `CanonicalEconomicState` — token: `citedAccessors = accessors_eq_fields` | `meaningValue = info*receiver*valuation` product definition; PARTIAL vocabulary only. Keep as definition, cited leg replaced; absorb/drop 1508 ratio. |
| 1508 IntelligenceCompression | DROP-DUPLICATE | `FiniteHorizonEndogenousExistence` — token: `citedKernelMono = kernelAt_mono` | Ratio copy: `compressionRatio = raw/compressed ≥ 1` duplicates 1488/1492/1502 shape; no predictive-content link. Fold definition into 1507 if kept. |
| 1509 AgencyUpstream | DROP-DUPLICATE | `WholeDomainSuccessorClosure` — token: `citedKernelMaximal = kernel_maximal` | Scalar copy: `upstreamSaving = n*loss - cost` duplicates 1476 redesign gain. Keep 1476 as canonical upstream stage. |
| 1510 LedgerContestability | BRIDGE-INTERFACE | `CanonicalEconomicState` — token: `citedAccessors = accessors_eq_fields` | **ESC shadow**: `doorTotal` sum of six door scalars, no `EscPrimitives`/settlement object behind doors; sum shape duplicates 1467/1468. Keep only with doors mapped to ESC/recognition/settlement modules. |
| 1511 FormulaCapstoneFinite | DROP-DUPLICATE | `WholeDomainSuccessorClosure` — token: `citedKernelSubset = kernel_subset_domain` | Capstone conjunction of supplied legs (`V⊆W`, buffer, detachment bound); duplicate of 1516 `full_assembly`; imports no branch stage. |
| 1512 FormulaCapstoneInfinite | DROP-DUPLICATE | `WholeDomainSuccessorClosure` — token: `citedApproxAntitone = approx_antitone` | Assumes `∀ n, 0 ≤ buffer n`, concludes instances; infinite kernel/approximations uncomposed; duplicate capstone shape. |
| 1513 FormulaNegativeAtlas | DROP-DUPLICATE | `FiniteHorizonEndogenousExistence` — token: `citedKernelMono = kernelAt_mono` | Numeric conjunction copying NEGATIVEs of 1493/1494/1502/1509/1510 as stated numbers; imports none of them. Atlas must import the stages it atlases. |
| 1514 FormulaEmpiricalGate | BRIDGE-INTERFACE | `CanonicalEconomicState` — token: `citedAccessors = accessors_eq_fields` | `empiricalGate` threshold Prop is new gate interface; keep as gate definition only (not proof), cited leg replaced, thresholds tied to 1491/1492. |
| 1515 FormulaReleaseGate | BRIDGE-INTERFACE | `WholeDomainSuccessorClosure` — token: `citedKernelSubset = kernel_subset_domain` | `releaseGate` (errors=warnings=nonstandard=0) is process-gate interface, not theory; keep separate from formal content, cited leg deleted. |
| 1516 FullFormulaCapstone | DROP-DUPLICATE | `CanonicalEconomicState`, `FiniteHorizonEndogenousExistence`, `WholeDomainSuccessorClosure` — token: `citedKernelSubset = kernel_subset_domain`; first two imports unused in code | Capstone conjunction duplicate of 1511+1495+1493; S/Γ/T/V∞ none present; ultimate test stated in prose only. Rebuild importing kept stages, or drop. |

## Bottom line

As drafted the branch is a parallel scalar layer beside the published
theory, not the formula composed over it: 3/50 compose in the headline,
51/51 `cited_*` tokens are unused, no draft imports a sibling or a
post-wage draft, and V∞/Γ/T/ESC/organs/rights are shadowed by scalars
rather than instantiated. The salvageable core is real but smaller:
1477/1496/1497 as composed, plus the 24 BRIDGE-INTERFACE definitions
(detachment, delay, audit shrinkage, buffer, falsifier/holdout,
crisis gap, gates, P9 levels, doors, …) once each is derived from its
named existing module with the cited theorem inside the headline.
The 23 DROP-DUPLICATE stages should not be integrated as stages;
their residual definitions fold into the keepers named per row.
Integration order if pursued: fix 1480's headline (→ COMPOSE), wire
the 24 bridges, delete all `cited_*` tokens, correct the 1467–1491
header template claim, and rebuild any capstone last, importing the
kept stages. Nothing here was integrated, edited, or pushed.
