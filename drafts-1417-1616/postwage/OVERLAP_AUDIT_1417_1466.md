# Overlap audit — Stages 1417–1466 drafts vs existing programme

Date: 2026-12-16. Scope audited, read-only (no draft or repo file edited):

- Drafts: `~/workspace/drafts-1417-1466/` — all 50 stages present:
  47 Lean files (1417–1436 unnumbered filenames, 1437–1446 in numbered
  subdirectories, 1447–1462 and 1465 as `NNNN_*.lean`) plus 3 notes
  (1463 simulation, 1464 empirical, 1466 release), `ROADMAP.md`,
  `ROADMAP_FULL_FORMULA_1417_1466.md`, `STATUS_1447-1466.md`.
- Existing formal repo: `~/workspace/lean-local-check/repo/formal/`
  (1,261 modules; Stages 1317–1416 all present, 100/100, plus the
  earlier layers the drafts actually import).
- Formula repo: `~/workspace/formula-repo/` (`Formula.lean`,
  `FORMULA.md`, `FIVE_ORGANS.md`, `EMPIRICAL.md`,
  `REAL_MEASUREMENT_VALIDATION.md`, Studies 1–108 records).
- OWRV bridge: Stage 1139 `OWRVUpkeepBridge`
  (`projectSys`, `sustainable_iff`, `competitive_sustainable`,
  `owners_surplus`, `obsolete_unsustainable`, `shock_in_value`,
  composing OWRV `CapacityCost.costSys` / `kern_nonempty_iff`).
- Empirical design: `~/workspace/empirical-design/PROTOCOL.md` and
  formula-repo empirical documents above.

Method: per draft, header claims were checked against (a) its actual
`import`s, (b) the qualified existing names actually referenced in code
(not prose), (c) its own new definitions/headline theorems, and
(d) the nearest existing module(s) by mechanism, with exact theorem
names verified in the existing source.

## Classification definitions

- **NEW** — no existing module proves this mechanism/statement in
  substance; the draft adds a genuinely new layer (it may still cite
  ancestors).
- **EXTENDS** — real new content, but it specialises, composes or
  re-parameterises existing machinery; keep, after wiring it to the
  named existing module instead of leaving it scalar/prose-only.
- **DUPLICATE** — the headline is already proved in substance by an
  existing module (or an earlier draft in this same branch), and the
  draft is a scalar restatement, a direct corollary, or a conjunction
  checklist that does not import/compose the thing it restates.
  Recommendation is always bridge-or-drop: either re-prove it as a
  named corollary/instantiation of the existing result (bridge), or
  drop the stage and fold any residual lemma into the existing module.

## Counts

| Class | Count | Stages |
| --- | ---: | --- |
| NEW | 3 | 1418, 1421, 1439 |
| EXTENDS | 27 | 1417, 1419, 1420, 1422, 1423, 1425, 1426, 1429, 1430, 1431, 1433, 1435, 1436, 1437, 1438, 1440, 1443, 1445, 1447, 1449, 1450, 1451, 1458, 1462, 1463, 1464, 1466 |
| DUPLICATE | 20 | 1424, 1427, 1428, 1432, 1434, 1441, 1442, 1444, 1446, 1448, 1452, 1453, 1454, 1455, 1456, 1457, 1459, 1460, 1461, 1465 |
| Total | 50 | 1417–1466 |

The branch's genuinely new core is small and real: task-level
substitution (1418), labour-non-essential production (1421), and
distribution-matters-for-demand through heterogeneous consumption
shares (1439). Most of the rest is legitimate specialisation of
Stages 250/251 and the compute/ownership layers — but 20 stages
restate results the programme already has, concentrated in
Milestone 28 (ESC, 1452–1456: all five duplicate), the capstones
(1441, 1446, 1461, 1465), and the second telling of the ownership
dynamics (1432, 1434, 1448).

## Systemic findings (apply across stages)

### 1. No draft composes Stages 1317–1416, the formula, or OWRV

Every import in all 47 Lean drafts is one of nine older modules:
`AutomationOwnership` (×38), `OwnershipDistribution` (×28),
`SelfReproduction` (×5), `FinancingClaims` (×2),
`ComputeAugmentedProduction` (×2), `ViabilityForever` (×1, imported
by 1445 but never referenced by qualified name in code),
`EnergyAllocation`, `DepreciationGolden`, `CapitalOutput` (×1 each).
No draft imports any Stage 1317–1416 module, `CanonicalEconomicState`
(1317), `OWRVUpkeepBridge` (1139), any ESC module (1060, 1142,
1342–1346), or anything from the formula repo. Neighbouring drafts
are also never imported — they are "prose-cited only" by the drafts'
own admission. So the branch is currently a parallel scalar layer
sitting beside the integrated theory, not a regime inside it. This
is the single largest overlap risk: statements that look new are
often the 1317–1416 statement with the general state replaced by
stated numbers.

### 2. Token citation in 1447–1465

All 17 Lean drafts from 1447 to 1465 carry the identical
`cited_distribution_leg`: `OwnershipDistribution.total_wealth` at
zero labour income, i.e. `∑ h, OwnershipDistribution.wealth (fun _ => 0) θ Y h = Y`.
`AutomationOwnership` is imported by all of them and referenced by
none of them in code. The cited leg is not used in any headline
proof. It should either be replaced by composition with the actual
counterpart module named per stage below, or deleted; as it stands
it gives the appearance of building on the landed theory without
doing so, and an unused import is a warning-gate problem at
integration.

### 3. State redefinition — roadmap level, and twelve parallel mini-states

- `ROADMAP.md` introduces a new common state
  `S_t = (K^AI_t, K^H_t, R_t, E_t, X_t, B_t)`. This is a third state
  definition alongside `CanonicalEconomicState.State` (1317, with
  `capital`, `computeCapacity`, `cash`, `reserve`, `escrow`,
  `ownership`, `institutional`, `Coherent`, `InDomain`, and
  projections `projectDynamic`/`projectEndogenous`/`ofEndogenous`)
  and the formula repo's `EconomicState` / `S(t) = (K, Z, Ω, C, E, R, M)`
  (`Formula.lean`, `FORMULA.md`), and it is not mapped to either.
  `K^AI` vs `K^H` is a genuine refinement of `capital`/
  `computeCapacity`; `X` and `B` duplicate `ownership` and
  `institutional`. Recommendation: define the post-wage state as a
  refinement/projection of `CanonicalEconomicState.State` with the
  capital split made explicit, not as a free-standing tuple.
- In Lean, twelve drafts each define their own scalar record instead
  of using any common state: `AIProductiveCapital.Stock` (1417),
  `HouseholdIncomeWithoutWages.HouseholdBudget` (1427),
  `PostWageAggregateDemand.DemandSystem` (1437),
  `OwnershipIncomeAndMarketClearing.ClearingSystem` (1438),
  `DistributionDemandStability.DistributionSystem` (1439),
  `LiquidityWithoutEmploymentIncome.LiquiditySystem` (1440),
  `PostWageGeneralEquilibrium.EquilibriumSystem` (1441),
  `AutomationTransitionPath.TransitionSystem` (1442),
  `WageToOwnershipIncomeTransition.IncomeTransition` (1443),
  `PostWageCapitalAccumulation.AccumulationSystem` (1444),
  `PostWageInfiniteReproduction.ReproductionSystem` (1445),
  `PostWageDynamicEquilibriumCapstone.CapstoneSystem` (1446).
  Fields overlap across these records (output/dividend pool/shares
  reappear under different names) and none is shown to be a
  projection of `CanonicalEconomicState.State` or of each other, so
  the capstones (1441, 1446) cannot actually compose the earlier
  stages — they restate their conditions over a fresh record. This
  is why 1441/1446/1465 classify as DUPLICATE rather than EXTENDS.
- 1463's simulation state ("autonomous and conventional capital,
  resources, energy and compute inputs, ownership distribution,
  institutional state") is the roadmap tuple again, likewise
  unmapped to 1317 or to `ReproducibleEconomicExperiments.EconState`
  (1361).

### 4. Kernel / viability — used in prose, never composed

No draft defines or imports a viability kernel. The words
"viability"/"kernel" appear in Lean drafts only in 1445's prose and
its unused `ViabilityForever` import. Existing kernel machinery the
branch should compose instead of re-deriving reserve arithmetic:
`ViabilityForever.ViableForever` / `InfiniteKernel` /
`viable_forever_iff_cumulative` / `reserve_criterion` /
`recovery_then_forever` (1275);
`WholeDomainSuccessorClosure.SuccessorViabilityKernel` /
`mem_kernel_iff` / `mem_kernel_iff_path` (1324);
`FiniteHorizonEndogenousExistence.KernelAt` /
`kernelAt_iff_exists_equilibrium` (1326);
`InfiniteReproducingEconomy.viability_criterion` (1331);
formula-repo `kernel` / `kernel_invariant` / `kernel_greatest` /
`BufferedKernel` / `HasBuffer` (`Formula.lean`); and OWRV via
1139 `OWRVUpkeepBridge.sustainable_iff` (sustainable forever iff
replacement feasible and `q * δB ≤ g`). Stages 1426, 1445, 1459,
1460 are all, in substance, "surplus covers upkeep/maintenance
forever" — exactly the 1139/1275 statement shape — proved again
over scalars. `ROADMAP_FULL_FORMULA_1417_1466.md` correctly states
the `S_{t+1} = T(S_t, Γ(S_t))`, `V∞ = ⋂ₙ Vₙ` framing and the
buffer/detachment/reconciliation-delay predictions, but no Lean
draft instantiates `T`, `Γ`, or `V∞`; the formula is roadmap prose
only in this branch. That gap should be labelled as such wherever
the branch is described as formalising the full formula.

### 5. ESC redefinition — Milestone 28 (1452–1456) rebuilds ESC in scalars

The programme already has three ESC layers: primitives
(`EscPrimitives.Event`/`Contract`/`Obligation`/`Settlement`/`Fires`/
`settle`, Stage 1060; `ContractFormation.Forms`/`forms_enforceable`,
1065; `EvidenceAdmission.Admits`/`false_recognised`, 1062;
`AppealsCorrection.appeal_helps`/`rounds_error`, 1056), the compute
instantiation (`ComputeEventStateContracts.nothing_unrecognised`/
`more_recognised_more_owed`/`all_metered`, 1142;
`RecognisedReceipts.receipts_telescope`/`unrecognised_unpaid`, 1142;
`ComputeEventRevenueLedger.ledger_decomposition`, 1217), and the
integrated layer (1342 `EconomicEventRecognition.RecognitionPackage`,
1343 `AdversarialEvidenceAndTruth.TruthPackage` with
`falseAcceptRate`/`falseRejectRate`, 1344
`StateContingentContractFormation.FormationPackage`, 1345
`DisputeAppealAndResolution.DisputePackage`, 1346
`ESCIntegratedSettlementEquilibrium.SettlementPackage` with
`package_funding_identity`). Drafts 1452–1456 import none of these
and redefine the concepts as scalar functions (`recognised`,
`holderClaim`, `contractClaim`, `uncorrected`, `settlementPay`).
The machine-generated-event angle is a genuine new *instantiation*,
but as drafted it is a parallel redefinition, not an instantiation.
Bridge-or-drop for all five (details per stage).

### 6. Organs — no overlap, and no connection

No draft mentions the five organs (Skin, Two Memories, Spotlight,
Brake, Watcher); the formal repo likewise contains no organ module
(checked: no matches). The organs live in the formula repo
(`FIVE_ORGANS.md`, hypotheses H1–H10, ablation) and the empirical
protocol (`empirical-design/PROTOCOL.md` §2.1–2.5). So there is no
organ redefinition to flag — but also no bridge: if the branch is
later claimed to instantiate the five-organ architecture (e.g.
1452/1455 as Watcher/audit, 1457 as Brake/governance), that mapping
does not currently exist in any draft and would need to be built
against `FIVE_ORGANS.md`, not asserted. The withdrawn
memory-benefit and reflexive-feedback claims are not revived by any
draft (checked); 1463's ablations do not resurrect them.

### 7. Empirical/simulation overlap — design discipline already exists and is stronger

1463/1464 are honest design-only notes, but their design content
largely restates existing, stronger discipline: pre-registration,
simpler-baseline comparison, falsification-with-withdrawal, and
ablation are already specified in formula-repo `EMPIRICAL.md`
(forced-mapping battery, 32-configuration ablation, discriminating
predictions against simpler models, falsification), `PROTOCOL.md`
(§5–§9), `REAL_MEASUREMENT_VALIDATION.md` (bridge validation before
claims, Tracks A/B), and `ROADMAP_FULL_FORMULA_1417_1466.md` itself
(holdout, multiplicity control, negative/shuffled controls — none of
which 1464 mentions). Formally, 1361
`ReproducibleEconomicExperiments` (`ExperimentSpec`, `SeedInterface`,
`runExperiment`, `replayCheck`), 1409
`InstitutionalEconomicEvidenceDataset`, 1411
`OutOfSampleEconomicValidation`, and 1360
`EmpiricalIdentificationAndCalibration` already cover the
simulation-spec/dataset/out-of-sample/identification layers. 1463/
1464 should be rewritten as applications of that discipline to the
four regimes (pinned datasets, holdout, multiplicity family,
bridge validation per measured quantity), not as free-standing
designs. Their regime-specific predictions are the new content.

## Per-stage classification

"Reused" = existing names actually referenced in draft code.
"Compose" = existing module/theorem the stage should be wired to
(or, for DUPLICATE, the result it restates).

### Milestone 21 — automation and production (1417–1421)

| Stage | Class | Reused in code | Existing counterpart / should compose | Recommendation |
| --- | --- | --- | --- | --- |
| 1417 `AIProductiveCapital` | EXTENDS | `ComputeAugmentedProduction.output_pos`, `.no_compute_no_output` (1167) | 1167 `ComputeAugmentedProduction.Y` (compute essential); 1367 `GeneralProductionTechnology.weightedLinear`, `.essentiality_not_decided_by_axioms` | Keep. The robots/compute/models aggregation (`Stock`, `effective`) relaxing one-component essentiality is new; state it as a technology in 1367's `Technology` sense so 1371 equilibrium can consume it. |
| 1418 `HumanMachineTaskSubstitution` | NEW | `AutomationOwnership.income` (251, cited leg only) | Nearest: 1369 `InputSubstitutionAndComplementarity.compute_labour_threshold`, `.essential_input_caps_output`; 1248 `EndogenousLabourAndHours` | Keep. No existing task-set model; `automated`/`taskSaving`/`labourPerUnit` and residual oversight labour are new. Wire the aggregate fraction into 1419/1420 by import, not prose. |
| 1419 `EndogenousAutomationChoice` | EXTENDS | `AutomationOwnership.income_total` | 1369 `compute_labour_threshold`; 1319 `FirmOperatorJointOptimality.compute_eq_cstar`, `.joint_pinned` | Keep as the automation-fraction choice; note the completing-the-square pattern is reused again in 1422 — factor a common quadratic-choice lemma rather than proving it twice. |
| 1420 `LabourShareTransition` | EXTENDS | `AutomationOwnership.income`, `.income_total` | 251 `AutomationOwnership.income_tendsto`, `.assetless_tendsto_zero` (the income limit is already proved there); 1179 `TransitionDividendLabour.hours_path`, `.dividend_income_effect` | Keep the share path (`labourShare` antitone, `share_tendsto_zero`, falling share/rising wage); delete any restatement of the 251 income limit and cite `income_tendsto` directly. |
| 1421 `ZeroHumanLabourProduction` | NEW | none (imports 1167, references nothing qualified) | Contrast class: 1167 `no_compute_no_output`; 1367 `Essential`, `leontiefTechnology` | Keep — the branch's core production claim (`labour_not_essential`, Cobb–Douglas contrast). Add the missing explicit bridge to 1417's `effective` stock and to 1367 `Essential` so "non-essential" is the negation of the existing definition, not a parallel one. |

### Milestone 22 — autonomous capital formation (1422–1426)

| Stage | Class | Reused in code | Existing counterpart / should compose | Recommendation |
| --- | --- | --- | --- | --- |
| 1422 `AutonomousCapitalInvestment` | EXTENDS | `CapitalOutput.capital_output` (936), `DepreciationGolden.kstar_d` (922) | 1319 `FirmOperatorJointOptimality.joint_exists_of_attainable`; 1147 `ComputeCapitalTransition.investment_derived`, `.spending_split` | Keep the autonomous-vs-conventional allocation (`xStar`); share the quadratic lemma with 1419; compose 1147 for the stock-flow the allocation feeds. |
| 1423 `MachineMaintenanceAndDepreciation` | EXTENDS | none qualified (imports 922; `DepreciationGolden.D_pos` cited in `wear_discount_bridge`) | 1073 `CapacityReplacement.replacement_holds`, `.converges`, `.no_replacement_decays`; 1147 `ComputeCapitalTransition.replacement_iff`, `.kc_converges`; 1150 `ComputeReplacementPolicy.required`, `.target_preserved_iff` | Keep only the maintenance-discounted wear (`effectiveWear`) as the new mechanism; prove `nextStock` results as corollaries of 1073/1147 instead of a fresh recursion theory. |
| 1424 `AutonomousEnergyAndComputeSupply` | DUPLICATE | `EnergyAllocation.q_le` (815) | 815 `EnergyAllocation.Q` is already `min H (min (Eg/e) …)` with `q_le`, `more_H_useless`, `more_energy_useless`, plus allocation optimality (`opt_exists`, `shadow_optimal`); 1134 `EnergySupplyInvestment`, 1135 `GridCapacityInvestment` | Bridge-or-drop. `computeServices = min H (E/e)` is the two-cap special case of `Q`. Drop as a stage; fold `target_feasible_iff`/`generation_threshold` into 815/1134 as lemmas if wanted. |
| 1425 `AutonomousCapitalFinancing` | EXTENDS | `FinancingClaims.units_value` (1067) | 1150 `EscReplacementAndDistribution.distributions_only_free`, `.payout_before_reserve_unfunds`, `.operatingSurplus`; 1385 `OwnershipBasedFinancialIntermediation`; 1386 `CompetitiveOwnershipFinanceEquilibrium` | Keep the self-financing identity/gap and issuance dilution; compose 1150 so "distributions crowd out investment" is the same reserve-first statement, not a scalar analogue. |
| 1426 `SelfReproducingAutonomousProduction` | EXTENDS | `SelfReproduction.mulVec`, `.one_good_stock`, `.no_reproduction_one_good` | 1331 `InfiniteReproducingEconomy.viability_criterion`, `.infinite_reproducing_economy`; 1139 `OWRVUpkeepBridge.sustainable_iff`, `.competitive_sustainable`; 1275 `ViabilityForever.reserve_criterion` | Keep the sharp threshold, but bridge it: show the steady-state condition is the 1139 upkeep condition (`q * δB ≤ g`) / 1275 reserve criterion in this notation. Without that bridge it is a third telling of upkeep-forever. |

### Milestone 23 — household income without employment (1427–1431)

| Stage | Class | Reused in code | Existing counterpart / should compose | Recommendation |
| --- | --- | --- | --- | --- |
| 1427 `HouseholdIncomeWithoutWages` | DUPLICATE | none (imports 250/251, references neither) | 251 `AutomationOwnership.income` at `lam = 0`, `.income_floor`; 1372 `LifecycleHouseholdEconomy.income_decomposition`, `.dividend`, `.dividend_sustains_retirement`; 250 `OwnershipDistribution.wealth` | Bridge-or-drop. `HouseholdBudget`/`income`/`Feasible` restate the budget identity already in 1372/251. Drop as a stage, or reduce to a corollary file deriving the zero-wage budget from 1372. |
| 1428 `OwnershipDividendDistribution` | DUPLICATE | `AutomationOwnership.income`, `OwnershipDistribution.capital_income_share` | 251 `income_total` (total dividends is its `lam = 0` case), `.income_floor`; 1144 `ComputeOwnershipDistribution.dividends_by_share`, `.fair_issue`; 792 `DividendFloor.dividend_lower` | Bridge-or-drop. `dividend`/`total_dividends`/`dividend_floor` are corollaries of 251/1144. Keep at most as a named corollary bundle citing those; do not integrate as an independent stage. |
| 1429 `UniversalProductiveOwnership` | EXTENDS | `AutomationOwnership.pro_rata_preserves`, `.shareAt`, `.universal_issuance_converges` | 251 issuance dynamics (genuinely composed here); 1352 `EndogenousWealthDistribution.grant_interior_limit_joined`; 1261 `LeviesAndInheritance.levy_interior_limit` | Keep. This is real composition of 251 at the equal share. It is also the original of which 1448 is the duplicate — keep this one. |
| 1430 `NonEmploymentHouseholdEquilibrium` | EXTENDS | `OwnershipDistribution.assetless_no_labour_zero`, `.cdDemand`, `.cd_budget`, `.pure_capital_consumption`, `.wealth` (250) | 1318 `HouseholdOptimalityBinding.equilibrium_household_binding`; 1372 `LifecycleHouseholdEconomy.consumption_smoothing` | Keep as the zero-labour specialisation of 250 demand; label it a specialisation, and note 1318 is where household optimality is actually bound in the integrated theory. |
| 1431 `PostWageFiniteEquilibrium` | EXTENDS | `OwnershipDistribution.cdDemand`, `.cd_budget` | 1326 `FiniteHorizonEndogenousExistence.finite_existence_from_kernel`, `.kernelAt_iff_exists_equilibrium`; 1371 `GeneralProductionEquilibrium.existence_and_uniqueness`; 1321 `DeterministicEndogenousEquilibrium.deterministic_exists` | Keep the two-household clearing construction, but rename/relabel honestly: it is a finite clearing example at supplied prices, not the finite-horizon existence theorem (1326). Bridge: show its clearing supply is a `KernelAt` witness or state why not. |

### Milestone 24 — ownership distribution and concentration (1432–1436)

| Stage | Class | Reused in code | Existing counterpart / should compose | Recommendation |
| --- | --- | --- | --- | --- |
| 1432 `AutonomousCapitalOwnershipDynamics` | DUPLICATE | `AutomationOwnership.shareAt`, `.rate`, `.shareAt_dev`, `.pro_rata_preserves`, `.universal_issuance_converges` | 251 itself: `deviation_contracts` is `shareAt_dev` verbatim, `converges_to_target` is `universal_issuance_converges` verbatim, `pro_rata_frozen_NEGATIVE` is `pro_rata_preserves` verbatim | Bridge-or-drop. Only `shares_sum_preserved` is new. Drop the stage; move `shares_sum_preserved` into 251's module or into 1429/1436 where it is used. |
| 1433 `OwnershipConcentrationUnderAutomation` | EXTENDS | `AutomationOwnership.pro_rata_preserves`, `.shareAt` | 1083 `CaptureConcentration.herf`, `.herfindahl_ge`, `.herfindahl_le_one`; 1262 `ConcentrationBounds.herf_eq_hhi`, `.herf_tendsto_one`, `.floor_bounds_top`; 1311 `ComparativeStaticsConcentration.topShare_mono_gap` | Keep the automation-specific dividend gap; replace the redefined `herfindahl` with 1083 `herf` / 1262 `herf_eq_hhi` so concentration numbers are comparable across the programme. |
| 1434 `EndogenousOwnershipExpansion` | DUPLICATE | `AutomationOwnership.nextShare`, `.shareAt`, `.pro_rata_preserves`, `.universal_issuance_converges` | 251 at `x0 = 0` (entrant), plus 1429/1436 in this branch; 1144 `ComputeOwnershipDistribution.fair_issue`, `.grant_dilutes` | Bridge-or-drop. Entrant positivity/convergence are corollaries of 251; `cooperative_pool` is a sum identity. Merge into 1429 (expansion) — do not keep as a separate stage. |
| 1435 `IntergenerationalProductiveOwnership` | EXTENDS | `AutomationOwnership.pro_rata_preserves`, `.shareAt` | 1086 `Inheritance.divide`, `.division_closed`, `.levy_converges`; 1376 `IntergenerationalOwnershipReproduction.inheritance_joined` (via 1352), `.division_alone_NEGATIVE`, `.persistence_threshold`; 1261 `LeviesAndInheritance.inheritance_division_limit` | Keep the no-wage-acquisition framing; derive `heirShare` from 1086 `divide` and compose 1376 so dilution-over-generations is the existing dynasty result, not a parallel one. |
| 1436 `StableBroadBasedOwnership` | EXTENDS | `AutomationOwnership.nextShare`, `.shareAt`, `.rate`, `.rate_lt_one`, `.rate_nonneg`, `.shareAt_dev`, `.universal_issuance_converges` | 251 + `.income_floor`; 1340 `ConstitutionalIntegrityAndSafeguards.integrity_floor_forever`; 1352 `EndogenousWealthDistribution.successor_floor_joined`, `.levy_path_floor_bounds` | Keep — floor preservation under equal issuance is real composition. Bridge to 1340/1352 floor-forever results so "stable" means the same thing as in the integrated theory. Absorbs 1432's `shares_sum_preserved`. |

### Milestone 25 — aggregate demand and distributional closure (1437–1441)

| Stage | Class | Reused in code | Existing counterpart / should compose | Recommendation |
| --- | --- | --- | --- | --- |
| 1437 `PostWageAggregateDemand` | EXTENDS | `AutomationOwnership.income`, `.income_total`; `OwnershipDistribution.total_wealth`, `.wealth` | 250 `OwnershipDistribution.aggregate_demand_eq`, `.aggregate_demand_ownership_neutral`, `.assetless_no_labour_zero`; 1392 `AggregateEconomicFluctuations.consumptionDeviation`, `.cumulative_multiplier` | Keep the zero-wage demand-gap arithmetic; cite 250's aggregate-demand results by name in the headline, not only in `cited_demand_legs`. |
| 1438 `OwnershipIncomeAndMarketClearing` | EXTENDS | as 1437 | 250 `clearing_ownership_neutral`; 1320 `EndogenousFactorPriceClearing.clearing_price_unique`, `.endogenous_clearing_exists`; 1371 `GeneralProductionEquilibrium.excess`, `.crs_equilibrium` | Keep `requiredDividend`/`clearing_iff_dividend` as the one-good specialisation; state explicitly that price formation is 1320's, supplied here. |
| 1439 `DistributionDemandStability` | NEW | as 1437 (cited legs) | Boundary it escapes: 250 `aggregate_demand_ownership_neutral`, `.clearing_ownership_neutral` (identical homothetic demand) | Keep — heterogeneous consumption shares making distribution move demand, with exact transfer effect and stability bound, is not in the existing programme. This is the milestone's real contribution; consider generalising beyond two groups before integration. |
| 1440 `LiquidityWithoutEmploymentIncome` | EXTENDS | `FinancingClaims.nav_total`, `.par_trilemma` (1067) | 1378 `EndogenousLiquidityDemand.optimal_balance`, `.precautionary_coverage`, `.need_is_not_demand_NEGATIVE`; 1379 `PaymentMediaAndSettlementEquilibrium.netting_and_settlement_liquidity`, `.settlement_finality_and_exposure` | Keep the settlement-timing buffer (`requiredBuffer`, solvent-but-illiquid NEGATIVE); compose 1378/1379 so liquidity demand is endogenous there and only timing is new here. |
| 1441 `PostWageGeneralEquilibrium` | DUPLICATE | `AutomationOwnership.income`, `.income_total`; `SelfReproduction.one_good_stock` | 1321 `DeterministicEndogenousEquilibrium.DeterministicEquilibrium`, `.deterministic_exists`, `.successor_legs`; 1371 `equilibrium_package`; draft 1431 | Bridge-or-drop. `EquilibriumSystem`/`equilibriumConditions` is a conjunction checklist over fresh scalars; it does not import 1437–1440 or 1321/1371, so it proves no joint equilibrium beyond its own definitions. Either rebuild as an instantiation of 1321 at zero labour share, or drop and let 1431+1438 carry the milestone. |

### Milestone 26 — transition (1442–1446)

| Stage | Class | Reused in code | Existing counterpart / should compose | Recommendation |
| --- | --- | --- | --- | --- |
| 1442 `AutomationTransitionPath` | DUPLICATE | as 1437 | Draft 1420 (`labourShare`, `share_tendsto_zero`); 1179 `TransitionDividendLabour.labour_transition_exists`, `.hours_path`; 1008 `LabourTransition.step_path`, `.output_pos` | Bridge-or-drop. Geometric labour-share path restates 1420 with a time index. Merge the dated path into 1420; drop as a stage. |
| 1443 `WageToOwnershipIncomeTransition` | EXTENDS | as 1437 | 251 `income_tendsto`; draft 1420; 1372 `LifecycleHouseholdEconomy.incomeAt`, `.dividend_sustains_retirement` | Keep `full_replacement` condition (when ownership income fully replaces wages) — that threshold is new. Derive the blend limit from 251 instead of re-proving convergence. |
| 1444 `PostWageCapitalAccumulation` | DUPLICATE | `SelfReproduction.one_good_stock`; `AutomationOwnership.income`, `.income_total` | 1073 `CapacityReplacement.gap_closed`, `.converges`; 1147 `ComputeCapitalTransition.stock_flow`, `.kc_converges`, `.kc_explicit`; 1396 `MacroeconomicViabilityAndResilience.nextCapital`, `.steadyCapitalOf`, `.capital_reproduction_threshold` | Bridge-or-drop. Affine `stockAt` recursion, gap closed form and steady state already exist in 1073/1147. Restate as corollary of 1147 at the post-wage investment rule, or drop. |
| 1445 `PostWageInfiniteReproduction` | EXTENDS | `SelfReproduction.mulVec`, `.one_good_stock`, `.no_reproduction_one_good` (imports `ViabilityForever`, never references it) | 1275 `ViabilityForever.viable_forever_iff_cumulative`, `.reserve_criterion`, `.constant_case_forever`, `.shock_below_upkeep_kills_forever`; 1331 `viability_criterion`; 1139 `sustainable_iff`, `.obsolete_unsustainable` | Keep only if bridged: prove `viable_forever` here is 1275 `ViableForever`/`InfiniteKernel` membership for this reserve process, and the constant-shortfall NEGATIVE is 1275/1139's. Unbridged, it duplicates 1275. |
| 1446 `PostWageDynamicEquilibriumCapstone` | DUPLICATE | as 1437 plus `SelfReproduction.one_good_stock` | Drafts 1442–1445 (restated, not imported); 1331 `InfiniteReproducingEconomy.infinite_reproducing_economy`, `.same_tuple_legs`; 1416 capstone pattern | Bridge-or-drop. `CapstoneSystem` redefines income/share/stock/reserve paths and re-proves their limits; it composes none of 1437–1445. As the roadmap's primary objective it must be rebuilt importing those stages (and 1331), or the claim "dynamic capstone" should be withdrawn to "scalar summary". |

### Milestone 27 — institutional distribution regimes (1447–1451)

All five carry only the token `cited_distribution_leg`
(`OwnershipDistribution.total_wealth`); `AutomationOwnership` unused.

| Stage | Class | Reused in code | Existing counterpart / should compose | Recommendation |
| --- | --- | --- | --- | --- |
| 1447 `ConcentratedPrivateOwnershipRegime` | EXTENDS | token leg only | 1356 `DistributionalIncidenceAndLossAllocation.IncidencePackage`, `.totalIncidence`; 1412 `ComparativeConstitutionalEconomics.concentration_comparison`, `.topShareReduction`; 1083 `CaptureConcentration.majority_floor` | Keep two-group floor/concentration thresholds; compose 1356 incidence so owner/non-owner split is the existing incidence accounting. |
| 1448 `UniversalOwnershipRegime` | DUPLICATE | token leg only | Draft 1429 (`equalShare`, `equal_dividend_positive`, `equal_issuance_converges`); 251 `income_floor` | Bridge-or-drop. `equalDividend = Y/n`, floor-iff-scale and dilution restate 1429 in scalars. Merge the dilution/floor lemmas into 1429; drop as a stage. The four-regime comparison (1451) should cite 1429 for this regime. |
| 1449 `PublicProductiveCapitalRegime` | EXTENDS | token leg only | 1397 `PublicGoodsAndCollectiveInvestment.CollectiveSystem`, `.nextPublicStock`, `.collectiveResidual`; 1398 `EndogenousFiscalAndLevySystem.levyRevenue`, `.netRevenue`, `.budgetBalance`; 1355 `AccessParticipationAndProtection.funded_iff_threshold` | Keep leakage/deduction tolerance as the new mechanism; compose 1397/1398 so the public stock and levy are the existing ones, not a scalar transfer. |
| 1450 `MixedOwnershipRegime` | EXTENDS | token leg only | 1410 `ComparativeFinancialArchitecture.weightedMixOf`, `.mixedOutputResidual`, `.downsideLossReduction`; 1385 `OwnershipBasedFinancialIntermediation.correlatedLossTotal`, `.requiredReserve` | Keep sector-mix claim and common-shock NEGATIVE (consistent with the retained common-shock empirical signature); compose 1410's mix accounting. |
| 1451 `InstitutionalDistributionComparison` | EXTENDS | token leg only | 1293 `RegimeComparisonFrame.SameEconomy`, `.same_economy_shadow_rate`; 1359 `BenchmarkEconomicModels.MatchedPrimitives`, `.matched_primitives`; 1410 `matching_conditions`, `.output_comparison` | Keep ranking-reversal/no-dominance — genuinely comparative. But it restates 1447–1450 payoffs as fresh scalars (`universalPay`, `publicPay`, `concentratedNonOwner`); rebuild importing those stages and 1293's matched-economy frame so "matched assumptions" is proved, not asserted. |

### Milestone 28 — ESC for autonomous production (1452–1456)

All five DUPLICATE, token leg only. The new content worth saving in
each case is the machine-event instantiation; the scalar arithmetic
is already in the ESC layers named.

| Stage | Class | Existing counterpart it restates | Bridge-or-drop recommendation |
| --- | --- | --- | --- |
| 1452 `AutonomousProductionEventRecognition` | DUPLICATE | 1342 `EconomicEventRecognition.RecognitionPackage`, `.package_nothing_unrecognised`, `.package_more_recognised`; 1142 `ComputeEventStateContracts.nothing_unrecognised`, `.more_recognised_more_owed`, `.all_metered`; 1062 `EvidenceAdmission.false_recognised`; 1343 `falseAcceptRate`/`falseRejectRate` | Bridge: instantiate 1342's package with machine-generated events, deriving `recognised = true + FP − FN` error bounds from 1343 rates. Drop the scalar `recognised` definition. |
| 1453 `MachineAssetOwnershipAndClaims` | DUPLICATE | 1067 `FinancingClaims.waterfall`, `.senior_first`, `.loss_conservation`, `.claims_total`; 1356 `.waterfallShortfall`, `.supplierPayment`/`.ownerPayment`; 1382 `StateContingentOwnershipContracts.ownership_feasibility`; 1148 `ComputeAssetRegister` | Bridge: machine-asset claims as a `FinancingClaims` waterfall over the 1148 register; seniority/residual results then cite `senior_first`/`loss_conservation`. Drop scalar `residual`/`holderClaim`. |
| 1454 `AutonomousContractFormation` | DUPLICATE | 1065 `ContractFormation.Forms`, `.forms_both_consent`, `.forms_enforceable`; 1344 `StateContingentContractFormation.FormationPackage`, `.claim_eq_share_payoff`, `.obligations_form_claims`; escrow: `AtomicEscrow`, `EscrowFundingBridge.step_preserves_valid` | Bridge: machine-mediated offers as 1065 `Offer`/`Acceptance` feeding 1344 formation, escrow shortfall from the escrow bridge. Drop scalar `contractClaim`/`escrowShortfall`. |
| 1455 `AutonomousEvidenceAndAccountability` | DUPLICATE | 1343 `AdversarialEvidenceAndTruth.TruthPackage`, `.appeal_leg`, `.audit_bound_iff`, `.below_audit_bound_leaks`; 1345 `DisputeAppealAndResolution.residualAt`, `.unrecovered`, `.appeal_decay_leg`; 1056 `AppealsCorrection.appeal_helps`, `.rounds_error`; 1414 `OperationalIntegrityAndAdversarialResilience.evidence_verification_and_manipulation` | Bridge: accountability allocation as 1345 dispute residual allocation under 1343 evidence quality. Drop scalar `uncorrected`/`allocated`. |
| 1456 `PostWageESCSettlementEquilibrium` | DUPLICATE | 1346 `ESCIntegratedSettlementEquilibrium.SettlementPackage`, `.package_funding_identity`, `.package_receipts_three_ways`, `.package_ledger_telescope`; 1379 `PaymentMediaAndSettlementEquilibrium.settlement_equilibrium_bundle` | Bridge: instantiate 1346's package at zero wage share with 1452–1455 bridged inputs; the equilibrium claim is then 1346's theorem. Drop scalar `settlementPay` conjunction. |

### Milestone 29 — stability, resilience, governance (1457–1461)

Token leg only in all five.

| Stage | Class | Existing counterpart / should compose | Recommendation |
| --- | --- | --- | --- |
| 1457 `PostWageOwnershipGovernance` | DUPLICATE | 1231 `DynamicOwnershipVoteCaps.cappedWeights`, `.cap_holds_along_path`, `.splitting_evades_cap`; 1145 `ComputeGovernance.cap_no_dictator`, `.uncapped_dictator`, `.grant_vote_transfers`; 1338 `EndogenousParticipationAndVoting.effectiveWeights`, `.Carries`; 1412 `.blockingThresholdOf`, `.quota_and_decisiveness` | Bridge-or-drop. `canBlock`/`cap_prevents_single_block`/`majority_owner_decides_NEGATIVE` restate 1145/1231. Restate as corollary of `cap_no_dictator` at post-wage shares, or drop. |
| 1458 `AutonomousProductionSystemicRisk` | EXTENDS | 1394 `SystemicCrisisAndContagion.CrisisSystem`, `.cascade_containment_threshold`, `.cascade_propagation_thresholds`, `.feedbackGrossLoss`; 1350 `NetworkClearingAndBottlenecks.capacity_drop_propagates` | Keep geometric round-loss decay as the autonomous-network specialisation; compose 1394 cascade thresholds so decay-below-one is the containment condition there. |
| 1459 `PostWageDistributionalViability` | DUPLICATE | 1150 `EscReplacementAndDistribution.distributions_only_free`, `.payout_before_reserve_unfunds`, `.ReserveFirst`, `.topUp`; 1396 `MacroeconomicViabilityAndResilience.ViableAt`, `.reproductionGapOf`, `.resilienceMargin`; drafts 1426/1445 | Bridge-or-drop. `requiredSurplus = floor + maintenance` and floor-paid/maintenance-starved NEGATIVE are 1150's reserve-first result. Derive from 1150/1396 or drop. |
| 1460 `AutonomousEconomyCrisisRecovery` | DUPLICATE | Draft 1444 affine recursion; 1275 `ViabilityForever.recovery_then_forever`; 1396 `.recoveryGapOf`; 1150 `ComputeReplacementPolicy.persistent_shortfall_exhausts_capacity`, `.reserve_cannot_fund_persistent_shortfall` | Bridge-or-drop. `capitalAfter`/`recovery_iff` restate 1444 + 1275 recovery. Merge recovery-time bound into 1445 (bridged to 1275); drop as a stage. |
| 1461 `PostWageConstitutionalEquilibrium` | DUPLICATE | 1340 `ConstitutionalIntegrityAndSafeguards.IntegrityPackage`, `.constitutional_integrity_headline`, `.integrity_not_self_enforcing`; 1412 `.amendment_and_stability`, `.floor_and_prorata_tradeoff`; 1339 `GovernanceProductionFeedback.FeedbackClosure`; 1341 `StochasticGovernedEconomy` | Bridge-or-drop. `constitutionalConditions` is a scalar conjunction (same pattern as 1441/1446/1465) composing none of 1340/1339/1457–1460. Rebuild as 1340 integrity package at post-wage parameters, or drop. |

### Milestone 30 — identification, simulation, empirical, capstone, release (1462–1466)

| Stage | Class | Existing counterpart / should compose | Recommendation |
| --- | --- | --- | --- |
| 1462 `PostWageEconomicIdentification` | EXTENDS | 1360 `EmpiricalIdentificationAndCalibration.IdentificationFibre`, `.regime_not_identified_from_observables`, `.calibration_bounds`; 1407 `ObservableImplicationsOfOwnershipEconomies.ownership_income_implication`, `.income_split_implication`; 1408 `StructuralIdentificationAndCalibration.single_parameter_identification`, `.observational_equivalence_boundary`; 1313 `IdentificationLimits.observables_pair`; 1309 `ObservableMap.topShare_fibre` | Keep share/surplus identification from dividend observables — specific and new. Express it in 1360's fibre language so "not identified" means the same as elsewhere; token leg only at present. |
| 1463 `PostWageComparativeSimulation` (note) | EXTENDS | 1361 `ReproducibleEconomicExperiments.ExperimentSpec`, `.SeedInterface`, `.runExperiment`, `.replayCheck`; formula `EMPIRICAL.md` ablation/simpler-model discipline; `ROADMAP_FULL_FORMULA_1417_1466.md` predictions/holdout | Keep as design, rewrite as an `ExperimentSpec` instance: state mapped to 1317/1361 `EconState`, seeds/parameters/replay per 1361, ablations per existing discipline. Not run — correctly labelled. |
| 1464 `PostWageEmpiricalValidation` (note) | EXTENDS | 1409 `InstitutionalEconomicEvidenceDataset.coverage_and_exclusion`, `.provenanceRate`; 1411 `OutOfSampleEconomicValidation.benchmark_comparison`, `.degradation`; 1360 calibration; formula `EMPIRICAL.md` + `REAL_MEASUREMENT_VALIDATION.md` (bridge validation, preregistration, holdout, falsification-withdrawal) | Keep regime predictions; strengthen to existing discipline before any run: pinned datasets, per-quantity bridge validation, untouched holdout, multiplicity family, negative controls. As drafted it is weaker than the programme's own empirical standard. Not run — correctly labelled. |
| 1465 `PostWageFormalTheoryCapstone` | DUPLICATE | Drafts 1447–1462 (restated in prose, not imported — header admits this); 1446 capstone; 1416 `GeneralProductiveOwnershipTheoryRelease.ReleaseRecord` pattern | Bridge-or-drop. `capstonePay`/`capstoneSettlement`/`joint_theory_statement` re-prove a scalar conjunction. Either rebuild importing the surviving stages, or drop and let the release note (1466) carry the assembly claim with honest PARTIAL label. |
| 1466 `PostWageProductiveOwnershipRelease` (note) | EXTENDS | 1366 `EndogenousReproducingEconomyRelease.ReleaseEvidence`, `.release_ready_iff`, `.missing_milestone_not_release`; 1416 `ReleaseRecord`, `.proved_partial_and_open`, `.replication_attempts_and_successes` | Keep as gate checklist, expressed in 1366/1416 release-record terms so gate state is checkable. Correctly states not released, no DOI/version claimed. |

## Duplicate list with bridge-or-drop disposition (20)

Drop as stages, folding residual lemmas into the named module:
1424 (→815 `EnergyAllocation`), 1427 (→1372/251), 1432 (→251,
keep `shares_sum_preserved`), 1434 (→1429), 1442 (→1420),
1448 (→1429), 1460 (→1445/1275).

Keep only if rebuilt as a named corollary/instantiation (bridge),
otherwise drop: 1428 (corollary of 251 `income_total`/`income_floor`
and 1144 `dividends_by_share`), 1441 (instantiation of 1321
`DeterministicEndogenousEquilibrium`), 1444 (corollary of 1147
`ComputeCapitalTransition`), 1446 (rebuild importing 1437–1445 +
1331), 1452 (instantiate 1342/1343), 1453 (1067 waterfall over
1148 register), 1454 (1065 + 1344 formation), 1455 (1343 + 1345),
1456 (instantiate 1346 `SettlementPackage`), 1457 (corollary of
1145 `cap_no_dictator` / 1231 vote caps), 1459 (derive from 1150
reserve-first / 1396 `ViableAt`), 1461 (instantiate 1340
`IntegrityPackage`), 1465 (rebuild importing surviving stages).

If all 20 duplicates were dropped or bridged, the branch integrates
as 30 stages (3 NEW + 27 EXTENDS) with no loss of proved content:
every duplicate's headline is already available under the existing
name cited above, and the few residual lemmas are listed for
folding in.

## Priority wiring before any integration

1. State: map roadmap `S_t` and the twelve scalar `*System` records
   to `CanonicalEconomicState.State` (1317) projections; delete
   records that are pure restatements.
2. Kernel: bridge 1426/1445 (and any surviving 1459/1460 content)
   to `ViabilityForever` (1275), `WholeDomainSuccessorClosure`
   kernel (1324), and OWRV via 1139 `sustainable_iff`. Label the
   formula-repo `T`/`Γ`/`V∞` connection as roadmap-only until a
   draft actually instantiates it.
3. ESC: replace 1452–1456 scalar definitions with instantiations of
   1342–1346 (machine events as the new input class).
4. Remove the identical token `cited_distribution_leg` and unused
   `AutomationOwnership` imports in 1447–1465; replace with the
   per-stage composition named above.
5. Capstones 1441/1446/1461/1465 must import what they cap, or be
   relabelled scalar summaries.
6. 1463/1464 brought up to existing empirical discipline
   (1361/1409/1411 + formula-repo preregistration/holdout/bridge
   validation) before either is run.
7. Organs: no overlap and no bridge exists; do not claim five-organ
   instantiation for this branch without building it against
   `FIVE_ORGANS.md`.

Labels in the drafts themselves are honest (PARTIAL throughout,
1421 PROVED as stated, 1463/1464/1466 explicitly not proof/not run/
not released) and no withdrawn empirical claim is revived. The
overlap problem is composition, not overclaiming: the branch
re-proves in scalars what the programme already proves in general,
and integration should convert duplicates into bridges rather than
adding a parallel layer.

## Completed reuse counts — COMPOSE / BRIDGE / DROP-DUPLICATE (47 Lean stages)

Added 2026-12-16 from the audit above plus draft headers/imports/code
references. The 3 notes (1463, 1464, 1466) are excluded, so the counts
sum to the 47 Lean stages, not 50. Definitions match the Full Formula
audit: **COMPOSE** = an existing theorem/type is used in a non-`cited_*`
theorem feeding the headline results; **BRIDGE** = a genuinely new
interface/regime quantity with no exact counterpart already proved, but
as drafted a scalar/token layer beside the base, kept only after wiring
to the named existing module; **DROP-DUPLICATE** = generic scalar
arithmetic, a scalar restatement of a stronger existing result, a copy
of a sibling draft, or a capstone conjunction of supplied legs — drop
as a stage and fold any residual lemma into the named keeper. A stage
can compose existing names and still be DROP-DUPLICATE when those names
are restated verbatim (1432, 1434, 1428).

| Class | Count | Stages |
| --- | ---: | --- |
| COMPOSE | 4 | 1429, 1430, 1431, 1436 |
| BRIDGE | 23 | 1417, 1418, 1419, 1420, 1421, 1422, 1423, 1425, 1426, 1433, 1435, 1437, 1438, 1439, 1440, 1443, 1445, 1447, 1449, 1450, 1451, 1458, 1462 |
| DROP-DUPLICATE | 20 | 1424, 1427, 1428, 1432, 1434, 1441, 1442, 1444, 1446, 1448, 1452, 1453, 1454, 1455, 1456, 1457, 1459, 1460, 1461, 1465 |
| Total | 47 | Lean stages in 1417-1466 (1463/1464/1466 notes excluded) |

Cross-check against the earlier classes: NEW 3 + EXTENDS 24 Lean stages
split COMPOSE 4 / BRIDGE 23; DUPLICATE 20 = DROP-DUPLICATE 20.
Token evidence: `cited_*_legs` in all 10 stages 1437-1446 and the
identical `cited_distribution_leg` in all 17 Lean stages 1447-1465;
none feeds a headline proof. Imports are only the nine older modules
listed in finding 1; no draft imports Stages 1317-1416, the canonical
state, any ESC package, or a neighbouring draft.

### Flagged redefinitions and scalar copies

- **State:** roadmap `S_t = (K^AI_t, K^H_t, R_t, E_t, X_t, B_t)` plus
  twelve parallel records (`AIProductiveCapital.Stock` 1417,
  `HouseholdBudget` 1427, `DemandSystem` 1437, `ClearingSystem` 1438,
  `DistributionSystem` 1439, `LiquiditySystem` 1440,
  `EquilibriumSystem` 1441, `TransitionSystem` 1442,
  `IncomeTransition` 1443, `AccumulationSystem` 1444,
  `ReproductionSystem` 1445, `CapstoneSystem` 1446), none shown to be a
  projection of `CanonicalEconomicState.State` (1317). Smallest safe
  fix: one post-wage projection/refinement of the canonical state with
  the capital split explicit; delete the other records.
- **Kernel/viability:** no kernel is defined or composed; 1426, 1445,
  1459, 1460 are reserve/upkeep-forever scalars beside
  `ViabilityForever` (1275), `WholeDomainSuccessorClosure` kernel
  (1324), and `OWRVUpkeepBridge.sustainable_iff` (1139). 1445 imports
  `ViabilityForever` and never references it. Fix per table: bridge
  1426/1445, drop 1459/1460.
- **ESC:** 1452-1456 redefine recognition/claims/formation/evidence/
  settlement as scalars (`recognised`, `holderClaim`, `contractClaim`,
  `uncorrected`, `settlementPay`) beside 1060/1062/1065, 1142, and
  packages 1342-1346. All five DROP-DUPLICATE as stages.
- **Organs/Gamma:** no organ or Gamma operator is defined in code and
  no withdrawn memory/reflexive claim is revived; equally, no bridge
  to the five-organ architecture exists in this branch. Do not claim
  organ instantiation (e.g. 1452/1455 as Watcher, 1457 as Brake)
  without building that mapping.
- **Rights/claims:** `herfindahl` redefined (1433, use
  `CaptureConcentration.herf`), `holderClaim` (1453), `contractClaim`
  (1454), `canBlock` (1457), restated regime payoffs (1451). Fixes in
  table.
- **Scalar copies:** quadratic choice 1419/1422; share dynamics
  1432/1434/1448 copying 251/1429; labour-share path 1442 copying
  1420; affine stock recursion 1444/1460; conjunction capstones
  1441/1446/1461/1465; token `cited_distribution_leg` x17.

### Per-stage completed classification

| Stage | Module | Class | Exact existing module/theorem reused or to compose | Flag + smallest safe edit |
| ---: | --- | --- | --- | --- |
| 1417 | `AIProductiveCapital` | BRIDGE | `ComputeAugmentedProduction.output_pos`; should compose `GeneralProductionTechnology.weightedLinear` | `Stock`/`effective` parallel capital record; `bridge_compute_augmented` is a side leg. Edit: state `effective` as a `GeneralProductionTechnology.Technology` / projection of `CanonicalEconomicState.State.capital`+`computeCapacity`; move bridge leg into headline. |
| 1418 | `HumanMachineTaskSubstitution` | BRIDGE | prose only `AutomationOwnership.income`; nearest `InputSubstitutionAndComplementarity.compute_labour_threshold` | New task layer, import unused in code. Edit: import/wire automated fraction into 1419/1420; delete unused import or use `income` in headline. |
| 1419 | `EndogenousAutomationChoice` | BRIDGE | prose only `AutomationOwnership.income_total`; `InputSubstitutionAndComplementarity.compute_labour_threshold`, `FirmOperatorJointOptimality.compute_eq_cstar` | Quadratic-choice scalar copy of 1422 pattern. Edit: factor one quadratic-choice lemma shared with 1422; derive `aStar` from firm choice, not supplied costs alone. |
| 1420 | `LabourShareTransition` | BRIDGE | `AutomationOwnership.income`, `.income_total` in `total_income_bridge` (side leg); limit already `AutomationOwnership.income_tendsto` | `labourShare` scalar path; 1442 copies it. Edit: cite `income_tendsto` for income limit, keep share path only; absorb 1442 dated path here. |
| 1421 | `ZeroHumanLabourProduction` | BRIDGE | contrast `ComputeAugmentedProduction.Y`/`no_compute_no_output`; should compose `GeneralProductionTechnology.Essential` | Core new claim, `output` parallel to 1417 `effective`. Edit: define over 1417 stock and prove negation of `Essential`, not a parallel essentiality notion. |
| 1422 | `AutonomousCapitalInvestment` | BRIDGE | `CapitalOutput.capital_output`, `DepreciationGolden.kstar_d` in side bridge; should compose `ComputeCapitalTransition.investment_derived` | Quadratic copy of 1419. Edit: shared quadratic lemma; feed `xStar` into `ComputeCapitalTransition` stock-flow. |
| 1423 | `MachineMaintenanceAndDepreciation` | BRIDGE | `DepreciationGolden.D_pos` in side bridge; should compose `CapacityReplacement.replacement_holds`, `ComputeCapitalTransition.replacement_iff` | `nextStock`/`decayStock` recursion restated. Edit: keep `effectiveWear` only; derive next-stock results from 1073/1147. |
| 1424 | `AutonomousEnergyAndComputeSupply` | DROP-DUPLICATE | `EnergyAllocation.q_le`, `EnergyAllocation.Q` | DROP: `computeServices = min H (E/e)` is two-cap case of `Q`. Edit: drop stage; fold `target_feasible_iff`/`generation_threshold` into `EnergyAllocation`/`EnergySupplyInvestment` if wanted. |
| 1425 | `AutonomousCapitalFinancing` | BRIDGE | `FinancingClaims.units_value` (verbatim `issuance_recovers`); should compose `EscReplacementAndDistribution.distributions_only_free` | Funds/gap scalars beside reserve-first layer. Edit: state residual/gap over `EscReplacementAndDistribution.operatingSurplus`; delete verbatim issuance leg or make it headline. |
| 1426 | `SelfReproducingAutonomousProduction` | BRIDGE | `SelfReproduction.one_good_stock` side bridge; should compose `OWRVUpkeepBridge.sustainable_iff`, `ViabilityForever.reserve_criterion` | Kernel/upkeep shadow: steady threshold not shown equal to upkeep condition. Edit: prove threshold iff `q * δB ≤ g` / reserve criterion; otherwise drop. |
| 1427 | `HouseholdIncomeWithoutWages` | DROP-DUPLICATE | none in code; restates `AutomationOwnership.income`/`income_floor`, `LifecycleHouseholdEconomy.income_decomposition` | DROP: `HouseholdBudget`/`income`/`Feasible` parallel budget. Edit: drop stage or reduce to corollary of 1372 at zero wage. |
| 1428 | `OwnershipDividendDistribution` | DROP-DUPLICATE | `AutomationOwnership.income`; restates `.income_total` at zero labour, `ComputeOwnershipDistribution.dividends_by_share` | DROP: `dividend`/`total_dividends`/`dividend_floor` corollaries. Edit: fold as named corollaries of 251/1144, no independent stage. |
| 1429 | `UniversalProductiveOwnership` | COMPOSE | `AutomationOwnership.universal_issuance_converges`, `.pro_rata_preserves`, `.shareAt` in headline results | COMPOSE keeper for universal ownership; 1448/1434 copy it. Edit: absorb 1448 dilution/floor and 1434 entrant lemmas here; delete token legs elsewhere. |
| 1430 | `NonEmploymentHouseholdEquilibrium` | COMPOSE | `OwnershipDistribution.cdDemand`, `.cd_budget`, `.pure_capital_consumption`, `.assetless_no_labour_zero` | COMPOSE zero-labour specialisation. Edit: label specialisation; cite `HouseholdOptimalityBinding.equilibrium_household_binding` for integrated optimality. |
| 1431 | `PostWageFiniteEquilibrium` | COMPOSE | `OwnershipDistribution.cdDemand`, `.cd_budget`; should compose `FiniteHorizonEndogenousExistence.kernelAt_iff_exists_equilibrium` | Clearing at supplied prices, not finite-horizon existence. Edit: rename/relabel; show clearing supply is `KernelAt` witness or state why not. |
| 1432 | `AutonomousCapitalOwnershipDynamics` | DROP-DUPLICATE | `AutomationOwnership.shareAt_dev`, `.universal_issuance_converges`, `.pro_rata_preserves` verbatim | DROP compose-but-duplicate: deviation/convergence/pro-rata are 251 verbatim. Edit: drop stage; move only `shares_sum_preserved` to 1429/1436. |
| 1433 | `OwnershipConcentrationUnderAutomation` | BRIDGE | `AutomationOwnership.pro_rata_preserves` in NEGATIVE only; should compose `CaptureConcentration.herf`, `ConcentrationBounds.herf_eq_hhi` | Rights/concentration copy: `herfindahl` redefined. Edit: replace with `CaptureConcentration.herf` via `herf_eq_hhi`; keep dividend-gap only. |
| 1434 | `EndogenousOwnershipExpansion` | DROP-DUPLICATE | `AutomationOwnership.universal_issuance_converges`, `.pro_rata_preserves`; `ComputeOwnershipDistribution.fair_issue` | DROP: entrant corollaries of 251/1429. Edit: merge into 1429; delete stage. |
| 1435 | `IntergenerationalProductiveOwnership` | BRIDGE | `AutomationOwnership.pro_rata_preserves` in NEGATIVE only; should compose `Inheritance.divide`, `IntergenerationalOwnershipReproduction.inheritance_joined` | `heirShare` scalar beside dynasty layer. Edit: derive `heirShare` from `Inheritance.divide`; compose 1376 persistence threshold. |
| 1436 | `StableBroadBasedOwnership` | COMPOSE | `AutomationOwnership.shareAt_dev`, `.universal_issuance_converges`, `.rate_lt_one`, `.rate_nonneg` in headline results | COMPOSE floor preservation. Edit: bridge floor to `ConstitutionalIntegrityAndSafeguards.integrity_floor_forever`/`EndogenousWealthDistribution.successor_floor_joined`; absorb `shares_sum_preserved`. |
| 1437 | `PostWageAggregateDemand` | BRIDGE | cited legs only `AutomationOwnership.income_total`, `OwnershipDistribution.total_wealth`; should compose `OwnershipDistribution.aggregate_demand_eq` | State copy `DemandSystem`. Edit: delete `DemandSystem`/`cited_demand_legs`; state demand gap over 250 aggregate demand / canonical state projection. |
| 1438 | `OwnershipIncomeAndMarketClearing` | BRIDGE | cited legs only as 1437; should compose `OwnershipDistribution.clearing_ownership_neutral`, `EndogenousFactorPriceClearing.clearing_price_unique` | State copy `ClearingSystem`. Edit: keep `requiredDividend` as one-good specialisation; price formation cited from 1320 in headline. |
| 1439 | `DistributionDemandStability` | BRIDGE | cited legs only as 1437; escapes `OwnershipDistribution.aggregate_demand_ownership_neutral` | New heterogeneous-share mechanism in `DistributionSystem` record. Edit: delete record/cited legs; state transfer effect over 250 demand with heterogeneous shares. |
| 1440 | `LiquidityWithoutEmploymentIncome` | BRIDGE | cited legs only `FinancingClaims.nav_total`, `.par_trilemma`; should compose `EndogenousLiquidityDemand.optimal_balance` | State copy `LiquiditySystem`. Edit: keep `requiredBuffer` timing only; derive liquidity demand from 1378/1379 settlement layer. |
| 1441 | `PostWageGeneralEquilibrium` | DROP-DUPLICATE | cited legs only; restates `DeterministicEndogenousEquilibrium.deterministic_exists`, `GeneralProductionEquilibrium.equilibrium_package` | DROP: `EquilibriumSystem`/`equilibriumConditions` conjunction checklist, imports no neighbour. Edit: drop, or rebuild as 1321 instantiation at zero labour share. |
| 1442 | `AutomationTransitionPath` | DROP-DUPLICATE | cited legs only; copies draft 1420 `share_tendsto_zero`; `TransitionDividendLabour.labour_transition_exists` | DROP: `TransitionSystem`/`labourShareAt` dated copy of 1420. Edit: merge dated path into 1420; delete stage. |
| 1443 | `WageToOwnershipIncomeTransition` | BRIDGE | cited legs only; should compose `AutomationOwnership.income_tendsto` | `IncomeTransition` record; `full_replacement` threshold is new. Edit: delete record/cited legs; derive blend limit from 251. |
| 1444 | `PostWageCapitalAccumulation` | DROP-DUPLICATE | cited legs only; restates `CapacityReplacement.gap_closed`, `ComputeCapitalTransition.kc_converges` | DROP: `AccumulationSystem`/`stockAt` affine recursion copy. Edit: drop or restate as corollary of 1147 at post-wage investment rule. |
| 1445 | `PostWageInfiniteReproduction` | BRIDGE | cited legs only `SelfReproduction.one_good_stock`; imports `ViabilityForever` unused; should compose `ViabilityForever.viable_forever_iff_cumulative`, `.reserve_criterion` | Kernel shadow `ReproductionSystem`/`reserveAt`. Edit: prove `viable_forever` is `ViabilityForever`/`InfiniteKernel` membership for this reserve process; delete unused import if not. |
| 1446 | `PostWageDynamicEquilibriumCapstone` | DROP-DUPLICATE | cited legs only; restates drafts 1442-1445, `InfiniteReproducingEconomy.infinite_reproducing_economy` | DROP: `CapstoneSystem` redefines income/share/stock/reserve paths. Edit: drop, or rebuild importing surviving 1437-1445 + 1331. |
| 1447 | `ConcentratedPrivateOwnershipRegime` | BRIDGE | token `OwnershipDistribution.total_wealth` only; should compose `DistributionalIncidenceAndLossAllocation.IncidencePackage`, `.totalIncidence` | Two-group scalars beside incidence accounting. Edit: delete token leg/unused import; state owner/non-owner split over `IncidencePackage`. |
| 1448 | `UniversalOwnershipRegime` | DROP-DUPLICATE | token only; copies draft 1429, `AutomationOwnership.income_floor` | DROP: `equalDividend = Y/n` scalar copy of 1429. Edit: merge dilution/floor into 1429; 1451 cites 1429 for this regime. |
| 1449 | `PublicProductiveCapitalRegime` | BRIDGE | token only; should compose `PublicGoodsAndCollectiveInvestment.nextPublicStock`, `.collectiveResidual` | `publicTransfer` scalar beside public-stock/levy layer. Edit: keep leakage tolerance; derive transfer from 1397/1398. |
| 1450 | `MixedOwnershipRegime` | BRIDGE | token only; should compose `ComparativeFinancialArchitecture.weightedMixOf`, `.mixedOutputResidual` | `mixedClaim` scalar beside mix accounting. Edit: keep common-shock NEGATIVE; state claim via `weightedMixOf`. |
| 1451 | `InstitutionalDistributionComparison` | BRIDGE | token only; should compose `RegimeComparisonFrame.SameEconomy`, `BenchmarkEconomicModels.MatchedPrimitives` | Restates 1447-1450 as `universalPay`/`publicPay`/`concentratedNonOwner`. Edit: import surviving regime stages + matched-economy frame; delete restated payoffs. |
| 1452 | `AutonomousProductionEventRecognition` | DROP-DUPLICATE | token only; restates `EconomicEventRecognition.package_nothing_unrecognised`, `ComputeEventStateContracts.nothing_unrecognised` | DROP ESC copy `recognised = true + FP - FN`. Edit: drop scalar; machine events only as instantiation of 1342/1343 error rates. |
| 1453 | `MachineAssetOwnershipAndClaims` | DROP-DUPLICATE | token only; restates `FinancingClaims.waterfall`, `.senior_first`, `.loss_conservation` | DROP claims copy `residual`/`holderClaim`. Edit: drop scalar; machine-asset claims as `FinancingClaims` waterfall over asset register. |
| 1454 | `AutonomousContractFormation` | DROP-DUPLICATE | token only; restates `ContractFormation.Forms`, `.forms_enforceable`, formal `StateContingentContractFormation.FormationPackage` | DROP ESC copy `contractClaim`/`escrowShortfall`. Edit: drop scalar; machine offers as 1065 `Offer`/`Acceptance` feeding 1344. |
| 1455 | `AutonomousEvidenceAndAccountability` | DROP-DUPLICATE | token only; restates `AdversarialEvidenceAndTruth.TruthPackage`, `DisputeAppealAndResolution.residualAt`, `AppealsCorrection.appeal_helps` | DROP ESC/evidence copy `uncorrected`/`allocated` (same shrinkage shape as 1477/1550). Edit: drop scalar; accountability as 1345 residual under 1343 quality. |
| 1456 | `PostWageESCSettlementEquilibrium` | DROP-DUPLICATE | token only; restates `ESCIntegratedSettlementEquilibrium.SettlementPackage`, `.package_funding_identity` | DROP ESC copy `settlementPay` conjunction. Edit: drop scalar; instantiate 1346 package at zero wage share if kept as corollary. |
| 1457 | `PostWageOwnershipGovernance` | DROP-DUPLICATE | token only; restates `ComputeGovernance.cap_no_dictator`, `DynamicOwnershipVoteCaps.cappedWeights` | DROP rights/governance copy `canBlock`. Edit: drop scalar or corollary of `cap_no_dictator` at post-wage shares. |
| 1458 | `AutonomousProductionSystemicRisk` | BRIDGE | token only; should compose `SystemicCrisisAndContagion.cascade_containment_threshold` | `roundLoss` geometric decay beside cascade layer. Edit: delete token leg; identify decay-below-one with 1394 containment threshold. |
| 1459 | `PostWageDistributionalViability` | DROP-DUPLICATE | token only; restates `EscReplacementAndDistribution.distributions_only_free`, `.ReserveFirst` | DROP kernel/reserve copy `requiredSurplus = floor + maintenance`, `nextCapital`. Edit: derive from 1150/1396 `ViableAt` or drop. |
| 1460 | `AutonomousEconomyCrisisRecovery` | DROP-DUPLICATE | token only; restates draft 1444 affine recursion, `ViabilityForever.recovery_then_forever` | DROP `capitalAfter`/`recovery_iff` copy. Edit: merge recovery bound into bridged 1445; delete stage. |
| 1461 | `PostWageConstitutionalEquilibrium` | DROP-DUPLICATE | token only; restates `ConstitutionalIntegrityAndSafeguards.IntegrityPackage`, `.constitutional_integrity_headline` | DROP `constitutionalConditions` conjunction checklist. Edit: drop, or instantiate 1340 package at post-wage parameters. |
| 1462 | `PostWageEconomicIdentification` | BRIDGE | token only; should compose `EmpiricalIdentificationAndCalibration.IdentificationFibre`, `.regime_not_identified_from_observables` | `dividendOf` identification scalars beside fibre layer. Edit: delete token leg; express share/surplus identification in 1360 fibre language. |
| 1465 | `PostWageFormalTheoryCapstone` | DROP-DUPLICATE | token only; restates drafts 1447-1462 in prose, not imported | DROP `capstonePay`/`capstoneSettlement`/`joint_theory_statement` conjunction. Edit: drop, or rebuild importing surviving stages; release note carries assembly claim. |
