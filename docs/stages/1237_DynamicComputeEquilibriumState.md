# Stage 1237: DynamicComputeEquilibriumState: one state and transition for the joined economy

**Status: PARTIAL.** Definition-and-joins stage, the spine of Wave
10. One state/transition object extending Stage 1024, with
projection, stationary embedding, determinacy boundary, coherence
and governance characterisations. Equilibrium itself is Stage 1244
(expected PARTIAL); feasibility, invariance and truncation are
Stage 1238; correspondences are Stages 1239–1241. Integrated in v2.31 and compiled in the library. Manifest, lakefile and
axiom-log entries are in the integrated library.

## What is proved

Until now the compute parameters lived only as theorem binders, the
stationary bundles of Stages 1176/1184/1186 each re-assembled the
economy in their own form, and Stage 1024's
`ProductiveOwnershipEconomy` carried goods-only primitives with path
predicates but no compute stock, dated budget/book, or institutional
tuple. `ComputeEquilibriumParams` extends Stage 1024 with the
compute exponent `γ` (curvature is `σ`), the three outflow rates
kept distinct as in Stage 1147, taste `θ`, curvature `σ`, compute
and hardware prices `uc`/`ph`, patience by type, input prices and
requirements in the Stage 1184 form, and the grant ballot low rule
`lo`. `ParamsValid` extends Stage 1024's `Valid` with the compute
ranges; `par.lam < 1` stays a separate hypothesis, as in Stage 1024.
`DynamicState` carries goods and compute stocks, shares, hours, the
Stage 1149 budget, the Stage 1230 constitution, the Stage 1233
access regime and the Stage B1 book. Prices are not state fields:
they are per-date correspondence variables, and storing them would
prejudge clearing. `Step` is a relation over selections (labour,
both investments, issuance rate and rule), with budget/book path
objects persisting and constitution/access fixed or changed by a
decisive coalition. The issuance rule is a named disjunction —
supplied `par.lam` or retaken vote: never conflated.

- `state_projection_1024`: a `Step` path with goods-only selections
  (investment the saving share of output, issuance at the supplied
  rule) satisfying the within-period positivity, hours,
  factor-price, issuance-rate and simplex legs projects to Stage
  1024's `Finite T`, by exact abbrev unfolding to Stage 1014's
  `FiniteEq`: accumulation, share step and labour aggregation are
  the `Step` legs, the rest named hypotheses. Conversely Stage
  1024's constructed path lifts to a `Step` path at zero compute
  stock with institutional fields fixed. The goods-only economy is
  the zero-compute special case, not a competing definition.
- `stationary_state_embedding`: a Stage 1184 `Wave4Eq` tuple embeds
  as a constant state with `Step s s`, replacement investments
  selected, simplex shares and unit labour aggregation, under the
  named share-stationarity hypothesis `saveStep par.κ x = x`.
  Stage 1186 `ReproducingEconomy` and one-date Stage 1176
  `ProductiveComputeEq` forms embed the same way; the Stage 1186
  worked example (`K = 8`, `Kc = 4`) is the concrete instance, with
  parameters matching the worked-example economy.
- `step_determinacy_boundary`: the scalar outflow rate is Stage
  1147's `δc` at constant component paths; given a selection, two
  admissible successors agree on stocks, shares, budget and book;
  Stage 1185 `transition_unique` is carried in quantified form;
  and at a cost tie two distinct feasible dispatches of identical
  cost are both optimal (Stage 1154 `ties_not_pinned`) alongside
  one and the same state transition. Dispatch is a selection, not
  state; the relation form is proved necessary.
- `register_budget_book_coherence`: in a coherent state, shares are
  on the simplex, owner claims reconcile to the compute stock with
  the cash flow splitting by outflow cause (Stage 1148
  `claims_reconcile` at `Kreg t = Kc`), the cash identity runs on
  settled book receipts with owed-but-unsettled amounts absent from
  the inflows and the budget is exactly Stage B2's `escBudget` of
  its own lines, and the Stage 1217 ledger join recovers Stage B1
  receipts as the operator's net fibre when buyer and operator are
  distinct. Each identity cited, none re-derived.
- `governance_fields_live`: amendment steps are exactly `Amends`
  plus `applyAmendment` with version incrementing by one; access
  steps are exactly `AdmitsVote` plus `applyAccess` with version
  incrementing, quota preserved and new sets installed; fixed-rule
  paths keep both fields at their date-`0` values (the hypothesis
  Stage 1244 will use); every `Step` successor's governance fields
  satisfy the two disjunctions. No third channel.
- `state_not_equilibrium` (NEGATIVE): unit stocks, simplex shares,
  reconciling register, zero settled receipts on an empty book —
  coherent and `Step`-admissible: at price `2` against unit input
  cost `1`, where no joint-clearing selection exists at that price.
  State, feasibility and admissibility are not equilibrium.
- `supplied_lam_not_voted_lam` (NEGATIVE): on the Stage 1127 flip
  path carried by Stage 1227, the voted rule is `0` at date `0` and
  `1` from date `1`; no single supplied `lam` equals it at both
  dates. Fixed-rule and retaken-vote results do not transfer
  without the frozen-vote hypothesis.

## Assumptions, supplied objects, limits

Supplied: parameters, the identification of households with
access-decision holders (access regime over `I`, the form
`AdmitsVote` consumes; ESC parties `P` distinct, identification
`I = P` a further hypothesis where needed), history/book sequences
inside the path objects, the ballot `{lo, 1}`, every selection
inside `Step`, the within-period legs in the projection, and
share-stationarity in the stationary embedding. Derived:
projection and lift, embedding, determinacy boundary, coherence
identities, governance characterisation.

Not claimed, retained open: existence, uniqueness, identification
and viability of equilibrium (Stages 1244–1246); feasibility,
invariance, compactness and truncation (Stage 1238);
correspondence properties (Stages 1239–1241); that fixed or
separated governance arises or persists; LP shadow-price existence
(Stage 1160 interface retained); metering truth; identity
uniqueness in the world; a.s. ruin. Interest-free discipline
throughout: investment selections are quantities to be funded from
saving and retained resources at the clearing stages; no fixed
interest-bearing claim enters the state or the transition.

## Design corrections and adaptations

- The access regime is over households `I`, not ESC parties `P` as
  sketched: Stage 1233's `AdmitsVote` takes weights and regime over
  the same type, and the weights here are ownership shares. The
  identification of parties with households is named as supplied
  wherever a later stage needs it. `DynamicState` accordingly
  carries type parameters `I P` only; `κ`/`J` live in the
  parameters, where the register and dispatch stages consume them.
- Outflow rates are three scalar fields `δw δr δo` with
  `outflowRate` their sum, rather than a scalar `δc`: Stage 1176's
  shortfall form and Stage 1147's decomposition both keep the
  components distinct, and `step_determinacy_boundary` identifies
  the sum with Stage 1147's `δc` at constant paths.
- `uc` and `ph` are parameter fields beyond the design sketch: the
  Stage 1184/1186 tuples are stated at those prices, and the
  embedding identifies parameters field by field rather than
  carrying them as loose binders.
- The stationary embedding needs share-stationarity
  `saveStep par.κ x = x` as a named hypothesis: Stage 1184 supplies
  the distribution and does not prove it stationary under the
  saving step, so a constant state path is not available without
  it. The worked-example instance satisfies it at constant saving
  weights.
- The projection's within-period legs (hours optimality, factor
  prices, issuance rate, positivity, simplex) are hypotheses, as
  the design states: `Step` carries accumulation, share step and
  aggregation, and the theorem is the exact assembly into
  `FiniteEq`, not a derivation of the within-period equilibrium.
- `Selection`, `StepWith` and `Coherent` are named definitions, so
  the module has 15 declarations against the design's 10–12; the
  determinacy boundary and coherence predicate need the names for
  Stages 1238–1246 to consume.

## Imports

Stage 1024 (`ProductiveOwnershipEconomy`), Stages 1176/1186
(`ProductiveComputeEquilibrium`, `EndogenousReproducingEconomy`,
with Stage 1184 reached through it), Stage 1147
(`ComputeCapitalTransition`), Stage 1148 (`ComputeAssetRegister`),
Stage 1149 (`ComputeFirmBudgetPath`), Stage 1154
(`CostBasedComputeDispatch`), Stage 1185
(`ComputeTransitionStability`), Stage 1227
(`RepeatedComputeIssuanceVoting`), Stage 1230
(`ComputeConstitutionalAmendments`), Stage 1233
(`ComputeParticipationAccessGovernance`), Stage B1
(`RecognisedReceipts`), Stage B2 (`EscFinancedProject`), Stage
1217 (`ComputeEventRevenueLedger`), and the primitive modules
named in statements (`VotedOwnership`, `ConstrainedShares`,
`JointGoodsLabourComputeClearing`, `JointComputeFactorChoice`,
`FactorPrices`, `HouseholdPlan`, `EnterpriseInvest`,
`IntegratedFinite`, `DisputeFinality`, `EscPrimitives`,
`RightsObligations`, `ComputeClaims`, `VotingPower`,
`JointHouseholdSaving`, `ComputeEventStateContracts`). All
citations verified by grep against `formal/`; named arguments
supplied on section-implicit citations throughout (Stage 1148
register/stock/outflow paths, Stage 1149 budget, Stage 1154
dispatch data, Stage 1185 path data, Stage 1217 ledger types,
Stage 1230 holder type).

20 declarations: `ComputeEquilibriumParams`, `outflowRate`,
`ParamsValid`, `DynamicState`, `Selection`, `StepWith`, `Step`,
`Coherent`, `witnessParamsFin1`, `witnessStateFin1`, and nine
theorems, each with `#print axioms`. No
sorry/admit, no variable named with the lambda symbol, structure
fields each on their own line with their own type.

## Backfill witness/NEGATIVE (not compiled)

Added `witness_register_budget_book_coherence_backfill`, applying
`register_budget_book_coherence` by name at the concrete
`witnessParamsFin1`/`witnessStateFin1` with a reconciling register,
and `negative_register_coherence_without_hcoh_backfill`, the same
model with shares doubled off the simplex, dropping the single
named hypothesis `hcoh` so the simplex conclusion fails. Additions
only, no weakening and no label upgrade: status remains PARTIAL.
Corrected declaration count: 20 (18 before this backfill, including
`witnessParamsFin1`, `witnessStateFin1` and
`witnessParamsFin1_valid`, which the earlier count of 15 omitted).
Not compiled locally; CI is the verdict.
