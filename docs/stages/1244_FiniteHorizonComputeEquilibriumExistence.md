# Stage 1244: FiniteHorizonComputeEquilibriumExistence: finite-horizon existence, restricted form


**Status: NEGATIVE-superseded. VACUOUS as integrated.** Existence is OPEN. The Stage 1247 audit showed hypothesis `hcons` is unsatisfiable, so the headline is vacuous. See Stage 1247. Integrated in v2.31.

## The engine correction

The design sketch preferred the set-valued GND lineage
(`SetValuedGND.setValued_gnd` alone) on the Stage 1242 map with
Stage 1243's Walras inequality as its `hwal` hypothesis. On
inspection of the integrated interfaces that route does not apply
honestly, for three reasons, each now stated in the module
header:

1. **Walras weights are not simplex prices.** Stage 1242's map
   has one scalar price (goods numéraire) and four components;
   Stage 1243's value weights them `(1, p, p, -1)`, the funding
   component entering with a minus sign because it is investment
   less funds. The GND engine needs Walras at simplex price
   vectors for a correspondence on price vectors. Transporting
   the integrated map to that shape means redefining it (two-price
   demands, a funding sign convention, a price-ratio map with a
   closed-graph failure where the goods price vanishes), which
   is a new correspondence, not Stage 1242's.
2. **Exact clearing pins the price.** Stage 1174 `JointClearing`
   carries the price-cost field, so an exactly clearing price is
   unit cost (Stage 1242 `boundary_price_not_clearing`). A GND
   argument delivers free-disposal inequalities; converting
   them to exact clearing needs the consistency conditions
   anyway. The distance between the two is stated in
   `existence_scope`, not papered over.
3. **The system is overdetermined at fixed context.** Household
   and firm compute demand determine the price; supply
   aggregation, the goods identity and the funding identity are
   then conditions on the context, not equations the price can
   also solve. Stage 1243 already priced this: Walras is
   necessary, not sufficient (`walras_not_clearing`).

What the fixed point genuinely derives is the compute-market
price: household demand `θ * e / p` against firm derived demand
`Cstar p`, singletons continuous on the truncated box (Stages
1239/1240), boundary signs supplied. That is the
one-dimensional intermediate-value step. No GND module is
imported: one lineage enters, and it is the scalar one the
integrated map supports. Comparison: Stage 1216 supplies demand
continuity and boundary conditions for a supplied demand form
and runs Brouwer; here the demand forms are integrated best
responses and the boundary signs are named per date, but
attainability and goods consistency are supplied where Stage
1216 supplies its demand system. Neither is general existence.

## What is proved

- `FiniteHorizonEquilibrium`: state, price and supplied context
  paths; feasibility to the horizon; boxed prices and Stage
  1242 clearing selections before it; Stage 1237 steps;
  constitution and access fixed; named terminal condition.
  Data plus proof fields over the Stage 1237 state, no new
  economy bundle. Adaptation from the design sketch: the
  context path is a field (Stage 1242 `ClearingSelection` takes
  a context, so the equilibrium must carry it), and the state
  type is the integrated `DynamicState I P`, not the sketch's
  `DynamicState I κ J P`.
- `DateConsistency`: per-date named hypotheses: labour
  aggregation, positivity, goods investment within the Stage
  1238 invariance bound, boundary signs for the compute market
  on the price box, and attainability at any compute-clearing
  price (supply aggregation, portfolio split, goods identity,
  funding identity, compute investment within bound costing
  exactly the funds allocation at the hardware price). Each
  clause traces to a Stage 1239–1243 boundary failure.
- `per_date_clearing_exists`: one date clears. Intermediate
  value on household-versus-firm compute excess demand;
  attainability for supply, goods and funding; explicit
  successor stepping at the supplied issuance rule, constitution
  and access unchanged, investment within invariance bounds.
- `finite_horizon_equilibrium_of_unsatisfiable_consistency` (vacuous): per-date
  clearing plus induction through Stage 1238
  `feasible_invariant`, via choice of successor at every date
  and state. Fixed rule by construction. Hypotheses: parameter
  validity, interior taste `0 < θ < 1`, positive price floor,
  feasible initial state, per-date consistency at every
  feasible state with the initial rule, terminal condition at
  every feasible state.
- `equilibrium_identification`: per-date Stage 1174
  `JointClearing`, Stage 1155 `ClearsAt`, Stage 1173 `Funding`
  under the Stage 1242 identification hypotheses (price at unit
  cost, cost identification, attainable dispatch); spending
  share derived (Stage 1242 `clearing_spending_share`); Stage
  1024 `Finite T` projection under the Stage 1237 legs.
- `stationary_regression`: constant feasible clearing state is
  an equilibrium at every horizon; Stage 1175 stationary
  aggregates unique, distribution not pinned.
- `existence_scope`: restriction to shorter horizons; boundary
  price not joint clearing away from unit cost and below-cost
  non-clearing (Stage 1242); no fake convexity for rule choice
  (Stage 1241); Walras inequality in Stage 1243's form.
- `existence_not_uniqueness` (NEGATIVE): dispatch ties alongside
  one transition (Stage 1237 determinacy boundary), tied rent
  segment at identical aggregates (Stage 1160).
- `existence_not_viability` (NEGATIVE): clearing every date of
  the horizon, yet finite reserve with negative upkeep exits
  viability at some horizon with priced failure date (Stage
  1156). Stage 1246's question.

## Supplied versus derived

Supplied: parameters, truncation, initial state, context path
(including shock and history path inside budget and book),
terminal condition form, per-date consistency. Derived:
clearing price at every date, successor states, feasibility and
fixed rule along the path, identification with the programme's
economy, regressions, scope and boundary statements.

## Imports

`ComputeBudgetWalrasConsistency` (Stages 1243, and through it
1242/1237/1238/1239/1240), `ContractGovernanceCorrespondence`
(Stage 1241), `ComputeProjectViabilityPath` (Stage 1156),
`TiedBottleneckRentAllocation` (Stage 1160),
`StationaryProductiveComputePath` (Stage 1175). No GND-lineage
module imported, for the reasons above; the intermediate-value
theorem is Mathlib's. All imports used by qualified name.

## Limits and retained opens

Endogenous amendment or access change within the horizon
(Stage 1241: discrete, no convexity, Kakutani does not apply);
stochastic general CRRA existence; infinite horizon; invariant
law for compute capital; LP shadow-price existence under
binding shared inputs (Stage 1160 interface); identity
uniqueness in the world; metering truth; almost-sure ruin;
truncation non-binding proved rather than named (boundary
signs and invariance bounds are hypotheses); terminal condition
derived rather than supplied. Uniqueness, viability, stability
and welfare are not claimed; the two NEGATIVEs are the
uniqueness and viability boundaries in theorem form.

## Risks

Integrated and compiled in the library. Main fix-forward spots:
`intermediate_value_Icc'` argument and image-membership shape;
`Nat.rec` motive and successor reduction in the principal
theorem's invariant induction and field assembly; anonymous
constructor flattening through `StepWith` / `ClearingSelection`
/ `excessDemand` definitions; `Prod.ext` component reduction in
the clearing tuple; the `FeasibleStates` conjunction index for
governance ranges; `choose` splitting in the successor choice;
transitive name resolution (`FactorPrices`, `HouseholdPlan`,
`EnterpriseInvest`, `GridCapacityInvestment.ShortRun`,
`CostBasedComputeDispatch`: all reachable via direct imports,
standard in this repo); unused-import lint if any import
resolves only transitively. Proofs otherwise direct citations,
intermediate value, induction and elementary arithmetic; no
statement gaps known beyond the named hypotheses.

## Batch F hollow audit

NEGATIVE-superseded. VACUOUS headline. Consistency hypothesis is unsatisfiable by Stage 1247. Existence is OPEN. Per-date clearing remains conditional on supplied attainability and boundary signs.

## Backfill witness/NEGATIVE (not compiled)

Check-first found NEGATIVEs but no concrete witness applying a
headline by name, so one pair was added, additions only, with
existence still OPEN and the vacuous headline not upgraded:
`existence_scope_witness` applies `existence_scope` at the
Stage 1237 witness parameters, price box `Set.Icc (1 / 2) 2`,
horizon `0` and the trivial terminal condition (its
rule-choice/midpoint-decisiveness leg);
`clearingSelection_full_taste_NEGATIVE` is the same model
dropping the named hypothesis `hθ1 : par.θ < 1` of
`per_date_clearing_exists` (`θ = 1`: no context, state and
boxed price form a clearing selection). Corrected count: 11
declarations (2 structures, 9 theorems), 11 `#print axioms`
lines. Status remains NEGATIVE-superseded / VACUOUS headline /
existence OPEN. These additions were not compiled in this
round; the CI verdict is still owed.
