# Stage 1256 — EndogenousFiniteHorizonExistence

**Label: PARTIAL.** 13 declarations, `#print axioms` on each.
Integrated in v2.31, compiled in the library; CI compiles the integrated library. Manifest,
lakefile and axiom-log entries follow CI confirmation.

## Objective

Strengthened principal theorem replacing Stage 1244: finite
horizon at every `T` and an infinite path, with governance, ESC
stocks, issuance and hours endogenous through Stages 1248–1255;
no context field, no `rule_fixed` field, no supplied terminal
predicate. Terminal condition is invariant-domain membership
(Stage 1254 floor). Price path is constant at unit cost in the
slack regime, stated plainly.

## Decision recorded: the good-set closure

No landed stage proves the Stage 1255 regime conditions persist
at the successor: successor adequacy (Stage 1254's flagged
clause), successor labour consistency, distribution endpoints
and return-regime persistence (Stage 1251
`equalisation_not_persistent`) have no preservation proofs. The
principal theorem therefore takes a named set `Good`, contained
in the invariant domain, closed under one derived step
(`GoodStates`). This is the invariant-domain idea one level up,
stated as a hypothesis — not quantified over all feasible
states, which was Stage 1244's vacuity defect (Stage 1247).
Proving the whole domain is good is the wave's largest named
remnant. Satisfiability is exhibited by the stationary
singleton witness, so the theorem is not vacuous. Deviation from
the design sketch, which left the successor-existence hypothesis
implicit in "recursion on successor existence": it is now a
named, checkable hypothesis with a witness.

## Definitions

- `Step' par sel s s'`: Stage 1237 `StepWith` at the selection
  the derived quantities determine (labour, required allocation,
  residual compute investment `invCOf` of saving plus retained,
  issuance rate and rule), plus a Stage 1252 dated-stock update
  at some recognition fraction and clearing quantities (named
  interface; solvency conditions are Stage 1254 hypotheses,
  cited in acceptance).
- `GoodStates par menu b Good`: every good state is in the
  domain and carries a regime selection and a good `Step'`
  successor.
- `EndogenousEquilibrium par menu b T`: state, selection and
  price paths; domain membership to `T`; regime, clearing
  (`ctxOf`, defined context) and steps before `T`; price equal
  to unit cost; terminal domain membership. Each field own
  line/type.
- `stationaryParams`, `stationarySelection`: witness instance.

## Theorems

1. `endogenous_equilibrium_exists` — principal: validity,
   positive floors, closed good set, initial good state give an
   equilibrium at every horizon and an infinite path with
   per-date domain, regime, literal `DateConsistency` for
   `ctxOf`, clearing at unit cost and steps. Recursion /
   dependent choice on closure; no compactness claimed.
2. `endogenous_identification` — per date, Stage 1174
   `JointClearing`, Stage 1155 `ClearsAt`, Stage 1173 `Funding`
   (Stage 1255 identification, hypotheses discharged), derived
   spending equation `θ * expenditure = γ * Y` at positive
   output, price at unit cost.
3. `viability_joined` — capacity/cash/reserve/escrow floors at
   every date including terminal; non-negative Stage 1246
   viability slack under budget-identification hypotheses
   (Stage 1254 `terminal_floor`).
4. `acceptance_tests_wave11` — quantified headline legs:
   1247 vacuity audit, 1248 labour fixed point existence and
   uniqueness, 1249 distribution absorber iff, 1250 slack
   supply attainability, 1251 funding by construction, 1252
   receipts/haircut identities, 1253 menu successor validity,
   1255 consistency and clearing as conclusions.
5. `boundaries_wave11` (NEGATIVE) — bundled retained opens,
   including the Stage 1247 audit (`SuppliedConsistencyAudit`:
   supplied consistency contradictory, boundary signs degenerate),
   in
   landed form: condition necessity (1255), median blocking
   (1253), equalisation non-persistence (1251), slack not
   entry-stable (1250), recognition gap unfundable (1252),
   identification not existence (1245), existence without
   viability dies in finite time (1244). Heterogeneous
   input-price formation, identity, metering truth, stochastic
   and general CRRA existence, invariant law, LP shadow prices,
   uniqueness, domain basin and whole-domain goodness remain
   open in prose.
6. `existence_regressions` — restriction to shorter horizons;
   `DateConsistency` discharge corollary along any equilibrium;
   Stage 1244 per-date lemma with hypothesis as conclusion.
7. `equilibrium_witness` — non-vacuity, extending Stage 1255:
   witness economy with `θ = 2/7` (required allocation `1/2`
   exactly replaces depreciated goods capital), distribution
   `1/2`, expenditure `7/2`, retained `1`, residual compute
   investment `1/2` replacing outflow. Singleton good set
   closed (state steps to itself), every principal hypothesis
   proved, equilibria at every horizon, unit stocks, labour
   `1/4`, compute quantity `1`, output `4`.

## Supplied versus derived

Supplied: parameters and validity, menu, bounds and floors,
closed good set, initial good state, gate truth and identity
inside the regime/domain definitions. Derived: context,
selection path, consistency, clearing, identification,
viability floor, finite and infinite equilibrium paths.

## Risks for CI

Not compiled. Main fix-forward spots: `choose` on the good-set
successor package and `Function.iterate_succ_apply` reduction
in the path construction; anonymous-constructor flattening of
`EndogenousEquilibrium` and the witness tuples; `StepWith`
component order in the witness step; share-stationarity `simp`
through `stepK`/`saveStep`/`issue`; dated-stock equality by
`simp` on `stepStocks`; section-implicit citations in the
acceptance/boundary bundles (`hcons_unsatisfiable`,
`slack_supply_attainable`, `recognition_gap_unfundable (J := J)`,
`existence_not_viability`); unused-import lint if
`ComputeEquilibriumViability` or
`ComputeEquilibriumMultiplicityBoundaries` resolve only
transitively (both used by qualified name). Witness arithmetic
adapted from the Stage 1255 witness proof with `θ = 2/7`,
`D = 1/2`, `alloc = 1/2`.

## Stricter audit fix

`initial_outside_domain_no_equilibrium` starts below the goods capital floor. The good set is closed. No equilibrium or domain path starts there. Status remains PARTIAL.


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.

## Backfill check (1255-1259 round)

Pair already present, note only, no formal change:
`equilibrium_witness` applies the headline
`equilibrium_from_supplied_good_set` by name at the stationary
witness, and `initial_outside_domain_no_equilibrium` is the
same-model NEGATIVE dropping the single named hypothesis
`hs0 : s0 ∈ Good` (closed good set and positive floors hold;
no equilibrium or domain path starts below the floor).
Label remains PARTIAL; whole-domain goodness remains OPEN.
