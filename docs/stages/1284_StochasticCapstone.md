# Stage 1284: stochastic capstone — general CRRA under shocks assembled

**Label: PARTIAL** (assembly of PARTIAL stages). Module:
`formal/StochasticCapstone.lean` (integrated).
Milestone 6 capstone; depends on 1277–1283, regression to 1196,
1256, 1270. Design: `STAGE_1277_1284_DESIGN.md` §1284.

## What is proved

Assembly only — no leg is proved here that an earlier stage did
not prove.

- `Assumptions`: every remaining supplied item listed as a named
  field, each on its own line with its own type: dated CRRA
  economies `E` (kernel inside each economy, Stage 1040 language),
  per-date validity `hV` (curvature `σ > 0`, taste `θ ∈ (0,1)`
  interior — essential, Stage 1240/1278 — positive endowments,
  cap, price floor `qmin > 0`, utility continuous/quasiconcave on
  capped budgets), uniform-in-date bound `B`/`hB`, deterministic
  parameters `par`/`Vpar`, governance `menu`, domain bounds `b`
  with positive floors, per-state derived selection `sd` with
  per-state domain membership `hs` (successor adequacy in every
  reachable state, named inside `hs`, not derived) and per-state
  regimes `hr`, grid `tech`/`policy`/`grid` (projection supplied,
  Stage 1281). **No consistency field** (derived statewise, Stage
  1279; the Stage 1244 pattern is not repeated) and **no adequacy
  field** (adequacy is an implication antecedent in the main
  theorem, so the witness discharges every hypothesis assumed).
  Menu/agenda enter only through `menu`/`sd`; gate truth/metering
  assumed nowhere.
- `stochastic_crra_capstone` (main): supplied items read back at
  every date (kernel stochastic, `σ`/`θ` ranges, positive floor);
  Stage 1279 context-from-choices at date zero (clearing state
  prices, pathwise consistency, derived clearing in every state);
  Stage 1280 infinite-horizon equilibrium with price/excess
  bounds; Stage 1281 invariant grid law with mean bound
  (stationary-law); Stage 1282 luck concentration (pathwise,
  herf `1/2 → 5/9`); Stage 1283 multiplicity is OPEN. No two distinct clearing prices are claimed; adequacy-at-every-date ⇒
  floor-inessential clearing at every date.
- `floor_inessential_of_adequacy`: adequacy leg extracted.
- `acceptance_tests_m6`: quantified headline legs of 1277
  (Kakutani interface), 1278 (finite existence), 1279 (witness),
  1280 (infinite existence), 1281 (grid law), 1282 (luck), 1283 (multiplicity OPEN), cited in landed form.
- `boundaries_m6` (NEGATIVE bundle): grid refinement escaping
  every finite mean bound (continuum invariant law OPEN, Stage
  1195); grid law not a capital law on `ℝ`; expected consistency
  not pathwise (insolvent mass `1/2`); recognition gap `ψ = 1/4`
  breaking funding statewise (metering truth open); selection not
  canonical; horizon-dependent selection breaking coherence;
  infinite clearing not stationary; `ownership_does_not_insure_
  wage_risk` (Stage 1193) quantified and retained in full;
  Stage 1196 expected-solvency leg; zero-price blow-up and empty
  full-taste response (Stage 1278).
- `deterministic_regression`: identity kernel stochastic with
  expectation = evaluation (Stage 1278); Stage 1256 endogenous
  witness and Stage 1270 governed witness in landed form. The
  stochastic layer contains the deterministic governed economy
  unchanged; stochastic governance joined to clearing is
  Milestone 7, not claimed.
- `capstone_witness` (non-vacuity): explicit `Assumptions`
  instance extending the frozen Stage 1278/1279 two-state numbers
  (`σ = 2`, `θ = 1/4`, endowment `2`, cap `M = 5`, floor
  `qmin = 1/4`, uniform bound `B = 5`, Stage 1281 witness grid),
  numbers checked by `rfl`, pathwise consistency / infinite
  equilibrium / grid law / luck obtained from the main theorem.
- `no_complete_stochastic_claim` (NEGATIVE): Stage 1196 honesty
  NEGATIVE transported with the updated list.

Quantifier discipline throughout: pathwise (1279, 1282),
in-expectation (1192/1196 split, 1282 expectation leg in its
stage), stationary-law (1281) never conflated.

## Supplied vs derived

Supplied: exactly the `Assumptions` fields above, plus adequacy
only as an implication antecedent. Derived: everything in the
main conclusion, by citation. No new proof content beyond
assembly and the supplied-items read-back.

## Not claimed

Continuum capital invariant law on `ℝ` (OPEN); grid refinement
limit; uniqueness/canonical selection for `σ > 1`; stochastic
governance joined to clearing (M7); metering/gate truth;
insurance of wage risk by ownership; pathwise solvency from
expected solvency; intertemporal budget linkage across dated
economies (Stage 1280); identification of Stage 1278 state prices
with the Wave A unit-cost slack price (Stage 1279); welfare
ranking of multiple equilibria.

## Verification

Citations grep-verified in `formal/`:
`FixedPointToolkit.kakutani_interface`;
`StochasticFiniteCRRA.stochastic_crra_equilibrium_exists /
floor_not_binding_of_adequacy / zero_price_no_extension /
crra_witness / degenerate_kernel_regression / witnessEconomy`;
`StochasticContextFromChoices.context_from_choices_exists /
expected_context_not_pathwise_context /
recognition_gap_statewise / stochastic_context_witness`;
`StochasticCRRAInfinite.stochastic_infinite_exists /
horizon_dependence_breaks_coherence / limit_not_stationary /
infinite_witness`; `ComputeCapitalInvariantLaw.
grid_stationary_exists / refinement_boundary /
grid_law_not_capital_law / witnessTech / witnessPolicy /
witnessGrid / witnessLaw`;
`StochasticOwnershipLimit.luck_concentrates`;
`CRRAMultiplicity.multiplicity_exhibit / selection_not_canonical
/ multiplicity_witness`;
`StochasticProductiveComputeGE.no_complete_stochastic_economy_
claim`; `StochasticWorkerOwnerGEPartialDepreciation.
ownership_does_not_insure_wage_risk`;
`EndogenousFiniteHorizonExistence.equilibrium_witness`;
`GovernedEconomyFinite.governed_witness`. Named arguments on
section-implicit citations (`recognition_gap_statewise (J :=
Fin 1)`, `degenerate_kernel_regression (S := Fin 2)`,
`zero_price_no_extension (θ := 1/4) (e := 2) (p := 1/2)`).
Integrated in the library. Risks: conjunction
projection indices into cited bundles (`grid_law_not_capital_law
.2.2.2.2`, `infinite_witness.2.1`, `no_complete... .1` — checked
against statements); implicit-binder lambda elaboration in
quantified acceptance/boundaries legs; unqualified `closedGraph`
resolving through the transitive dependency import; `rfl` number
checks through the `set` witness instance; transitive qualified
names (`MaximumTheorem.simplex`, `MarkovStationary.Law`, etc.)
resolving without direct imports; unused-import lint (all eleven
imports used by qualified name).

## Priority 1 and 3 fix

Boundary leg updated. `boundaries_m6` now cites the alternating allocation path from Stage 1280. Status remains PARTIAL.

## Stricter audit fix

Old `capstone_witness` last leg: initial Herfindahl `1 / 2` only.
New last leg: full concentration. Herfindahl after luck is `5 / 9` in each state. Top share is `2 / 3`.
Acceptance legs now spell distinct-state Stage 1279 witness and related Stage 1283 witness.
Boundaries first leg now cites escaping singleton means in `gridKernel` form. It is not refinement.
Boundaries mean leg now cites on-model grid reproduction failure. Scalar solvency duplicate is removed there.
`no_complete_stochastic_claim` now cites zero labour failure, on-model grid failure, and escaping grid means.
One expected solvency leg remains in `boundaries_m6`. A downstream file cites that exact leg.
Status remains PARTIAL. No complete stochastic claim.

## Backfill check

Witness pair check: `capstone_witness` already applies the
headline `stochastic_crra_capstone` by name, so no new
witness was added. The existing NEGATIVE bundles did not
drop a single named hypothesis with validity checked on
the same model. New `hB_necessary_same_model` drops only
the `hB` field of `Assumptions` at `B = -1` for the witness
economies: validity holds at every date, the uniform bound
fails since the cap is `5`, and the bounded-excess
conclusion fails at that bound. Qualified `#print axioms`
on the new theorem; 9 declarations. Status remains
PARTIAL (assembly of PARTIAL stages); no complete
stochastic claim is made.
