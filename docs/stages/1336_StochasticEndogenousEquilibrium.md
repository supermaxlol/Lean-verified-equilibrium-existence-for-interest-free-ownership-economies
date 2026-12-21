# Stage 1336: StochasticEndogenousEquilibrium

**Status: PARTIAL.** Integrated in v2.32, compiled in the library; CI compiles the integrated library. Manifest, lakefile and axiom-log entries follow CI
confirmation.

Milestone 4 (stochastic closure), target 1336. Base per the
closure map: Stage 1196, Stage 1200 and Stage 1284 capstone
assemblies. Gap: one stochastic economy joining shocks, clearing,
ownership and reserves; general-equilibrium price multiplicity
at `σ > 1` OPEN after the Stage 1283 downgrade. This stage
builds the one package and the joined conclusion over it, and
states exactly which couplings remain supplied.

## Built on

Stage 1284 `StochasticCapstone` (`Assumptions`,
`stochastic_crra_capstone`, `floor_inessential_of_adequacy`,
`deterministic_regression`, `capstone_witness`); Stage 1278 via
1284 (`Economy`, `Valid`, `aggregateExcessDemand`,
`stochastic_crra_equilibrium_exists`, `degenerate_kernel_regression`,
`witnessEconomy`); Stage 1279 via 1284 (`PathwiseConsistent`,
`ctxOfStochastic`); Stage 1280 via 1284 (`InfiniteEquilibrium`);
Stage 1281 via 1284 (`gridKernel`); Stage 1282
`StochasticOwnershipLimit` (`returnStep`, `luckReturns`,
`luckStart`, `share_map_stochastic_simplex`,
`equal_returns_frozen`, `luck_concentrates`,
`expected_share_frozen`, `floor_blocks_luck`); Stage 1283
`CRRAMultiplicity` (`exhibitExcess`, `goodsExcess`,
`multiplicity_exhibit`, `walras_gap`, `sigma_threshold`,
`selection_not_canonical`, `multiplicity_witness`,
`statePrices`); Stage 1192 `StochasticComputeSolvency`
(`PathwiseSolvent`, `LawSolvent`, `ExpectedSolvent`,
`insolventMass`, `implication_chain`, `budgetOf`,
`reserve_sizing_worst_run`, `expected_solvent_not_pathwise`,
`law_solvent_not_pathwise`); Stage 1196 retained through 1284
(solvency quantifier NEGATIVEs); Stage 1200
`IncompleteMarketsComputeGE` (`price_indeterminacy_real`).
Citations grep-verified in `formal/`; section-implicit
parameters supplied as named arguments at every citation.

## Results

- `JoinedEconomy`: one package — Stage 1284 `Assumptions`
  (dated CRRA economies, kernels, validity, uniform bound,
  canonical parameters, menu, domain bounds, per-state derived
  selection and regimes, grid data) beside a reserve law,
  reserve cash on histories and by state with link,
  state-contingent ownership returns and initial shares, blend
  weight `lam`, reserve floor. Each field own line, own type.
- `nextShares`, `blendedReserve`, `JoinedConclusion`: share map
  at package returns, blend accounting object, joined statement.
- `shocks_and_validity_readback`, `clearing_leg`,
  `infinite_and_grid_leg`: kernel stochasticity, curvature and
  taste ranges, positive floor at every date; date-zero clearing
  with floor regime split, pathwise consistency, derived
  clearing selection in every state; infinite-horizon equilibrium
  with uniform bounds; invariant grid law with mean bound.
- `ownership_next_simplex`, `ownership_equal_returns_frozen`:
  shares stay on the simplex in every state; equal realised
  returns freeze shares.
- `reserve_quantifier_chain`, `reserve_blend_accounting`,
  `reserve_worst_run_sizing`: pathwise → law → expected reserve
  solvency with zero insolvent mass under law solvency; blend
  gap equals `lam` times state-cash surplus over the floor, sign
  preserved; solvency to horizon `T` iff opening reserve covers
  every cumulative prefix deficit on every history.
- `stochastic_endogenous_equilibrium` (headline): the joined
  conclusion from one package, all legs together, adequacy as
  implication antecedent. `floor_inessential_extracted`:
  adequacy at every date gives floor-inessential clearing at
  every date.
- `deterministic_regression`: identity kernel recovers
  evaluation; equal returns freeze ownership; Stage 1284
  deterministic witness stands unchanged.
- `acceptance_tests`: quantified legs in landed form (1278
  existence, 1192 chain, 1282 simplex preservation, 1283 zero
  witness in truncated domain, 1200 span boundary).
- `joined_witness`: non-vacuity (below).

## NEGATIVE

- `negative_zeros_not_equilibria`: two distinct positive scalar
  zeros at `σ = 2`, goods excess demand exactly `p / 2 > 0` at
  each (Walras gap), selection not canonical. Neither zero is an
  equilibrium; GE price multiplicity `σ > 1` OPEN.
- `negative_sigma_threshold`: share rising in price for
  `σ > 1`, invariant at `σ = 1`, excess-demand sign pattern
  `+ - +` at `1 / 16, 1, 16`. Mechanism only, no multiplicity
  or uniqueness theorem.
- `negative_expected_reserve_not_pathwise`: expected solvency
  with insolvent mass `1 / 2`, neither law- nor pathwise-solvent;
  law solvency on a concentrated law with insolvent zero-mass
  history.
- `negative_price_indeterminacy`: traded claim prices unchanged
  by zero-priced perturbations; low-state claim outside the safe
  claim's span. Clearing is not completeness.
- `negative_luck_concentrates`: Herfindahl `1 / 2 → 5 / 9` on
  every realised path, some type at `2 / 3`, expected shares
  frozen, any floor above `1 / 3` violated in every state.

## Supplied vs derived

| Item | Status |
|---|---|
| Dated CRRA economies, kernels, validity (curvature, taste, endowments, cap, floor, utility regularity) | Supplied (1284 `Assumptions`) |
| Uniform-in-date bound `B` | Supplied |
| Canonical parameters, menu, domain bounds, per-state derived selection, per-state domain membership (successor adequacy), regimes | Supplied |
| Grid technology, policy, projection rule | Supplied |
| Reserve law `mu`, cash on histories, state cash, cash link | Supplied (package fields) |
| Ownership returns by state, initial shares, positivity, denominator positivity | Supplied (package fields) |
| Blend weight `lam`, reserve floor | Supplied |
| Price-floor adequacy | Supplied as implication antecedent, never assumed |
| Coupling of reserve cash to dated-economy budgets | **Not derived** — shared index types only |
| Coupling of ownership returns to clearing prices/dividends | **Not derived** — shared index types only |
| Identification of reserve law with grid law or kernel row | **Not derived** |
| Shocks/validity readback, clearing, pathwise consistency, derived selections | Derived (1284 legs, extracted) |
| Infinite-horizon equilibrium bounds, invariant grid law and mean bound | Derived (1284 legs, extracted) |
| Ownership simplex preservation, equal-returns freeze | Derived here from package fields (1282) |
| Reserve quantifier chain, blend accounting, worst-run sizing | Derived here (1192 + elementary accounting) |
| Joined conclusion over one package | Derived here (assembly of the legs) |
| Two scalar zeros, Walras gap, non-canonical selection | Derived (1283, retained as NEGATIVE) |
| Selection among equilibria/zeros | Not canonical; no selection supplied or derived |

## Non-vacuity witness

`joined_witness`: Stage 1284 two-state instance (`σ = 2`,
`θ = 1 / 4`, cap `M = 5`, floor `qmin = 1 / 4`, bound `B = 5`)
extended with uniform reserve law `1 / 2`, constant reserve cash
`1`, constant gross returns `2`, single type holding share `1`,
`lam = 1 / 2`, reserve floor `1`. Every headline hypothesis
discharged at these values; pathwise consistency, joined
conclusion and luck concentration obtained.

## Open gap

One economy in the strong sense: reserve cash, ownership
returns and the reserve law derived from budgets, dividends and
kernels of the dated economies rather than supplied at shared
index types. Also open, retained: GE price multiplicity at
`σ > 1`; continuum capital invariant law (grid law only);
intertemporal budget linkage across dates; adequacy derivation;
stochastic governance joined to clearing.

## Not claimed

Equilibrium price multiplicity or uniqueness at any curvature;
canonical selection; continuum invariant law on `ℝ`; pathwise
reserve solvency from expected or law solvency; insurance of
wage risk by ownership; identification of reserve/ownership
fields with budget, dividend or kernel objects; any number
about a real economy.

## Verification

Grep-clean for forbidden tokens (no placeholder proofs, no
lambda-named variable; blend weight is `lam`). Qualified
`#print axioms` for every declaration (22). Not compiled
locally: the landed modules have no local build artefacts, so
CI compiles the integrated library, as with sibling drafts.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `joined_witness` already applies `stochastic_endogenous_equilibrium` at the two state witness.

NEGATIVE. Five named negatives cover zeros, curvature, reserve expectation, price indeterminacy, and luck concentration.

OPEN remainder. Price multiplicity at curvature above one remains OPEN.

Backfill recheck (2026-12-21): no `Witness1336` module; the pair is
already in `formal/StochasticEndogenousEquilibrium.lean`
(810 lines, 22 declarations, 22 qualified `#print axioms`).
`joined_witness` applies `stochastic_endogenous_equilibrium` by name
to the explicit `JoinedEconomy (Fin 2) (Fin 1) (Fin 1) (Fin 1) Unit
(Fin 2) (Fin 2)` (`B = 5`, `qmin = 1 / 4`, `M = 5`, `σ = 2`,
`θ = 1 / 4`, reserve law `1 / 2`, cash `1`, returns `2`, share `1`,
`lam = 1 / 2`, reserve floor `1`); principal NEGATIVE
`negative_zeros_not_equilibria` drops the clearing/Walras condition —
the two scalar zeros at `σ = 2` leave goods excess `p / 2 > 0`, so
they are not equilibria and GE multiplicity at `σ > 1` stays OPEN.
Five NEGATIVEs in total, as listed above. Label remains PARTIAL,
not upgraded. This recheck was note-only and not compiled locally;
no compile verdict is claimed for this round.
