# Stage 1281 — ComputeCapitalInvariantLaw

**Label: PARTIAL** (finite grid; continuum capital invariant law on `ℝ`
stays OPEN, as named in Stage 1195).

## What this stage does

Stage 1195 proved stationary aggregates over shock states and left the
capital invariant law on `ℝ` open. This stage is the finite-grid
version, not a restatement: compute capital is restricted to the points
of a finite grid, the transition is induced by the Stage 1190 Markov
replacement policy and the Stage 1188 technology shocks, and the
successor stock is projected back to the grid by an explicit supplied
projection rule. The state is the pair (shock state, grid point).
Rounding error is carried explicitly in every identity.

All claims are tagged stationary-law (Stage 1192 discipline): nothing
here is pathwise or an expectation over a realised history.

## Declarations (17, each with `#print axioms`)

- `CapitalGrid` — grid points, projection rule, non-negative points.
  Structure fields each on their own line with own type.
- `gridKernel` — induced kernel on (shock, grid point) pairs: shock
  component moves by the Stage 1188 kernel, capital successor is the
  projected Stage 1190 policy step.
- `roundingError` — signed `point (project (step)) - step`.
- `gridMean` — stationary-law mean of grid capital.
- `gridKernel_stochastic` — induced kernel is stochastic (Stage 1040
  sense); rows sum to one after projection.
- `grid_stationary_exists` (main) — invariant law on the finite grid
  exists via Stage 1110 `MarkovStationary.exists_stationary` (the
  route Stage 1195 used; no second fixed-point argument), with
  stationary-law mean capital bounded by any bound on grid points.
- `grid_law_moments` — under an invariant law, mean projected
  successor capital equals mean capital, and mean policy investment
  equals mean depreciation requirement minus mean rounding error.
  Mean reproduction holds only up to the rounding term.
- `refinement_boundary` (NEGATIVE) — stationary grid laws alone give
  no refinement limit: singleton grids with escaping points carry
  stationary laws whose mean capital `n` has no finite limit.
  Tightness/Feller control is named as the missing ingredient, not
  supplied or claimed.
- `grid_stationary_not_unique_not_convergent` (NEGATIVE) — two
  absorbing grid points carry invariant laws with mean capital `0`
  and `1`; not an ergodic regime (Stage 1195 boundary transported to
  capital states).
- `grid_mean_reproduction_not_solvency` (NEGATIVE) — mean investment
  equals mean requirement under the uniform law while the bad state
  falls short; Stage 1192/1195 solvency legs transport (expected
  solvency, insolvent mass `1 / 2`, law and pathwise solvency fail).
- `witnessTech`, `witnessPolicy`, `witnessGrid`, `witnessLaw` —
  explicit witness instance (below).
- `witnessLaw_law`, `witnessLaw_stationary` — witness law is a law
  and is invariant for the induced grid kernel.
- `two_state_grid_witness` (non-vacuity witness) — see below.
- `grid_law_not_capital_law` (NEGATIVE) — witness grid law is
  grid-invariant but its continuum pushforward is not invariant under
  the unprojected transition (test function `1_{0}`: mean `1 / 2`
  before, `0` after one unprojected step). Discretisation is a
  modelling choice with consequences.

## Non-vacuity witness

Two shock states, kernel `p = 1 / 4`, `q = 1 / 2` (Stage 1041),
productivity `1`, wear rate `1 / 2`, no retirement/obsolescence,
constant investment `1 / 4`, grid points `{0, 1}`, projection to `0`
below the midpoint and `1` at or above it. Successor stocks are
`1 / 4` (from `0`) and `3 / 4` (from `1`), both projecting back to
their starting point. The joint law `![2 / 3, 1 / 3] × ![1 / 2, 1 / 2]`
is proved to be a law, invariant for the induced grid kernel, with
mean capital `1 / 2`; its shock marginal is the Stage 1047 two-state
stationary law `![q / (p + q), p / (p + q)]` in closed form. Every
hypothesis of `grid_stationary_exists` holds on this instance.

## Supplied vs derived

- Supplied: grid and projection rule, replacement policy, technology
  shock kernel and outflow rates.
- Derived: stochasticity of the induced kernel, existence of an
  invariant grid law, moment identities with rounding error, and the
  boundaries above.

## Built on (citations grep-verified in `formal/`)

Stage 1040 `StochasticEconomy.Stochastic`; Stage 1041
`MarkovShocks.kernel`, `two_state_stochastic`; Stage 1047
`InvariantLaws.Stationary`, `two_state_law`; Stage 1110
`MarkovStationary.Law`, `exists_stationary`; Stage 1188 `TechShock`,
`δcS`, `meanUnder`; Stage 1190 `Policy`, `stepKc`; Stage 1195
`StationaryDistributionComputeGE.StationaryAggregates`,
`ErgodicRegime`, `mean_reproduction_not_solvency` (transported, not
re-proved). Named arguments supplied on section-implicit citations
(`exists_stationary (P := …)`, `two_state_law (p := …) (q := …)`).

Duplication check: Stage 1195 already has stationary aggregates over
shock states — not repeated. New content is the capital-state grid,
the kernel induced from policy and shocks, rounding-error accounting,
and the grid boundaries. No second probability language: Stage 1040
`Stochastic` and Stage 1047 `Stationary` throughout.

## Not claimed

Continuum invariant law on `ℝ`; grid-refinement convergence
(tightness/Feller named, open); uniqueness or convergence without a
supplied ergodicity hypothesis; pathwise reproduction or solvency
from stationary-law mean identities; canonical projection rule or
vanishing rounding error.

## Corrections / deviations from design

- State space is the joint (shock, grid point) pair rather than grid
  points alone, so the shock kernel is retained exactly instead of
  marginalised under a supplied conditional law. The design's
  "capital restricted to a finite grid, transition induced by policy
  + shocks" is otherwise followed.
- Existence route named: Stage 1110 finite-kernel machinery (as
  Stage 1195), not Brouwer via the 1277 interface — one route, as
  designed.
- `refinement_boundary` is proved as an escaping-means exhibit
  (stationarity alone does not imply a refinement limit) rather than
  a bare statement of the open claim.
- 17 declarations vs design's ~10: witness instance split into named
  definitions plus law/stationarity lemmas so the witness and the
  `grid_law_not_capital_law` NEGATIVE share one checked instance.

## Risks

Not compiled locally (no oleans for the import chain in this tree; CI
compiles the integrated library). Main fix-forward spots: `Fintype.sum_prod_type`
calc steps and `Finset.sum_ite_eq'` simp closings in
`gridKernel_stochastic` / `grid_law_moments`; the sum-swap
`simp_rw [Finset.mul_sum, Finset.sum_mul]` + `Finset.sum_comm` step in
`grid_law_moments`; witness stationarity `simp … <;> norm_num`
expansion over `Fin 2 × Fin 2`; anonymous-constructor grid terms in
`refinement_boundary` / `grid_stationary_not_unique_not_convergent`
matching between statement and proof; `not_tendsto_nhds_of_tendsto_atTop`
argument shape; unused-import lint if any import resolves only
transitively (all seven imports are used by qualified name).
Manifest/lakefile/axiom-log entries follow CI confirmation.

## Stricter audit fix

`refinement_boundary` is relabelled. It is escaping singleton means. It is not refinement.
Its kernel is trivial. It is not a `gridKernel`. Name is retained for downstream citations.
New theorem: `escaping_singleton_gridKernel_boundary`. Same escape in `gridKernel` form.
Old `grid_mean_reproduction_not_solvency`: scalar aggregates and scalar solvency citation.
New form: witness grid law and mean moment identity on model. Statewise shortfall is explicit.
Investment at grid point `1` is `1 / 4`. Requirement is `1 / 2`. Successor is `3 / 4`.
Rounding errors are `-1 / 4` and `1 / 4`. Cash solvency is not claimed.
Status remains PARTIAL. Continuum law and refinement limit stay OPEN.

## Backfill check

Witness pair check: `two_state_grid_witness` exhibited an
explicit invariant law but did not apply the headline
`grid_stationary_exists` by name, and no existing NEGATIVE
dropped a single named hypothesis. New
`grid_stationary_exists_witness` applies
`grid_stationary_exists` by name at the witness technology,
policy and grid, with every grid point bounded by `1` and
stationary-law mean capital bounded by `1`. New
`hstat_necessary_same_model` drops only `hstat` of
`grid_law_moments`: same witness technology and policy and
grid points `{0, 1}`, with the supplied projection sending
every successor stock to `0` (on the witness grid itself
both moment identities hold for every law, since projection
returns the starting point). The law concentrated at shock
state `0` and grid point `1` is a law but is not
stationary, and the first moment identity fails, mean
projected successor capital `0` against mean capital `1`. Qualified `#print axioms` on both;
20 declarations. Status remains PARTIAL; the continuum
invariant law and refinement limit stay OPEN.
