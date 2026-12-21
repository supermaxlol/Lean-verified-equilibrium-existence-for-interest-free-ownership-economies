# Stage 1238: Compute feasible state invariant

**Label: PARTIAL.** The truncation and the selection bounds are
supplied; compactness and convexity are proved for the truncated
stock/share/price projection only, and the non-binding argument at a
solution is Stage 1244's.

## Definitions

- `Truncation`: stock caps `Kmax`, `Kcmax` and price box bounds
  `pmin`, `pmax`, each field on its own line. The price floor is
  positive wherever used: explicit demands blow up at price zero
  (Stages 1169/1172), and no demand map is extended to `p = 0` by
  silent convention. Who supplies the truncation is a modelling
  power, named as such.
- `shareSet I`: the share simplex as a set. `shareSet_eq_priceSimplex`
  identifies it with Stage 242's `GEOverlap.priceSimplex` by `rfl` —
  one simplex object for the wave, stated once here.
- `PriceBox tr = Set.Icc tr.pmin tr.pmax`: the truncated price
  domain for Stages 1239/1240.
- `GovRanges`: constitution ballot low rule in `[0, 1]`, ordinary
  and amendment quotas in `(0, 1]`, non-negative vote cap and audit
  budget, access quota in `(0, 1]`.
- `FeasibleStates par tr`: Stage 1237 states with shares on the
  simplex, both stocks in their caps, budget receipts exactly the
  book's settled receipts (the register-free part of Stage 1237
  coherence: the register is a dated object, not state), cumulative
  budget solvency at every date in Stage 1149's cumulative form,
  governance ranges, and positive saving weights.

## Theorems

1. `feasible_nonempty_compact_convex`: under `ParamsValid` and
   truncation bounds, the projection
   `Icc 0 Kmax ×ˢ Icc 0 Kcmax ×ˢ shareSet I ×ˢ PriceBox tr` is
   nonempty, compact and convex (products of `isCompact_Icc`,
   `priceSimplex_compact`, `convex_Icc`, `priceSimplex_convex`);
   every feasible state's projection at every boxed price lies in
   it; the Stage 1186 worked example (`K = 8`, `Kc = 4`) is a
   feasible state at the explicit truncation `⟨8, 4, 1 / 2, 2⟩`
   with `Step s s`. Budget, book and constitution components carry
   no topology claim: Stage 1244's fixed point lives on this
   projection.
2. `feasible_invariant`: a feasible state steps to a feasible
   state at stated selection bounds: issuance rate non-negative,
   goods investment in `[0, δ * Kmax]`, compute investment in
   `[0, outflowRate par * Kcmax]`, governance ranges at the
   successor. Shares stay on the simplex by the many-saver
   `step_simplex` at either rule in the `Step` disjunction
   (supplied `par.lam` or retaken vote, both in `[0, 1]`, never
   conflated); receipts coherence and cumulative solvency persist
   because the budget and book path objects persist. Path forms
   carried alongside in quantified form: Stage 1181
   `share_dynamics`, Stage 1227 `vote_path_simplex`, Stage 1190
   `band_invariant_compute`.
3. `feasible_projection_regressions`: Stage 1184 stationary tuple
   aggregates positive with simplex shares and unit labour
   aggregation; Stage 1175 closed-form aggregates positive with
   `uc * Cstar = γ * Ystar` and `Kstar = kappa * Ystar`; one-date
   split is Stage 1171 `ResourceFeasible`, existing exactly when
   net output is non-negative; zero-compute feasible state sits in
   Stage 1024's `Valid` region.
4. `kernel_inside_feasible`: a feasible state at or above the
   floor maps into Stage 1204's `ViabilityKernel` at its own budget
   net flow with opening cash as reserve; kernel shrinks in the
   horizon (`kernel_monotone`); neither inclusion reverses:
   feasibility alone implies no positive floor (exhibited
   `Kc = 0` feasible state), and the kernel alone implies no cap
   (exhibited kernel state above `Kcmax`).
5. `feasible_not_viable` (NEGATIVE): from any feasible state with
   positive compute stock and stationary shares, the
   zero-compute-investment path is feasible and admissible at every
   date and decays below any stated floor eventually. Stage 1156
   `finite_reserve_negative_upkeep` carried in quantified form.
6. `invariant_not_attracting` (NEGATIVE): the Stage 1185 boundary
   two-cycle at `γ = 2 - δc` (exhibited `δc = 1 / 2`, rest point
   `4`, initial `2`, values in `[0, 6]`) lies in the truncated
   projection at every date, satisfies its dated recursion, and
   does not converge (`clearing_not_stability`,
   `persistent_cycle`).

## Corrections and adaptations to the design

- Stage 1237 is integrated-only, so the module imports
  `DynamicComputeEquilibriumState` as integrated-form; it must land
  before or with 1238. The state type is `DynamicState I P` (1237
  dropped the operator index from the state), not
  `DynamicState I κ J P` as sketched in the design.
- The coherence clause is the register-free part of 1237
  `Coherent` (receipts identity plus stock non-negativity via the
  caps): `Coherent` itself takes a register and a date, which a
  state set cannot carry. Register reconciliation stays a dated
  hypothesis for later stages.
- Cap invariance needs investment bounds not implied by primitives;
  they are named hypotheses (`hinvG`, `hinvC`), as the design
  required. Governance ranges at a successor are likewise a named
  hypothesis: an amendment target is an arbitrary constitution, so
  ranges are not preserved by `Step` alone.
- Stage 1195 `band_tightness` (stationary-mean form) is not
  restated or imported; the pathwise band leg is Stage 1190's.
  Stage 1185 `transition_well_defined` is not restated: its
  simplex leg is Stage 1181's, already carried.
- 12 declarations against the design's 9–11 (`shareSet`,
  `GovRanges` and the simplex equivalence named for reuse by
  1239–1246).

## Citations verified

By grep in `formal/` (and `GEOverlap.lean` at repo root):
1237 integrated (`ComputeEquilibriumParams`, `ParamsValid`, `DynamicState`,
`Selection`, `StepWith`, `Step`, `outflowRate`), `ManySaverInvariant.step_simplex`
(`[Nonempty I]` section instance), `UnequalPatienceComputeGE.share_dynamics`,
`RepeatedComputeIssuanceVoting.vote_path_simplex`/`RepeatedVote`,
`StochasticComputeCapitalPolicy.band_invariant_compute`/`Policy`/`pathKc`
with `ComputeTechnologyMarkovShocks.TechShock`/`δcS`,
`ComputeFirmBudgetPath.Budget` (cumulative solvency form),
`ComputeSystemViability.ViabilityKernel`/`SystemState`/`kernel_monotone`,
`GEOverlap.priceSimplex`/`priceSimplex_convex`/`priceSimplex_compact`/`priceSimplex_nonempty`,
`ComputeTransitionStability.clearing_not_stability`,
`ComputeCapacityCycles.cycleK`/`cycleI`/`persistent_cycle`,
`ComputeProjectViabilityPath.finite_reserve_negative_upkeep`/`Viable`/`netUpkeep`
(section-implicit `Kc I δw δr δo b Clearing q B` determined by the
quantified hypotheses and goal),
`GoodsComputeResourceConstraint.ResourceFeasible`/`resourceCostOf`/`netOutput`/`feasible_iff_net_nonneg`,
`ComputeAugmentedProduction.Y`,
`StationaryPartialDepreciationComputeGE.Wave4Eq`/`stationary_aggregates`/`Kstar`/`Cstar`/`Ystar`/`kappa`,
`VotedOwnership.Simplex`/`votedRule`/`issue`,
`ConstrainedShares.stepK`/`saveStep`,
`RecognisedReceipts.receipts`/`settledDone`/`settledOutage`,
`EscPrimitives.triggered`, `RightsObligations.total`.
Named arguments supplied on section-implicit citations
(`share_dynamics` `γ`/`lam`/`β`/`x0`, `kernel_monotone` `S`,
`priceSimplex_nonempty` `S`, `persistent_cycle` and
`clearing_not_stability` `δ`/`Kstar`/`K0`/`M` resp.
`δc`/`Kcstar`/`Kc0`/`M`).

## Risks

Integrated and compiled in the library.
Main fix-forward spots: `shareSet_eq_priceSimplex` by `rfl`
(definition unfolding of `Simplex` against `priceSimplex`);
anonymous-constructor projection reduction in the worked-example
witness (feasibility clauses, `Step` legs copied from 1237's
embedding proof) and in structure-update states (`{s with Kc := 0}`,
the decaying path); `simp` closing the empty-history receipts
identity and zero-budget cumulative solvency; `σ 0 = s0` by `simp`
(structure eta after `pow_zero`); instance binders inside the
quantified path legs of `feasible_invariant`; transcription of the
Stage 1156 quantified leg (implicit `Clearing`/`B` determined only
by the goal); `gt_mem_nhds` form in the decay leg; transitive name
resolution (`ComputeCapacityCycles`, `ComputeAugmentedProduction`,
`ComputeTechnologyMarkovShocks`, `DisputeFinality`: all reachable
via direct imports, standard in this repo); possible unused-import
lint if any import resolves only transitively (all 14 imports used
by name). Proofs are otherwise direct citations, `linarith`, and
elementary product topology. Manifest, lakefile and axiom-log
entries follow CI confirmation.

## Backfill witness/NEGATIVE (not compiled)

Added `witness_feasible_nonempty_compact_convex_backfill`, applying
`feasible_nonempty_compact_convex` by name at the concrete valid
witness parameters and the explicit truncation with stock caps `8`
and `4` and price box `[1 / 2, 2]`, and
`negative_feasible_projection_without_hp_backfill`, the same
truncation with price ceiling `1 / 4` below the floor `1 / 2`,
dropping the single named hypothesis `hp : tr.pmin ≤ tr.pmax`
(the other named bounds kept) so the truncated projection is
empty. Additions only, no weakening and no label upgrade: label
remains PARTIAL. Corrected declaration count: 14 (12 before this
backfill). Not compiled locally; CI is the verdict.
