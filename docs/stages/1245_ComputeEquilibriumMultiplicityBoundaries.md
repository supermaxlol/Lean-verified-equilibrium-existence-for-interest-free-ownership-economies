# Stage 1245: ComputeEquilibriumMultiplicityBoundaries: aggregates unique, splits free, fibres exact

**Status: PARTIAL.** Exact in-model fibre computation and
identification boundaries at the integrated results. Dependence on
Stage 1244 is OPEN: its current headline
`finite_horizon_equilibrium_of_unsatisfiable_consistency` is
VACUOUS, its consistency hypothesis is unsatisfiable, and finite
horizon equilibrium existence there is OPEN, so it is not imported
and no statement here is about a Stage 1244 equilibrium. No sampling or
statistical identification is claimed: identification here is the
fibre of a named observables map inside the model. Integrated in v2.31 and compiled in the library. Manifest, lakefile and
axiom-log entries are in the integrated library.

## What is proved

The programme has many uniqueness results and many multiplicity
exhibits, but no observables map and no identified set: "not
pinned" was always a pair of exhibits, never a computed fibre.
This stage adds the formalism: `observables` (aggregate
goods-capital, compute-capital and price paths, a supplied list),
`IdentifiedSet` (the fibre of an observables map), and
`ParameterIdentified`: and computes the fibres the base allows.

- `fibre_characterisation`: membership in an identified set is
  exactly sharing the observable, and parameter identification at
  a point is exactly the identified set there being a subsingleton.
- `aggregates_unique_splits_free`: stationary aggregates are
  unique in the full-depreciation form (Stage 1175
  `stationary_unique`) and the partial-depreciation form (Stage
  1184 `stationary_unique_aggregates`); long-run price and total
  capacity agree across equilibria (Stage 1163
  `long_run_aggregate_unique`). Against that, the tied-rent split
  ranges over the whole segment between the two corner allocations
  inside one identified set at aggregate rent observables, every
  point of the segment a tied equilibrium (Stage 1160
  `tied_split_not_pinned`, total pinned by
  `tied_equilibria_characterised`); a tied dispatch swap is a
  distinct feasible dispatch inside one cost fibre (Stage 1154
  `ties_not_pinned`); the active set is not pinned (Stage 1157
  `active_set_not_pinned`); and the boundary ownership split is
  not pinned (many-saver boundary `not_unique`). Stage 1184
  `distribution_leg`, Stage 1163 `long_run_exists_symmetric`,
  Stage 1154 `dispatch_unique_of_distinct_costs`, Stage 1137
  `split_free` and Stage 1160 `TieSet` are cited in prose as the
  surrounding catalogue, not restated.
- `state_price_identified_set`: state prices consistent with
  traded-claim prices are exactly the affine fibre
  `ψ + {η | ∀ j, priceOf η (d j) = 0}`, with positivity imposed by
  intersection (Stage 1197 `state_prices_not_unique_incomplete`
  promoted from inclusion to equality). A spanned claim's price is
  determined by traded prices alone (Stage 1197
  `span_characterisation`). The untraded two-state claim is
  unspanned (Stage 1200 `price_indeterminacy_real`, statement
  form), and its price over positive state prices pricing the
  constant claim at one ranges over exactly `(0, 1)`: the
  exhibited `1/2` and `1/4` are interior points, so the failure is
  priced. The two `Mset` definitions in the incomplete-markets
  modules are distinct objects; neither is used.
- `parameter_identification_boundary`: the expenditure share
  identifies taste `θ` exactly (Stage 1172
  `theta_endogenous_share`); the demand level does not identify
  the joint triple `(θ, p, e)` (scaling fibre exhibited);
  stationary intensity identifies saving share, productivity and
  depreciation separately under strict monotonicity
  (`DomainAtlas.ks_strictMono_s`, `ks_strictMono_A`,
  `ks_strictAnti_delta`) but not jointly (the level set contains
  the scaling curve `(A, s) ↦ (2A, s/2)`); the saving rate
  identifies the return where `CRRAOverlapSaving.srate_injective`
  applies.
- `multiplicity_regressions`: boundary regime (`γ = 0 ∨ lam = 1`)
  with equal saving weights, the fixed ownership set is the whole
  simplex (`ManySaverBoundary.equal_all_fixed`); interior regime,
  the fixed distribution is unique (`ManySaverUnique.unique`).
  Forward value is unique for `β < 1`
  (`ForwardValuation.value_unique`, bounded fixed points) and not
  unique for `β ≥ 1` (`ForwardValuation.beta_ge_one_not_unique`,
  pointwise `Solves` form: the two forms are kept distinct).
  Stationary laws form a mixture segment with affine means (Stage
  1195 `mixture_stationary`), and one kernel can carry two
  stationary laws with aggregate means `0` and `1` and no ergodic
  regime (Stage 1195 `stationary_not_unique_not_convergent`):
  ergodicity is supplied, never derived.
- `multiplicity_not_identification_failure` (NEGATIVE): the
  tied-rent endpoints are distinct equilibria with identical
  aggregate observables, distinguished by split-level observables —
  at the identity map, and at aggregates-plus-split, each
  identified set is a singleton. Multiplicity with rich
  observables is not an identification problem.
- `identification_not_existence` (NEGATIVE): full identification
  with no equilibrium, and equilibrium everywhere with no
  identification, both exhibited. Neither property implies the
  other.

- `log_curvature_saving_rate_not_identified_NEGATIVE` (NEGATIVE):
  dropping `ρ ≠ 0` makes the saving rate equal at distinct returns.
  Return identification fails at log curvature `ρ = 0`.

## Corrections and adaptations to the design

1. **Stage 1244 is not imported here; dependence on it is OPEN.**
   Its current headline
   `finite_horizon_equilibrium_of_unsatisfiable_consistency` is
   VACUOUS: the consistency hypothesis is unsatisfiable and finite
   horizon equilibrium existence there is OPEN. Importing it as a
   dependence would add no usable existence or equilibrium object,
   so `observables`/`IdentifiedSet` remain stated over an abstract
   equilibrium type with a supplied aggregate map, instantiated at
   the integrated aggregate and split results. Binding this
   formalism to a Stage 1244 equilibrium type waits on a repaired,
   non-vacuous Stage 1244; no 1244 conclusion is cited.
2. **Taste share.** The design's "θ is not identified from
   expenditure share alone" is false as stated: the share equals
   `θ` (Stage 1172), so the share identifies taste exactly, and
   "every `s ∈ (0, 1)` rationalises the same share" conflates
   rationalisation with non-identification. The theorem proves
   identification of `θ` from the share, the rationalisation leg,
   and non-identification of the joint triple `(θ, p, e)` from
   the demand level, which is the true fibre statement nearby.
3. **Untraded-claim price range.** The design's "`1/4` to `1/2`
   form" is the pair of exhibits, not the range: over positive
   state prices pricing the constant claim at one, the untraded
   price ranges over exactly `(0, 1)`, proved as a set equality.
4. **Value uniqueness forms.** `value_unique` is about bounded
   fixed points of the Bellman operator; `beta_ge_one_not_unique`
   is about pointwise `Solves` paths. Both are stated in their
   integrated forms and not merged into a single iff.
5. Eleven declarations (three definitions, eight theorems), inside
   the design's 10-12.

## Supplied versus derived

Supplied: the observable list (aggregates only: the choice that
drives every conclusion, proved to matter by the first NEGATIVE),
parameters, the traded claim set, and any ergodic regime.
Derived: the fibre computations, the affine state-price fibre,
the exact untraded-price range, and the parameter-by-parameter
identification boundary.

## Not claimed

Sampling or statistical identification, estimators, that
aggregate observables are the empirically available ones, a new
multiplicity example in the CES/log/overlap families, or any
number about a real economy.

## Risks

Integrated and compiled in the library. Main fix-forward spots:
`obtain` destructuring the `let`-form conclusions of
`tied_split_not_pinned` and `ties_not_pinned`, with the exhibited
update terms then matched against let-bound variables by defeq;
anonymous-constructor flattening in the seven-leg
`aggregates_unique_splits_free` conjunction; the
`Fin.sum_univ_two`/`norm_num` computations in the two-state price
range; `simp [IdentifiedSet]` closing the identity-fibre
extensionality; transitive name resolution
(`GridCapacityInvestment.ShortRun`, `LabourTransition.ks`,
`IncompleteNegishi.pay`, `MarkovStationary.Law`,
`InvariantLaws.Stationary`, `VotedOwnership.Simplex`,
`ConstrainedShares.stepK`: all reachable via direct imports,
standard in this repo); possible unused-import lint if any import
resolves only transitively (all sixteen imports are used by name).
Proofs are otherwise direct citations and elementary arithmetic;
no statement gaps known.

## Backfill witness

Witness added. `parameter_identification_boundary_witness`
applies the saving-rate leg of `parameter_identification_boundary`
by name at `ρ = 1 / 2`, `β = 1`: every positive return is
identified from its saving rate. The same-model NEGATIVE was
already present: `log_curvature_saving_rate_not_identified_NEGATIVE`
drops the named hypothesis `ρ ≠ 0`. Corrected count: twelve
declarations (three definitions, nine theorems), superseding the
eleven recorded above. Status remains PARTIAL; no label upgrade.
Not compiled in this round; CI is the verdict.
