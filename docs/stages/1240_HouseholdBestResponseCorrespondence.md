# Stage 1240: HouseholdBestResponseCorrespondence: household demand, portfolio and saving as correspondences

**Status: PARTIAL.** Correspondences with proved properties on
truncated domains only. CRRA demand uniqueness is open (not claimed
in Stage 1178, not claimed here); expenditure and return
endogeneity are deferred to Stages 1242/1244; the price box is
supplied as a Stage 1238 truncation and bound by proof in
`householdDemandBR_on_priceBox`. Integrated in v2.31, compiled in the library; CI compiles the integrated library.
Manifest, lakefile and axiom-log entries follow CI confirmation.

## What is proved

The household side previously had demand functions and optimality
predicates but no set-valued map. This stage builds the four
correspondences Stage 1242 assembles and Stage 1244 solves, with
topology proved directly in one lineage (no maximum-theorem import;
the explicit forms make direct proofs shorter).

- `householdDemandBR` (interior log demand best response),
  `crraDemandBR`, `portfolioBR`, `savingBR`: definitions, each
  with `#print axioms`.
- `householdDemandBR_singleton_continuous`: for `0 < θ < 1` and
  price in `Set.Icc pmin pmax` (`0 < pmin`), the interior best
  response is the singleton Stage 1172 demand, budget-exhausting
  with compute spending `θ * e` (Stage 1172 `demand_derived`,
  uniqueness leg); the selection is continuous in `(p, e)` on
  box × positive expenditure (new proof); aggregated over Stage
  1130 households at expenditure `con i`, every bundle lies in its
  best-response set and aggregate spending/quantity are Stage
  1146's `M t` and `M t / p` with `M t = θ * (1 - α * β) * Yp t`
  (Stage 1172 `aggregate_spending` cited with named section
  arguments).
- `householdDemandBR_on_priceBox` (composition with Stage 1238):
  at one shared truncation `tr` with non-negative stock caps and
  `0 < pmin ≤ pmax` and interior taste, Stage 1238
  `feasible_nonempty_compact_convex`, applied at its concrete
  valid witness parameters (validity discharged, not supplied),
  gives the nonempty, compact, convex stock/share/price
  projection ending in `PriceBox tr`; at every price in that same
  `PriceBox tr` and positive expenditure the household best
  response is the singleton Stage 1172 demand, budget-exhausting
  with compute spending `θ * e`, and the demand selection is
  continuous on `PriceBox tr ×ˢ Set.Ioi 0`. Satisfiable, for
  example `tr = ⟨8, 4, 1 / 2, 2⟩` with `θ = 1 / 2`. Whether the
  box binds at a solution is not claimed.
- `crraDemandBR_membership`: for `σ ≠ 1` the explicit Stage 1178
  demands lie in the CRRA best-response set, exhaust the budget,
  spend share `share σ θ p`; share price-response sign by `σ`
  against 1 (Stage 1178 `compute_share_price_response`); at
  `σ = 1`, share is `θ` and the explicit demand lies in the log
  best-response set (Stage 1178 `log_recovers`). Membership only —
  no singleton claim.
- `portfolioBR_interval`: best response is `{F}`, `{0}` or
  `Set.Icc 0 F` according as `Rc ⋚ Rg` (Stage 1182
  `corner_characterisation`); nonempty, convex, sequential closed
  graph in `(Rg, Rc)` proved directly from the value-difference
  identity `(Rg - Rc) * (y - x)`; interior split optimal iff
  returns equalise: the equation Stage 1242 must solve.
- `savingBR_continuous`: saving share continuous in gross return
  on `R ≥ Rmin > 0` (rpow form, new proof via
  `ContinuousOn.rpow_const`); Euler identification in Stage 1178
  (`euler_crra`) and Stage 1177 (`euler_partial`) forms;
  no-borrowing truncation `max 0 (desiredSaving …)` continuous in
  wealth, wedge non-negative on the constrained region with the
  exact Stage 1183 shortfall identity
  `max 0 (-desiredSaving) = wedge * (W * y / (R * (1 + β)))`.
- NEGATIVE `demandBR_empty_full_taste`: at `θ = 1` the best
  response is empty (Stage 1172 `corner_full_taste`); Stage 1244
  needs `θ < 1` or a corner regime.
- NEGATIVE `household_demand_no_zero_price_extension`: compute
  demand unbounded as `p → 0` at positive taste/expenditure (no
  continuous extension to zero price); bounded by `θ * e / pmin`
  on the box. The price floor is load-bearing.
- NEGATIVE `portfolio_split_unpinned_at_equal_returns`: at
  `Rg = Rc` every split is optimal, distinct splits exhibited;
  funding composition not identified from returns (feeds 1245).
- `demandBR_corner_artefact`: corner `(1, 0)` satisfies Stage 1172
  `HouseholdDemand` at `θ = 1/2`, `p = e = 1`, excluded from the
  interior set by clause, `(1/2, 1/2)` inside it.

## Corrections to design, flagged

1. **Singleton needs the positivity clause.** The design's
   `householdDemandBR` was the unrestricted `HouseholdDemand`
   predicate set, claimed singleton via `demand_derived`. That is
   false as stated: the structure requires `0 < g` but only
   `0 ≤ c`, uniqueness is stated only against strictly positive
   bundles, and `Real.log 0 = 0` gives the corner `(e, 0)` utility
   `(1 - θ) * log e`, which beats the interior optimum at e.g.
   `θ = 1/2`, `p = e = 1` (utility `0` against `log (1/2)`). The
   definition therefore carries an explicit `0 < gc.2` clause
   (design allowed encodings to be fixed at implementation), and
   `demandBR_corner_artefact` exhibits the corner membership that
   forces it. Without the clause the value would be two-point and
   non-convex at those parameters: exactly what Stage 1244 cannot
   use.
2. **`σ = 1` CRRA recovery is membership, not set equality.**
   Stage 1178 utility at `σ = 1` divides by `1 - σ = 0` and is
   identically zero, so `crraDemandBR 1 θ p e` is the whole
   positive budget segment. The theorem states what
   `log_recovers` proves: share `θ`, explicit demands coincide
   with log demand and lie in the log best-response set.
3. **`crraDemandBR` named as a definition** (design listed three
   definitions; the CRRA set needs a name for the membership
   statement), keeping 15 declarations with the Stage 1238
   composition theorem and the backfill pair below:
   4 definitions, 11 theorems.
4. **Price box bound to Stage 1238.** `PriceBox`/`Truncation` are
   imported and the binding is proved in
   `householdDemandBR_on_priceBox`: the headline box
   `Set.Icc tr.pmin tr.pmax` is the price coordinate of the Stage
   1238 feasible projection at the same `tr`, with the singleton,
   budget and continuity conclusions stated on `PriceBox tr`
   itself. Non-binding at a solution remains unclaimed.
5. **Direct topology, no `MaximumTheorem` import** (design
   preference: one lineage per file). Continuity and closed graph
   are proved from the explicit forms.
6. Wedge identity proved directly at scalar level (Stage 1183
   `constraint_wedge` is the aggregate `Finset` form); same
   algebra, cited in doc.

## Supplied / derived

Supplied: taste `θ`, curvature `σ`, patience `β`, expenditure
`e`, returns `Rg`/`Rc`/`R`, funds `F`, price box. Expenditure and
returns are parameters whose endogeneity Stages 1242/1244 close.
Derived: the four correspondences, characterisations, continuity,
closed graph, budget exhaustion, boundary failures.

## Not claimed

Equilibrium or existence; CRRA uniqueness; continuity at `p = 0`
or `θ = 1`; endogenous expenditure/returns; any real-economy
number.

## Risks

Integrated and compiled in the library. Main fix-forward spots:
anonymous-constructor membership in the setOf-defined
correspondences (projection reduction on pair literals);
`ContinuousOn.prodMk` name/form and the `show` unfoldings of
`goodsDemand`/`computeDemand`/`savingShare`/`desiredSaving` into
explicit forms; `ContinuousOn.rpow_const` side-condition shape;
`le_of_tendsto_of_tendsto'` argument order in the closed-graph
proof; `field_simp` closing the unbounded-demand value and the
wedge identity; transcription of the aggregate leg against Stage
1172 `aggregate_spending` (qualified `JointHouseholdSaving.con` /
`Yp`, `ComputationalOwnershipEquilibrium.M`); `simpa using h.2`
for the corner exclusion. Proofs are otherwise direct citations,
`linarith`, and elementary arithmetic; no statement gaps known.

## Backfill witness/NEGATIVE (not compiled)

Check-first found NEGATIVEs but no concrete witness applying a
headline by name, so one pair was added, additions only:
`householdDemandBR_singleton_witness` applies
`householdDemandBR_singleton_continuous` at `θ = 1 / 2`, price
box `Set.Icc 1 2`, `p = e = 1` (singleton, budget exhaustion,
compute spending); `householdDemandBR_full_taste_NEGATIVE` is
the same price/expenditure model dropping the named hypothesis
`hθ1 : θ < 1` (`θ = 1`: best response empty, not the singleton).
Corrected count: 15 declarations (4 definitions, 11 theorems),
15 `#print axioms` lines. Status remains PARTIAL; no label
upgrade. These additions were not compiled in this round; the
CI verdict is still owed.
