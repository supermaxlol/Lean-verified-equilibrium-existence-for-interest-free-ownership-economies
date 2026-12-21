# Stage 1332: CompactStochasticCapitalState

**Status: PARTIAL.** Not compiled in this backfill pass; no compile verdict is claimed here — CI on the integrated library is the verdict.
Declarations: 29, each with a qualified `#print axioms`.

Milestone 4 (stochastic closure), first target. Stage 1278 put state
prices on a truncated simplex and Stage 1281 put compute capital on a
finite grid, leaving the continuum capital law OPEN with an
escaping-grid NEGATIVE. This stage formulates the missing middle
object: a continuum capital state space that is compact by an imposed
cap, with an exact account of what compactness buys and what it does
not.

## Built on

- Stage 1188 `ComputeTechnologyMarkovShocks.TechShock`, `δcS`.
- Stage 1190 `StochasticComputeCapitalPolicy.Policy`, `stepKc`, `pathKc`.
- Stage 1278 `StochasticFiniteCRRA.StatePriceDomain`,
  `statePriceDomain_geometry`.
- Stage 1281 `ComputeCapitalInvariantLaw.CapitalGrid`, `gridMean`,
  `grid_stationary_exists`, `refinement_boundary`, and the two-state
  witness (`witnessTech`, `witnessPolicy`, `witnessGrid`,
  `two_state_grid_witness`).
- Stage 1110 `MarkovStationary.Law`, Stage 1047
  `InvariantLaws.Stationary`, reached through Stage 1281.

## Results

- `capitalDomain c = [0, c.Kmax]`, `reserveDomain c = [0, c.Rmax]`,
  `stateDomain S c = S × capital × reserve`, and
  `capitalPriceDomain S c qmin` = capped capital × Stage 1278
  truncated state-price simplex.
- Geometry: capital interval compact/convex/nonempty; state space
  compact/nonempty (no convexity across discrete shock states); joint
  capital/price domain compact/convex/nonempty via Stage 1278.
- `stateDomain_sequential`: sequential compactness — every state
  sequence has a subsequence converging inside the domain. This is the
  tightness a fixed cap buys.
- `stateDomain_attains_max` / `stateDomain_attains_min`: continuous
  objectives attain extrema. Attainment only.
- `Invariant` + `InvestmentBounded` +
  `invariant_of_investmentBounded`: the invariant band derived from a
  supplied outflow floor `d ≤ δcS tech s` and supplied investment cap
  `π s K ≤ d * c.Kmax` (surviving stock ≤ `(1-d) * c.Kmax`, investment
  adds ≤ `d * c.Kmax`).
- `path_mem_capitalDomain`, `statePath_mem_stateDomain`: pathwise
  confinement at every date on every shock history.
- Grid embedding: `grid_points_mem`, `gridMean_mem_capitalDomain`,
  `grid_stationary_mean_mem` (Stage 1281 invariant grid law with mean
  capital in the domain), `gridMean_subseq_of_fixed_cap` (fixed-cap
  tightness for grid means).
- Headline `compact_stochastic_capital_state`: all of the above for
  one economy from the named supplied data.

## Supplied vs derived

Supplied: caps `c.Kmax`, `c.Rmax`; technology shocks and replacement
policy; outflow floor `d`; investment cap `π s K ≤ d * c.Kmax`; the
finite grid and its projection rule; state-price floor `qmin`.

Derived: compactness/convexity/nonemptiness of the domains; sequential
compactness; attainment; invariance from the supplied bounds; pathwise
confinement; grid embedding and mean confinement; fixed-cap
subsequential convergence of grid means; the boundaries below.

## NEGATIVE

- `negative_unbounded_not_compact`: `[0, ∞)` is not compact; a cap is
  necessary and cannot be derived from nonnegativity.
- `negative_compact_not_invariant`: for every valid cap some policy
  (constant investment `c.Kmax + 1`) steps out of the domain from zero
  capital. Compactness ≠ invariance; the investment cap is
  load-bearing.
- `negative_cap_choice_matters`: at outflow `1/2`, investment `3/2`,
  one step from unit capital lands at `2` — inside at cap `2`, outside
  at cap `1`. No canonical cap.
- `escaping_grids_boundary`: Stage 1281 `refinement_boundary`
  transported verbatim. Compactness domain-by-domain gives no
  refinement limit; only a fixed cap controls means, and laws still
  need Stage 1333 tightness/Feller control.

## Non-vacuity witness

`compact_state_witness` and `compact_stochastic_capital_state_witness`
(the latter applies the headline `compact_stochastic_capital_state`
by name): Stage 1281 two-state instance (kernel
`p = 1/4`, `q = 1/2`, outflow `1/2`, investment `1/4`, grid `{0,1}`)
at caps `Kmax = Rmax = 1`, `d = 1/2`, `qmin = 1/4`. Every headline
hypothesis holds with numbers; invariance derived; explicit invariant
grid law has mean capital `1/2` in the domain; explicit state
`(0, 1/2, 1/2)` and capital/price pair `(1/2, uniform)` in their
domains.

## Open gap / why PARTIAL

No cap is derived from economic or institutional constraints (the
Stage 1322/1323 domain gap in stochastic form); whether optimal or
equilibrium investment respects the investment cap is unproved; there
is still no invariant law on the continuum domain — existence is the
Stage 1281 finite-grid law, and the grid-to-continuum passage is
Stage 1333's tightness/Feller problem, of which fixed-cap tightness
for means is only the weakest piece.

## Not claimed

A canonical cap; a continuum invariant law or convergence of grid laws
to one; uniqueness/convergence of any law without supplied ergodicity
(Stage 1281 boundary stands); invariance under policies violating the
investment cap; pathwise solvency from mean confinement; any number
about a real economy.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `compact_stochastic_capital_state_witness` applies the headline at the two state witness.

NEGATIVE. `negative_unbounded_not_compact`, `negative_compact_not_invariant`, and `negative_cap_choice_matters` are the negatives.

OPEN remainder. The cap is supplied. No cap is derived from the economy.
