# Stage 1330 — EndogenousStationaryConvergence

**Label: PARTIAL.** Milestone 3 (infinite horizon), target 1330.
Not compiled in this backfill pass; no compile verdict is claimed here — CI on the integrated library is the verdict. Manifest,
lakefile and axiom-log entries follow CI confirmation.

## Gap addressed

Stage 1274 proved convergence to the Stage 1273 stationary
projection from a basin whose regularity clauses (reduced-map
monotonicity, diagonal crossing, continuity, common gap contraction
for non-goods components) were supplied as structure fields, and
the limit was the Stage 1273 tuple by construction of the basin.
This stage derives the basin clauses from primitive step equations
where possible and identifies the limit with the stationary tuple,
including the Stage 1186 closed form under the identification
restriction.

## Route

Affine allocation around the stationary stock:
`alloc K = alloc K* + m * (K - K*)` with `alloc K* = st.sel.alloc`.
Stage 1273 `stationary_balances` gives `st.sel.alloc = par.δ * K*`,
so Stage 1274's reduced map is exactly
`K* + (1 - par.δ + m) * (K - K*)`. On the slope region
`0 ≤ 1 - par.δ + m < 1` monotonicity, crossing both ways,
continuity and contraction are computations. Non-goods gap clauses
are derived from exact affine gap steps `v (t+1) - L = c * (v t - L)`
with `|c| ≤ q`, componentwise.

## Declarations (11)

- `reducedMap_affine` — exact affine form of the reduced map.
- `affine_map_clauses` — Stage 1274 `map_mono`/`map_up`/`map_down`/
  `map_cont`/`map_contract` derived on the slope region.
- `gap_of_step` — affine gap step with `|c| ≤ q` yields the gap
  contraction clause.
- `DerivedBasin` — primitive package only: path, selections,
  allocation rule and slope, rate, component coefficients, domain,
  regime, derived steps, reduced following, `alloc_at_star`,
  affine allocation, slope region, positivity, affine component
  steps with coefficient bounds, eventual constancy. No regularity
  or gap-contraction field. Each field own line and type.
- `toBasin` — conversion to Stage 1274 `Basin`; every regularity
  and gap clause derived in the conversion (allocation fixing from
  `stationary_balances`, contraction upgraded slope → `q`).
- `endogenous_stationary_converges` (headline) — componentwise
  convergence of the Stage 1273 projection and derived labour to
  `(st.sStar, st.sel)`, geometric goods rate `q`, allocation along
  the path → `st.sel.alloc = par.δ * st.sStar.K`, stationary stock
  a reduced-map fixed point, uniqueness of any positive convergent
  reduced-path limit (`L = st.sStar.K`).
- `limit_is_stationary_tuple` — under Stage 1273 identification
  restriction (unit derived labour, compute-bill and capital-output
  equations): goods limit is Stage 1184/1186 `Kstar`, stationary
  compute quantity is `Cstar`, Euler equation holds there.
- `limit_is_reproducing_economy_stock` — same limit stated as
  `econ.eq.K` for a Stage 1186 `ReproducingEconomy` whose stock is
  the closed form (the tuple `endogenous_reproduction` constructs;
  its conclusion is the named hypothesis `heconK`, plus `uc`
  identified with unit cost).
- `clearing_not_convergence_retained` (NEGATIVE) — Stage 1185
  two-cycle at `γ = 2 - δc` via Stage 1274, verbatim: dated
  clearing, no convergence.
- `basin_slope_sharp` (NEGATIVE) — slope region sharp at both ends:
  slope `1` gives identity map and a non-convergent constant path;
  slope `-1` gives an exact two-cycle around `K*`, no convergence
  from `K0 ≠ K*`.
- `derived_basin_witness` (non-vacuity) — Stage 1273 stationary
  instance, constant path, `alloc = par.δ`, `m = 0`,
  `q = 1 - par.δ`, zero coefficients; headline convergence and
  allocation limit concluded; reduced iterates at `K = 1` and
  off-stationary `K = 2` computed (`1`, `2 - par.δ`).

## Supplied vs derived

Supplied: Stage 1273 stationary point; derived-clearing path in
Stage 1254 domain under Stage 1255 regime; affine allocation rule
and its value at the stationary stock; affine component steps and
coefficient bounds; slope region; positivity; eventual constancy
of constitution/access. Derived: allocation fixing clause, all
reduced-map regularity, all gap clauses, convergence, rate,
allocation limit, fixed point, limit uniqueness, closed-form limit
identification under the restriction.

## Not claimed

Affine allocation or affine component steps derived from household
or firm choices at general parameters — deriving the allocation
rule from the derived selection is the remaining gap, hence
PARTIAL. Basin = whole domain; compute-quantity/output path
limits; governance convergence beyond eventual constancy; closed-form
identification at derived labour ≠ 1; any number about a real
economy.

## Risks for CI

- `toBasin` let-bound `hfix`/`hclauses` inside the structure
  literal, and definitional unfolding of `(toBasin …).state` /
  `.alloc` when repackaging `integrated_converges`,
  `reducedMap_fix` and `limit_identified` in the headline.
- `gap_of_step` applications given explicit `v`/`L`/`c`/`q` named
  arguments to avoid higher-order unification; beta-defeq of step
  fields against the stated `v`.
- `ring` closing the slope `-1` two-cycle step with `(-1) ^ (t + 1)`.
- Holes inside the two lambdas of `basin_slope_sharp` (slope
  hypothesis in context for each NEGATIVE leg).
- `simp` then `linarith` on witness coefficient bounds
  `|(0 : ℝ)| ≤ 1 - par.δ`; `let D` unfolding in witness conclusions
  (`D.m = 0`, `D.q = 1 - par.δ` by `rfl`, `show` forms for
  `reducedMap par D.alloc`).
- Conjunction indexing for the allocation limit in the witness
  (component 12 of the headline).

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `derived_basin_witness` already applies `endogenous_stationary_converges` at the concrete basin.

NEGATIVE. `clearing_not_convergence_retained` and `basin_slope_sharp` are the negatives.

OPEN remainder. Basin regularity beyond the derived clauses remains supplied.
