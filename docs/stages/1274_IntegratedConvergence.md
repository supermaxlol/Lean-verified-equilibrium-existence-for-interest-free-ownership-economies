# Stage 1274 — IntegratedConvergence

**Label: PARTIAL.** Convergence to the Stage 1273 stationary
projection from a named basin, with geometric rate and limit
identification. Integrated in v2.31, compiled in the library; CI compiles the integrated library.
Manifest, lakefile and axiom-log entries follow CI confirmation.

## Route

Reduced one-dimensional map, per design preference:
`reducedMap par alloc K = (1 - par.δ) * K + alloc K`. The
two-dimensional log-gap contraction was rejected as headline route
because Stage 1185's goods leg is full-depreciation and cannot be
bound to the Stage 1273 tuple without the reduced-map
identification. Reduced-map monotonicity, diagonal crossing and
continuity are unproved at general parameters in the base; they are
named `Basin` clauses, and the sub-region where they hold is the
basin.

## Declarations (10)

- `reducedMap` — definition above, unfolded in header.
- `gap_tendsto` — gap contraction at rate `q < 1` implies
  convergence with bound `q ^ t * |v 0 - L|` (squeeze).
- `Basin` — structure: path, selections, allocation rule, rate,
  domain membership, per-date regime, derived steps, reduced-map
  following, allocation fixing the stationary stock, monotonicity,
  crossing both ways, continuity, contraction, positivity, gap
  clauses for compute stock / shares / hours / serviceable / cash /
  reserve / derived labour, eventual constancy of constitution and
  access. Each field own line and type.
- `reducedMap_fix` — stationary stock is a fixed point.
- `integrated_converges` (headline) — componentwise convergence of
  the Stage 1273 projection plus derived labour; goods capital via
  Stage 999 `RamseyConverge.converge`, other components via
  `gap_tendsto`, governance via eventual constancy.
- `convergence_rate` — basin geometric bound; decoupled exact rates
  cited (Stage 1185 `goods_log_gap`, Stage 1162 `gap_multiplier`).
- `limit_identified` — convergent reduced path limits at a fixed
  point, hence at the stationary stock under crossing.
- `clearing_not_convergence_integrated` (NEGATIVE) — Stage 1185
  `clearing_not_stability` transported: dated recursion holds,
  two-cycle, no convergence at gain `γ = 2 - δc`.
- `convergence_regressions` — Stage 1131 `converges` (full
  depreciation log leg) and Stage 1185 `stability_region`.
- `convergence_witness` (non-vacuity) — Stage 1273 stationary
  instance, constant path, `alloc = par.δ`, `q = 1 - par.δ`; every
  basin clause verified, first reduced iterate computed
  (`reducedMap par B.alloc 1 = 1`), headline convergence concluded.

## Supplied vs derived

Supplied: Stage 1273 stationary point; derived-clearing path in the
Stage 1254 domain under Stage 1255 regime; allocation rule; basin
regularity clauses. Derived: fixed point, componentwise
convergence, rate bound, limit identification.

## Deviations from design sketch

- Convergence stated componentwise, not as `projState` product
  convergence (design allows componentwise; product form adds no
  content).
- Compute quantity / output convergence not included: continuity
  through the derived selection is not landed. Named in header.
- Stage 1016 `integrated_converge` not restated or imported: it is
  the constant-saving-share pattern in a different economy;
  regressions use Stage 1131 and Stage 1185 legs instead.
- Cash/reserve convergence rests on basin gap clauses, stated
  plainly; no boundedness/drift claim without them.
- Share convergence rests on the basin gap clause; Milestone 2
  regime limits are not joined here.

## Not claimed

Basin = whole domain; reduced-map regularity at general
parameters; compute-quantity/output limits; governance convergence
beyond eventual constancy as a clause; any number about a real
economy.

## Risks for CI

- `let B` unfolding in witness conclusions (`B.q = 1 - par.δ` by
  `rfl`, `show` forms for `reducedMap par B.alloc`).
- `simp` closing constant-path gap clauses.
- `nlinarith` crossing clauses in witness.
- Anonymous-constructor flattening in `Basin` instance (named-field
  form used, lower risk).
- Section-implicit citations supplied by name where needed
  (`goods_log_gap`, `converges`, `stability_region`,
  `clearing_not_stability` with `M`).

## Priority 1 and 3 fix

Nonconstant component witness added. `gap_tendsto_witness` uses the path one plus one half to the date. It proves convergence to one. A nonconstant full basin path remains OPEN. Status remains PARTIAL.

## Stricter audit fix

`convergence_witness_nonconstant` is a full basin witness.
Cash varies and decays to stationary cash.
The allocation rule is nonconstant.
Goods capital stays constant in the witness.
A goods-capital-varying basin path is OPEN.
Status remains PARTIAL.

## Backfill check (witness + NEGATIVE pair)

Pair already present; no formal addition made. Witness
`convergence_witness` applies the headline `integrated_converges`
by name at the Stage 1273 stationary instance, and
`convergence_witness_nonconstant` does the same for a full basin
path nonconstant in cash and allocation rule (superseding the
earlier "nonconstant full basin path remains OPEN" line above;
goods capital is constant in that witness, and a
goods-capital-varying basin path remains OPEN). NEGATIVE
`clearing_not_convergence_integrated` drops the named
basin/stability condition: at boundary gain `γ = 2 - δc` the dated
stock-flow recursion holds every date yet the path does not
converge. Qualified `#print axioms` lines: 12 (supersedes the
declaration count above). Basin = whole domain and reduced-map
regularity at general parameters remain OPEN. Label unchanged:
PARTIAL, no upgrade.
