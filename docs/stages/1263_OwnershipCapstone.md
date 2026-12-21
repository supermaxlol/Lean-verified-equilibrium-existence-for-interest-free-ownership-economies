# Stage 1263 — OwnershipCapstone

Milestone 2 capstone: who owns what in the joined restricted
model, one assembly theorem citing Stages 1257–1262 with every
supplied item listed. Assembly only; no new dynamics, bounds or
limits.

## Label

PARTIAL. Constant-regime legs only (date-varying issuance rate
or rule is Stage 1259's open item, inherited); constitution
supplied, not chosen (Milestone 3); share-path limits are not
infinite-horizon equilibrium (Milestone 5); CRRA existence
under shocks open (Milestone 6); interior floor design costs
open (Milestone 7, Stages 1285–1286).

## Declarations (6)

- `OwnershipAssumptions` — supplied primitive set, fields each
  own line/type: parameters, constitution, validity,
  identification `par.κ = weightsOf par`, positive patience,
  low rule in `[0, 1]`, at least two holders, initial shares
  on the simplex. Identity assignment is the supplied index
  type; population fixed.
- `ownership_capstone` — headline, 13 quantified legs:
  successor simplex + grant floor (1257); equal-patience
  frozen iff (1258); grant uniform convergence (1258);
  unique-maximum concentration (1259); grant interior
  stationary shares (1259); no interior point without floor
  (1259); zero absorbing (1260); grant exit floor (1260);
  levy interior stationary point (1261); levy revenue funds
  per-capita grant (1261); floor top/Herfindahl bounds
  (1262); Herfindahl tends to one (1262); pathwise cap
  decisiveness bounds (1262).
- `acceptance_tests_m2` — one evaluated witness leg per stage
  1257–1262.
- `boundaries_m2` — NEGATIVE bundle, 8 legs, each cited to its
  stage NEGATIVE (see below).
- `witnessAssumptions` + `worked_example_ownership` —
  non-vacuity witness (see below).
- `capstone_regressions` — 1131 distribution-freedom form,
  1181 concentration form, interior stationary limit, 1231
  cap exhibit, 1262 static bounds.

`#print axioms` on every declaration. No sorry/admit.

## Acceptance table (supplied / derived)

| Stage | Leg | Supplied | Derived |
|---|---|---|---|
| 1257 | successor simplex + floor | par, validity, constitution, γi ≥ 0, x0 simplex | successor, floor bound |
| 1258 | frozen iff; grant convergence | equal patience, regime rule values | freezing equivalence, uniform limit |
| 1259 | concentration; grant interior; no-floor | patience order / grant regime | limits, stationary shares, non-interiority |
| 1260 | zero absorbing; grant exit | zero start / grant regime | absorption, positive exit floor |
| 1261 | levy interior; revenue-funded grant | levy rate, weight bounds, value V | stationary point + floor, revenue identity |
| 1262 | floor bounds; herf → 1; cap pathwise | share floor, cap/quota inequality | top/herf bounds, limit, decisiveness bounds |

## NEGATIVE bundle (`boundaries_m2`)

Distribution unidentified under equal patience, no grant
(1258 `indeterminacy_dynamic`); concentration and eventual
decisiveness under unequal patience, no floor (1262
`cap_breaks_joined`); zero absorbing (1260); vote caps do not
bound cash-flow concentration (1262
`cap_bounds_vote_not_shares`); levy rate not voted or optimal,
continuum admissible (1261 `levy_not_voted_not_optimal`);
small levy does not stop concentration (1261
`small_levy_concentration`); no exact Herfindahl recursion
(1262 `no_exact_herf_recursion`); limit not identified from
aggregates (1259 `limit_not_identified_from_aggregates`).
Prose boundaries, not formal legs: identity/Sybil supplied;
population fixed (no entry/death/heir type change);
governance menu primitive (Milestone 3); share-path limits
≠ infinite-horizon equilibrium (Milestone 5); CRRA shocks
open (Milestone 6); floor design costs open (Milestone 7).

## Non-vacuity witness

`witnessAssumptions`: Stage 1257 witness economy — `Fin 2`,
patience `(1/2, 5/6)`, constitution low rule `1/2`, equal
initial shares `![1/2, 1/2]`. Every `OwnershipAssumptions`
field proved at construction (validity and identification
cited from Stage 1257, patience/lo/simplex by `norm_num`).
Capstone applied and legs evaluated: successor `![3/8, 5/8]`
at issuance `1/4`; patient share tends to one at full pro
rata; grant stationary point with floor `1/20`; grant-exit
floor `1/10` at `γi = 1/4`, `lam = 0`. Equal-patience leg at
its own instance from Stage 1258's witness (frozen path
`![3/4, 1/4]`), as the design prescribes — not the same
economy.

## Built on

Stages 1257–1262 only (plus base citations through them).
Imports exactly the six design modules. All cited names
grep-verified in `formal/`; signatures transcribed from
source; named arguments supplied on section-implicit
citations (`levy_interior_limit`, `levy_funds_grant`,
`levy_not_voted_not_optimal`, `small_levy_concentration`,
`floor_bounds_top`, `cap_holds_pathwise_joined`,
`bounds_regressions`).

## Not claimed

Unique ownership distribution in general; caps decentralising
cash-flow ownership; any levy rate optimal or voted; welfare
rankings of limit distributions; date-varying-regime limits.

## Risks

Compiled in CI full build. Historical fix-forward spots were:
defeq of `witnessAssumptions` projections against Stage
1257/1258 witness terms in `worked_example_ownership`
(`exact hsuccval`, `norm_num [witnessAssumptions]` on
`x0 1` positivity and patience order); conjunction component
indices in capstone leg extraction (counted against the
13-leg statement); `norm_num` evaluation of card/floor
arithmetic in grant-interior and grant-exit legs (Stage 1259
witness precedent); `[Nonempty I]` section variable inclusion
for Stage 1260/1261 citations; unused-import lint if any of
the six imports resolves only transitively (all used by
qualified name). Manifest, lakefile and axiom-log entries are integrated.

## Stricter audit fix

`capstone_lam_one_no_grant` sets the rule to one. No interior stationary vector exists at the worked economy. A zero share stays zero. Status remains PARTIAL.

Check-first backfill: witness+NEGATIVE pair already present (`worked_example_ownership` applying `ownership_capstone` by name at `witnessAssumptions`; `capstone_lam_one_no_grant` dropping `lam < 1` in the same worked economy). No formal change this round; label remains PARTIAL, no upgrade.
