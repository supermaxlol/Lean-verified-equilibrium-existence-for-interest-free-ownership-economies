# Stage 1331 — InfiniteReproducingEconomy

**Label: PARTIAL.** Milestone 3 primary release target. One
economy joining finite restrictions, the infinite path and the
Stage 1273 stationary limit at the same tuple. Draft, not yet
compiled; CI compiles the integrated library (no local oleans for the
formal modules). Manifest, lakefile and axiom-log entries follow
CI confirmation. integrated in v2.32, committed.

## What was partial, what this closes

Map verdict: partial — Stage 1273 stationary integrated path and
Stage 1276 infinite capstone existed as separate packages, with
witness limits. Gap: one economy, finite restrictions equal the
infinite limit, same tuple, production / investment / household
/ ownership / viability linked.

This stage closes the packaging gap in the regime the base
supports. `InfiniteReproducingEconomy` carries Stage 1276
`InfiniteAssumptions`, the infinite equilibrium on the basin
paths, and a finite equilibrium at every horizon whose state,
selection and price paths are literally the infinite paths.
`ofAssumptions` constructs it from the assumptions alone
(Stage 1276 `basinEquilibrium` + Stage 1271
`infinite_restricts_finite`), so finite-equals-infinite is an
equality of paths, not a coherence hypothesis. Per-date legs,
limit, transversality, ownership limit and viability criterion
are all stated about that one tuple / path / stationary point.

It does not close the underlying existence gaps: stationary
point and basin (with Stage 1274 regularity clauses) remain
supplied inside `InfiniteAssumptions`; deriving basin regularity
is Stage 1330's obligation, carried here as a named interface
hypothesis, not discharged.

## Interface hypotheses (1317 / 1321 / 1330)

Those drafts are not imported; their signatures are not fixed
here. The structure carries three supplied `Prop` fields with
proofs — `canonical1317`, `deterministic1321`,
`convergence1330` — carried as supplied structure fields. The headline concludes them. They are not derived here. Their content is exactly what
the constructor's caller supplies until those stages integrate
and instantiate each field with that stage's statement. The
witness instantiates all three with concrete proved statements
(canonical projection at unit stocks; derived regime + step at
every date; both stocks converging to `1`), so none is vacuous
at the witness economy — but that instantiation is weaker than
the full 1317/1321/1330 statements and is scored as such below.

## Declarations (11)

- `InfiniteReproducingEconomy` — one economy: assumptions,
  infinite object on basin paths, finite objects on infinite
  paths, three interface hypotheses. Each field own line.
- `ofAssumptions` — construction from assumptions + interfaces.
- `finite_restriction_eq_infinite` — finite state/selection/
  price/projection = infinite at every horizon and date;
  horizons agree everywhere; infinite paths are basin paths.
- `same_tuple_legs` — per date, one tuple: domain, derived
  regime, literal `DateConsistency`, clearing at unit cost,
  production + spending share, household portfolio BR +
  required allocation, labour aggregation + fixed point, both
  accumulations, share step + simplex, operator fill = firm
  demand in supply BR.
- `limit_is_stationary_tuple` — componentwise convergence to
  the Stage 1273 tuple; exact replacement both stocks, fixed
  shares, spending share at the tuple.
- `ownership_grant_limit` — grant regime only (constant
  `γ > 0`, `lam < 1`, `par.κ = weightsOf par`): interior
  stationary split = stationary shares, explicit floor.
- `viability_criterion` — Stage 1275 criteria quantified over
  budgets; budget-to-dated-stocks joining not asserted.
- `infinite_reproducing_economy` — headline assembly incl.
  derived TVC, fundamental claim value under pricing
  hypothesis, interfaces passed through.
- `boundaries_negative` — NEGATIVE: unit-cost price pin;
  accumulation ≠ exact replacement (exhibited numbers);
  Stage 1276 `boundaries_m5` legs retained (non-uniformity,
  clearing ≠ convergence two-cycle, full-pro-rata
  concentration). Bubble / shock / viability≠welfare / vote-cap
  legs remain in `boundaries_m5` itself, cited in header.
- `acceptance_tests` — acceptance table in theorem form.
- `infinite_reproducing_witness` — Stage 1256/1273 witness
  economy, unit stocks, labour `1/4`, compute quantity `1`,
  output `4`, constant basin, concrete interfaces, headline
  applies. Ownership regime hypotheses not instantiated
  (zero issuance), as in Stage 1276.

## Acceptance table

| Leg | Status | Source |
|---|---|---|
| Finite restriction = infinite path (state/sel/price/proj, all T, t) | derived | `ofAssumptions`, Stage 1271 restriction |
| Horizons agree at every date | derived | both equal the one path |
| Per-date domain + derived regime | supplied via basin fields | Stage 1274 basin in assumptions |
| Per-date consistency + clearing at unit cost | derived | Stage 1271 `limit_identification` / 1255 |
| Production identity + spending share | derived | `outputAt` def; regime `hspend`, θ>0 |
| Household portfolio BR; alloc = required | regime fields, restated same-tuple | Stage 1255 `DerivedRegime` |
| Labour aggregation + fixed point | regime fields | Stage 1248 form |
| Goods/compute accumulation; share step; simplex | derived from step/domain | Stage 1237 step, 1254 domain |
| Operator fill = demand, supply BR | regime fields | Stage 1250 form |
| Convergence to stationary tuple (all components) | derived from basin clauses | Stage 1274 `integrated_converges` |
| Exact replacement + fixed shares at limit | derived | Stage 1273 `stationary_balances` |
| TVC all types; fundamental claim value | derived / conditional on pricing hyp. | Stage 1272 |
| Ownership interior limit = stationary shares + floor | conditional on grant-regime hyps | Stages 1259, 1276 regime matching |
| Viability iff cumulative; exact reserve | derived, budget-quantified only | Stage 1275 |
| Canonical-state coherence (1317) | **supplied interface hypothesis** | witness: projection at unit stocks only |
| Deterministic same-tuple / KKT binding (1321) | **supplied interface hypothesis** | witness: regime+step only, no KKT |
| Derived-basin convergence (1330) | **supplied interface hypothesis** | witness: stock convergence only |
| Stationary point exists | **supplied** (assumptions field) | witness exhibited, general case open |
| Basin + regularity clauses | **supplied** (assumptions field) | witness constant basin exhibited |
| NEGATIVE boundaries | derived/cited | price pin, numbers, Stage 1276 |
| Non-vacuity witness | proved as far as base allows | 1256/1273 economy; ownership regime excluded |

## Supplied vs derived, honestly

Supplied: parameters/validity, menu, domain bounds + floors,
stationary point, basin with all regularity/gap clauses, the
three interface `Prop`s and their proofs, grant-regime
hypotheses for the ownership leg, pricing hypothesis for
fundamental value, budgets in the viability leg.
Derived: the one-economy packaging, finite=infinite path
equality, same-tuple leg conjunction, limit identification
with the stationary tuple, exact replacement at the limit,
ownership limit identification, TVC legs, boundaries, witness.

## Not claimed

Existence of stationary point/basin at general parameters;
basin regularity from choices (1330); canonical coherence
(1317); household KKT binding (1321); price formation beyond
unit cost; budget joined to dated stocks; whole-domain
successor closure (1324); uniqueness outside grant regime;
governance inside the loop; welfare beyond Stage 1272 scope;
any real-economy number. Release readiness still needs CI
green + axiom audit + manifest sync; this draft alone is not
the 1331 release.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `infinite_reproducing_economy_witness` applies the headline at the concrete economy. Finite restrictions equal the infinite path.

NEGATIVE. `boundaries_negative` is retained at the same economy.

OPEN remainder. OPEN. The witness has one household type. A multi-agent witness is not exhibited.
