# Stage 1327 — UniformFiniteHorizonBounds

**Status: PARTIAL.** Draft only, not compiled; CI compiles the integrated library. Milestone 3 (1327–1331) opening stage, per
`CLOSURE_1317_1366_MAP.md`: base 1271 finite-to-infinite
coherence, 1280 diagonal (stochastic); gap was uniform bounds
for the canonical deterministic economy with consistent
finite-horizon restrictions.

## Route

Uniformity is read off the packages every canonical date
already inhabits, not from compactness. Stage 1254 domain
membership bounds `K`, `Kc` between `b` floors/ceilings, puts
shares on the simplex (`0 ≤ x i ≤ 1`), floors cash/reserve
with reserve inside cash, keeps escrow non-negative. Stage
1255 regime bounds allocation by `par.δ * b.Kmax` and residual
compute investment by `outflowRate par * b.Kcmax`. Price is
the unit-cost pin. No constant mentions horizon or date, so
`uniformConstant par b` (domain bounds + unit cost + 1) bounds
capital, shares and price uniformly. Cash/reserve/escrow/
retained/labour have floors only in the base: ceilings are
supplied data (`SuppliedCaps`), never derived — hence PARTIAL.

## Declarations (15, qualified `#print axioms` on each)

- `uniformConstant`, `SuppliedCaps` (supplied ceilings, each
  field own line/type).
- `state_uniform_bounds` — domain bounds, derived.
- `selection_uniform_bounds` — regime bounds, derived.
- `uniform_bounds_of_coherent_family` — supplied coherent
  family + limit + projection agreement ⇒ same bounds every
  horizon/date, finite members agree at common dates,
  single-constant bounds. Price leg before horizon, terminal
  date disjunct stated.
- `canonical_uniform_bounds` (headline) — closed good set +
  selection rule + initial good state ⇒ Stage 1271 family and
  limit with uniform bounds and consistent restrictions.
- `truncated_diagonal_limit` — horizon-truncated `K` family
  (floor filling beyond horizon, named) uniformly bounded;
  Stage 1280 `diagonal_subsequence` extraction; limit at each
  fixed date identified with `(inf.state t).K` via eventual
  restriction agreement + uniqueness of limits.
- `supplied_caps_extend` — supplied ceilings extend derived
  bounds; reserve ceiling derived from reserve ≤ cash.
- `per_horizon_bounds_not_uniform` (NEGATIVE) — `a T t = T`
  bounded per horizon, no uniform constant.
- `floor_not_ceiling_negative` (NEGATIVE) — floor clause
  implies no ceiling; cash ceilings cannot come from 1254.
- `boundaries_negative` (NEGATIVE bundle) — 1271
  `zero_filling_not_uniform` retained + both NEGATIVEs above.
- `abstract_supplied_cap_witness` — supplied cap + diagonal
  at constant family `1`, `B = 1`. Abstract only.
- `uniform_bounds_witness` — non-vacuity, below.
- `regression1276Boundaries` — 1276 `boundaries_m5` cited.
- `negative_unbounded_cash_path_no_uniform_bound` (NEGATIVE) —
  cash path `t` bounded on every finite horizon, no single
  uniform bound; abstract cash path, not the concrete witness
  economy, dropping the closed good set / supplied caps.

## Non-vacuity witness

Stage 1256 stationary economy (`Fin 1` types, unit stocks
`K = Kc = 1`, labour `1/4` in base witness) via
`equilibrium_witness`: validity, closed good set, initial
good state, positive floors proved there; selection rule from
1271 `selection_rule_exists`; headline applied, restrictions
agree, `|K| ≤ uniformConstant par b` every horizon/date,
limit price unit cost. Supplied cash ceiling **not**
instantiated at this economy: 1256 does not expose its cash
path, so no numerical cash cap is asserted. Named gap, not
hidden; abstract supplied-cap leg evaluated separately.

## Supplied vs derived

Supplied: parameters/validity, menu, domain bounds + floors,
closed good set, selection rule, initial good state; ceilings
in `SuppliedCaps`/`supplied_caps_extend` hypotheses.
Derived: family, limit, restriction consistency, all capital/
share/price/allocation/investment bounds, reserve ceiling
(from supplied cash ceiling), diagonal subsequence and its
limit identification.

## Built on

1271 `FiniteToInfinite` (coherence, limit, projection,
zero-filling), 1256 `EndogenousFiniteHorizonExistence`
(existence, good set, witness; via 1271 import), 1255 regime,
1254 domain, 1280 `StochasticCRRAInfinite`
(`diagonal_subsequence`), 1276 `InfiniteCapstone`
(`boundaries_m5` regression). Imports are these original
modules only, verified present in `formal/`; 1322–1326 not
imported, domain remains 1254's.

## Not claimed

Whole-state uniform bound incl. cash from domain alone;
uniform-in-date convergence; coherence across rules or for
arbitrary finite equilibria; bounds on excluded components
(budget/book/history/receivables/dispute) or serviceable;
price formation beyond unit cost; welfare; real-economy
numbers. Whole-domain closure remains 1324; budget-to-stock
linkage (possible future cash-ceiling source) remains open
per 1276.

## Risks for CI

- `Finset.single_le_sum` argument shape / `∑` scope in share
  bound; simplex unfolding (`.1`/`.2` on `VotedOwnership.Simplex`).
- Conjunction component indices: `hfin … .2.2.2.2.2.1` in
  diagonal bound; obtain-pattern counts in headline/witness
  (1271 limit 5-tuple, 1256 witness 13 legs).
- `diagonal_subsequence` section implicits supplied as
  `(S := Fin 1) (I := Fin 1) (a := …) (B := …)`; unused
  stochastic types may need different instantiation.
- `StrictMono.tendsto_atTop`, `Filter.tendsto_atTop`
  unfolding, `Filter.Tendsto.congr'` direction,
  `tendsto_nhds_unique` argument order in limit identification.
- `congrArg StateProjection.K` + `simpa [projState]` defeq
  for capital extraction from projection agreement.
- `positivity`/`linarith` on `uniformConstant` abs-sum bounds;
  `exists_nat_gt` cast form in NEGATIVE.
- Unused-variable lint: `sel` in witness obtain, `V`/`hGood`
  threading; price-leg disjunction at terminal date.

## Priority 1 and 3 audit

Label before and after: PARTIAL (formal header and this note agree).
Not compiled in this round; CI compiles the integrated library.

Witness. `uniform_bounds_witness` already applies `canonical_uniform_bounds` at the concrete economy.

NEGATIVE. `negative_unbounded_cash_path_no_uniform_bound` adds a same model cash path negative. Finite horizon bounds do not give a uniform bound.

OPEN remainder. Supplied caps remain supplied. The reserve ceiling is the only derived ceiling.
