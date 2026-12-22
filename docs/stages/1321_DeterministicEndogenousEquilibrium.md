# Stage 1321: DeterministicEndogenousEquilibrium

File: [`formal/DeterministicEndogenousEquilibrium.lean`](../../formal/DeterministicEndogenousEquilibrium.lean) (16 audited declarations, matching 16 `#print axioms` lines; imports `EndogenousFiniteHorizonExistence`, `EndogenousReproducingEconomy`, `FinalCapstone`). Label: **PARTIAL**, aligned with the formal header; not upgraded. The witness/NEGATIVE pair was already present, so no formal change was made in this backfill round; not compiled in this round and no CI verdict in evidence.

**Status: PARTIAL.** Draft only, not compiled; CI compiles the integrated library.
Milestone 1 (1317–1321) closing stage, per
`CLOSURE_1317_1366_MAP.md`: base 1186 assembly, 1255 derived
consistency, 1256 existence, 1290 joint witness; gap was the same
tuple satisfying all legs with no supplied allocations, plus the
settlement = investment leg.

Note on base citation: the funding identity is Stage **1173**
(`FirmComputeInvestmentFunding.Funding` / `funding_identity`), joined
by 1251 (`funding_by_construction`, `invCOf`, `allocRequired`) and
1255 identification. Stage 1248 is the labour fixed point, used in
the labour leg. The draft cites both in their correct roles.

## What is proved (in the draft, pending CI)

- `settlementCash` / `investmentCash` defined from the tuple's own
  derived saving, retained cash and allocation.
- `settlement_eq_investment_of_funding`: settlement cash
  (`ph * invCOf ph funds alloc`) equals investment cash
  (`funds - alloc`), and Stage 1173 `Funding` holds with settlement
  as the compute leg, given the funding identity and `ph ≠ 0`.
- `DeterministicEquilibrium`: wrapper over Stage 1256's
  `EndogenousEquilibrium`. No allocation field, no context field,
  no supplied terminal predicate.
- `same_tuple_legs` (headline): at one date of one tuple, jointly,
  household demand BR, portfolio BR, Stage 1174 `JointClearing`
  (firm leg: `C = computeQty`, firm-optimal demand), Stage 1155
  `ClearsAt`, Stage 1173 `Funding`, settlement = investment with
  funding at settlement, price = unit cost, spending equation
  `θ * expenditure = γ * output` at positive output, ownership
  simplex, labour aggregating stored hours at the Stage 1248
  `labourMap` fixed point, allocation = `allocRequired` (derived,
  not supplied), operator fill summing to firm demand in supply BR,
  clearing of defined `ctxOf`, domain membership, derived regime,
  both accumulation legs and the ownership share successor.
- `deterministic_exists`: every finite horizon from an initial good
  state (closed good set named), scored legs at every date, plus
  the infinite path (regime, literal `DateConsistency`, clearing,
  steps) from 1256.
- `exact_replacement_of_stationary`: stationary date ⇒ allocation =
  `δ * K` and residual compute investment = `outflowRate * Kc`,
  derived from accumulation. Not asserted along a general path.
- `acceptance_tests`: scored rows at every date + terminal domain
  membership + household-binding interface as hypothesis.
- `boundaries_negative` (NEGATIVE): settlement = investment false at
  `ph = 0` (exhibited); accumulation without stationarity does not
  imply exact replacement (exhibited); price is exactly the
  unit-cost pin. Stage 1256 retained boundaries cited as
  `regression1256Boundaries`; 1186 worked example and 1290 joint
  two-holder witness cited as regressions.
- `deterministic_witness`: 1256's explicit stationary economy
  (labour `1/4`, compute qty `1`, output `4`, unit stocks) carries
  the tuple at horizon 1 with date-zero legs. Non-vacuity.

## Interface hypotheses (1317–1320 not imported)

Drafts 1317–1320 do not exist in `~/workspace/drafts/` yet, so no
signatures were guessed. Named interfaces instead:

- **1318 HouseholdOptimalityBinding** → `HouseholdBindingInterface`:
  per-date no-borrowing KKT data (wealth/wedge/complementary
  slackness, 1186's supplied form) bound to this tuple. Hypothesis
  of `acceptance_tests`, never a conclusion. κ-pinning likewise open.
- **1317 CanonicalEconomicState** → state is 1252's
  `EndogenousState`; no second state type introduced. Canonical
  re-routing remains 1317/1362 work.
- **1319 FirmOperatorJointOptimality** → firm/operator legs derived
  in identical-technology slack regime only; heterogeneous
  requirements/input prices not claimed.
- **1320 EndogenousFactorPriceClearing** → price pinned at unit
  cost; genuine price formation beyond the pin not claimed
  (degenerate box, 1247).

## Acceptance table

| Row | Verdict | Where |
|---|---|---|
| Household demand + portfolio BR, same tuple | proved (derived regime) | `same_tuple_legs` |
| Household KKT binding to tuple (1318) | interface hypothesis | `HouseholdBindingInterface` |
| Firm-optimal compute demand | proved | `JointClearing.firm_optimal`, `C = computeQty` |
| Operator dispatch clearing + fill = demand | proved (slack, identical tech) | `ClearsAt`, `hxBR`, `hxsum` |
| Joint goods/labour/compute clearing | proved | Stage 1174 form via 1255/1256 |
| Funding identity, no external term | proved | Stage 1173 `Funding` |
| Settlement = investment leg | proved (`ph ≠ 0`) | `settlement_eq_investment_of_funding` |
| No supplied allocations | proved | `alloc = allocRequired`, context `ctxOf` |
| Ownership simplex + share successor | proved | domain + `stepK` leg |
| Labour aggregation + 1248 fixed point | proved (regime condition) | `hLeq`, `hfix` |
| Capital accumulation, both stocks | proved | `successor_legs` |
| Exact replacement | stationary dates only | `exact_replacement_of_stationary` |
| Price formation | unit-cost pin only (PARTIAL) | `price_eq`, NEGATIVE leg |
| Existence, finite + infinite | proved from named good set | `deterministic_exists` |
| Whole-domain successor closure | open (1324) | good-set remnant, 1256 boundaries |
| Terminal condition | domain membership, not supplied | `eq.terminal` |
| Non-vacuity witness | explicit, 1256 economy | `deterministic_witness` |
| NEGATIVE boundaries | bundled + cited | `boundaries_negative`, regressions |
| Uniqueness (path/splits/dispatch) | not claimed | 1245 multiplicity retained |
| Welfare optimality | not claimed | n/a |

## Not claimed

Price formation beyond unit cost; heterogeneous input-price
formation; existence from arbitrary feasible/domain states;
uniqueness; KKT data derived from this tuple; welfare; stochastic,
governance-feedback or ESC-settlement generality beyond dated
stocks in the state; any number about a real economy.

## Integration notes

- Imports originals only: `EndogenousFiniteHorizonExistence`,
  `EndogenousReproducingEconomy`, `FinalCapstone` (1248/1173/1251/
  1254/1237 arrive transitively and are cited by qualified name).
- Qualified `#print axioms` after every declaration; no admitted
  proofs; no lambda character; structure fields own line/type; named
  arguments at base-theorem applications; binders annotated.
- Risks for CI: definitional unfolding of `ctxOf` projections in
  `hfund'`; `StepWith` component projections in `successor_legs`;
  conjunction obtain-pattern counts in `acceptance_tests` /
  `deterministic_exists` / `deterministic_witness`; domain
  membership 15-component pattern. All are first-compiler checks.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `deterministic_exists_witness` applies `deterministic_exists` by name. It gives every horizon and an infinite path, with labour `1 / 4` and unit stocks; the parameters, menu, bounds and state themselves are existential, inherited from Stage 1256 `equilibrium_witness`, not explicit numeric parameters in this module.

NEGATIVE. `boundaries_negative` covers zero hardware price, non-stationary replacement, and the unit cost pin. The clean named-hypothesis leg is stationarity dropped (`δ = 1 / 2`, `K = 2`, `alloc = 0`: accumulation holds, exact replacement fails); the `ph = 0` settlement leg turns on `invCOf` at zero price and is not counted here as a clean single-hypothesis NEGATIVE. Flag: the interface-hypotheses prose above still describes Stages 1317--1320 as drafts not imported, which is stale as a description of the tree even though this module's import list is unchanged.

OPEN remainder. The witness path is stationary. A non-constant witness path is OPEN.
