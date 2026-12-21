# Stage 1322: Economically admissible domain

File: [`formal/EconomicallyAdmissibleDomain.lean`](../../formal/EconomicallyAdmissibleDomain.lean) (26 audited declarations, matching 26 `#print axioms` lines; imports `CanonicalEconomicState`, `InvariantDomainAndTruncation`, `EndogenousFiniteHorizonExistence`). Label: **PARTIAL**, aligned with the formal header; not upgraded. The witness/NEGATIVE pair was already present, so no formal change was made in this backfill round; not compiled in this round and no CI verdict in evidence.

**Status: PARTIAL.** Milestone 2 of the closure programme
(1322--1326) opens. Stage 1238 defined feasible states at a
supplied truncation (stock caps, price box); Stage 1254 defined
the invariant domain and read the caps back off its bounds.
Neither separated, in one definition on Stage 1317's canonical
state, genuine economic and institutional constraints from
truncation artefacts. This stage makes that separation, proves
the invariant domain is exactly the admissible domain plus two
caps, and keeps feasible, admissible and viable distinct: no
feasible state is forced to be viable. Not compiled in this backfill round; no CI verdict in evidence for this note alignment.

## The domain

`EconomicallyAdmissibleDomain.Admissible par menu fl s`, on
Stage 1317 `CanonicalEconomicState.State I P J`, is twelve
clauses, each the original landed predicate, imported:

- Stage 1317 `Coherent s` (simplex shares, register reconciled
  to the compute stock, budget receipts = book receipts, opening
  cash/reserve = dated stocks, reserve inside cash, non-negative
  escrow and claims);
- Stage 1254 `Adequate par (projectEndogenous s)` (firm compute
  demand at unit cost does not exceed the compute stock);
- four institutional floors from `Floors` (goods stock, compute
  stock, cash, reserve; each field own line, own type; no upper
  bound field, deliberately);
- governance inside the Stage 1253 menu with Stage 1238
  `GovRanges`;
- cumulative budget solvency at every date (Stage 1149 form);
- positive saving fractions; hours inside the time endowment.

No stock cap, no price box, no claims/cash/escrow bound.
`AdmissibleStates` is the set form; `admissible_iff` is the
clause characterisation; `admissible_mono_floors` is
monotonicity in the floors.

## Separation from truncation

- `admissible_implies_feasible`: admissible implies Stage 1238
  `FeasibleStates` at every truncation whose caps the stocks
  already meet. The truncation is a comparison object only.
- `inDomain_iff_admissible_and_caps`: Stage 1317 `InDomain`
  (Stage 1254 `InvariantStates` plus coherence) with cumulative
  solvency and hours is equivalent to admissibility at
  `floorsOf b` (lower bounds of `DomainBounds`) plus exactly
  `K ≤ Kmax` and `Kc ≤ Kcmax`. The caps are precisely the
  truncation artefacts in the Stage 1254 domain.
- `good_admissible`: every Stage 1256 `GoodStates` state,
  lifted coherently to the canonical state with solvency and
  hours supplied, is admissible at `floorsOf b`. The good set
  sits inside the admissible domain; the converse is successor
  closure (Stage 1324), not claimed.

## Viability, kept distinct

`KernelViable B T s` reads Stage 1204 `ViabilityKernel` on the
canonical state at its own budget net flow and dated reserve --
a reading of the landed kernel, not a new viability definition.
`admissible_kernel_of_cover`: admissible + at/above floor +
reserve covering every cumulative prefix deficit gives kernel
viability (the cover is extra content: solvency bounds the
deficit by opening cash, not by the reserve inside it).
`admissible_kernel_monotone`: horizon monotonicity, citing
Stage 1238 `kernel_inside_feasible`.

## Witness

`witnessState` with `witness_admissible_and_values`: two
household types, one operator type, stocks `1` and `1` against
floors `1 / 2`, adequacy `Cstar = 1 / 4 ≤ 1` at unit cost
(Stage 1254 witness parameters), cash `5`, reserve `2` above
floors `1`, escrow `3 / 2`, shares and hours `1 / 2`, claims
`3 / 2` and `5 / 2`, singleton menu. Inhabited away from its
floors, every hypothesis discharged.

## NEGATIVE

- `admissible_not_viable_decay`: from any admissible state with
  positive compute stock and stationary shares, a feasible,
  stepping path decays below any positive floor eventually
  (Stage 1238 `feasible_not_viable`, cited). Admissible is not
  viable; the viable subset is a proper restriction (bounds
  Stage 1323, successor closure Stage 1324).
- `admissible_not_kernel_above_stock`,
  `witness_not_kernel_viable`: admissible states are not
  kernel-viable above their compute stock at any horizon; the
  witness (stock `1`) is not kernel-viable at floor `2`.
- `admissible_claims_uncapped`: above any cap there are
  admissible states over one projection with claims exceeding
  it (via `admissible_of_claims_nonneg` and Stage 1317
  `coherent_of_claims_nonneg`). Compactness is not supplied by
  the economic constraints; no compactness claimed.

## Built on / supplied / not claimed

Built on Stage 1317 (`State`, `Coherent`, `InDomain`,
projections, `ofEndogenous`, `coherent_of_claims_nonneg`),
Stage 1254 (`DomainBounds`, `Adequate`, `InvariantStates`),
Stage 1238 (`FeasibleStates`, `Truncation`, `GovRanges`,
`feasible_not_viable`, `kernel_inside_feasible`), Stage 1256
(`GoodStates`), Stage 1204 (`ViabilityKernel`, `SystemState`)
-- signatures grep-verified against source, named arguments
supplied for section-implicit parameters. Imports:
`CanonicalEconomicState`, `InvariantDomainAndTruncation`,
`EndogenousFiniteHorizonExistence`.

Supplied: floors, menu, parameters; in `good_admissible`,
coherence of the lift, solvency and hours. Derived: the
caps separation, feasibility at met truncations, the kernel
reading and monotonicity, the NEGATIVEs.

Not claimed / open: successor closure of the admissible domain
(Stage 1324 -- successor adequacy, labour consistency and
regime persistence unproved, as Stages 1254--1256 recorded);
viability bounds from the transition rules (1323); correspondence
regularity (1325); existence from the characterised domain
rather than a supplied good set (1326); compactness, convexity,
nonemptiness at general parameters; floors derived from
primitives; any number about a real economy.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `admissible_implies_feasible_witness` applies `admissible_implies_feasible` by name at the concrete admissible state and truncation caps `⟨2, 2, 0, 2⟩`, with unit goods stock and distinct claims `3 / 2` and `5 / 2`.

NEGATIVE. Four NEGATIVE theorems are present: `admissible_not_viable_decay`, `admissible_not_kernel_above_stock`, `witness_not_kernel_viable` (the same witness state, dropping the named floor-at-or-below-stock / reserve-cover hypothesis: floor `2` above compute stock `1`), and `admissible_claims_uncapped` (no supplied claims cap).

OPEN remainder. Admissibility does not give viability or compactness.
