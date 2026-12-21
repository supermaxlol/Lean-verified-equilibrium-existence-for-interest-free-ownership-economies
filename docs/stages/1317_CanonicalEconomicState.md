# Stage 1317: Canonical economic state

**Status: PARTIAL.** Milestone 1 of the closure programme opens.
The base had the pieces as separate states — Stage 1237
`DynamicState`, Stage 1252 `EndogenousState` with dated stocks,
Stage 1148 `Register`, Stage 1254 `InvariantStates` — with the
register and claims outside any state and coherence a relation
between separate objects. This stage defines the one type all
subsystems share and proves its projections round-trip. Not
compiled in this backfill round; any CI verdict is the parent's
to record.

## The state

`CanonicalEconomicState.State (I P J)` extends Stage 1252
`ESCBookBudgetDynamics.EndogenousState I P J` — hence Stage 1237
`DynamicState` by inheritance: goods capital `K`, compute capital
`Kc`, ownership shares `x`, hours, dated budget, constitution,
access regime, dated book, plus dated stocks (cash, reserve,
receivables, escrow, serviceable slice, event history, dispute
record) — and adds exactly the three fields the base kept
outside, each own line, own type:

- `register : ComputeAssetRegister.Register J` (Stage 1148),
- `claims : I → ℝ`,
- `date : ℕ`, at which register and stocks are read.

Capital, compute capacity, cash, reserves, ownership, claims,
escrow and institutional state are fields of one object. Canonical
accessors `capital`, `computeCapacity`, `cash`, `reserve`,
`escrow`, `ownership`, `institutional` name them from this stage
on; `accessors_eq_fields` proves each is the field it names.
Nothing is restated: inherited fields and cited theorems are the
originals, imported.

## Canonical core definitions note

The accessors above are the canonical names for these quantities
in the closure programme; later stages read them through `State`,
not subsystem-local copies. Two limits, named honestly:

- The consolidation item merged into this stage (canonical
  definitions for the Stages 250–355 copies, copy-equality
  lemmas) is **not** discharged here. Those copies are not
  re-routed and no copy-equality is claimed; that remains Stage
  1362 work.
- Stage 409 `CanonicalState.State` is an earlier, separate
  canonical state. Not imported, not restated, no identification
  with this `State` claimed.

## Coherence, projections, domain, step

- `Coherent`: simplex shares; register valid, `Kreg date = Kc`,
  dated serviceable slice = register slice at `date`; budget
  receipts = book receipts, opening cash/reserve = dated stocks;
  non-negative stocks, reserve inside cash, non-negative escrow
  and claims. Stage 1237 `Coherent` plus the clauses the joined
  state makes statable.
- `projectDynamic`, `projectEndogenous`, `ofEndogenous` with
  `projections_roundtrip`: projecting a lift returns the original
  endogenous/dynamic state; lifting a projection at the state's
  own register, claims and date returns the state; shared fields
  preserved. The canonical state is the endogenous state plus
  exactly register, claims and date.
- `coherent_implies_dynamic_coherent` and
  `coherent_register_book`: Stage 1237
  `register_budget_book_coherence` cited at the projection —
  simplex, claims reconcile to the compute stock, dated cash
  identity on settled book receipts. Nothing re-derived.
- `claims_total`: ownership-weighted totals conserve at a
  coherent state, via `ComputeClaims.claims_conserve` at the
  simplex leg.
- `InDomain`: Stage 1254 `InvariantStates` on the endogenous
  projection plus coherence; `inDomain_projection` and
  `inDomain_ofEndogenous` characterise both directions.
  Coherence of a lift is a hypothesis, not automatic.
- `CanonicalStep`: Stage 1237 `StepWith` on dynamic projections,
  Stage 1252 `stepStocks` on dated stocks, date + 1;
  `canonicalStep_projects` gives each subsystem its landed
  transition unchanged. Register/claims successors unpinned — no
  landed stage derives them jointly with the economic step.

## Witness

`witnessState` (two household types, one operator type) with
`witness_coherent_and_values`: coherent, capital `2`, compute
capacity `3` reconciled by a valid register (installed `4`,
serviceable `3`, dispatched `2`) at date `2`, cash `5`, reserve
`2`, escrow `3 / 2`, shares `1 / 2` each, claims `3 / 2` and
`5 / 2`. Every subsystem field non-degenerate, away from every
boundary.

## NEGATIVE

- `projection_not_injective`: states differing only in claims,
  and states differing only in register, share one endogenous
  projection. Register and claims are genuine extra data.
- `coherence_not_from_projection`: one projection carries the
  coherent witness and an incoherent twin (zero register against
  compute stock `3`); coherence is undecidable from the Stage
  1252 state alone.
- `claims_not_determined_by_ownership`: witness and
  claims-swapped twin both coherent, identical projections and
  shares, claims differ at every type. Claim levels are supplied,
  not derived from shares.
- `canonicalStep_claims_not_pinned`: any canonical step has a
  second canonical step to a different successor differing only
  in claims. Claims dynamics remain supplied; no coherence
  preservation across a step is claimed.

## Built on / supplied / not claimed

Built on Stage 1237 (`DynamicState`, `StepWith`, `Step`,
`Coherent`, `register_budget_book_coherence`), Stage 1252
(`EndogenousState`, `DatedStocks`, `stepStocks`,
`ClearingQuantities`), Stage 1254 (`DomainBounds`,
`InvariantStates`), Stage 1148 (`Register`, `Register.Valid`,
`Register.Kreg`), `ComputeClaims.claims_conserve` — all
grep-verified against source, cited with named arguments where
section-implicit parameters apply.

Remains supplied: register and claims successors in any
transition; identification of the budget/book path objects with
derived objects along a path (Stage 1252 `budgetOf` route, not
joined here); Stages 250–355 copy re-routing with copy-equality
lemmas (Stage 1362); identification with Stage 409's state;
household/firm/price binding (Stages 1318–1320).

Not claimed: coherence preserved by `CanonicalStep`; every
endogenous state lifts coherently (the NEGATIVE shows otherwise);
domain nonempty at general parameters; equilibrium existence; any
number about a real economy.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `claims_total_witness` applies `claims_total` at the concrete coherent state with capital `2` and distinct claims.

NEGATIVE. `coherence_not_from_projection` and `claims_not_determined_by_ownership` are concrete same model negatives.

OPEN remainder. Claims dynamics remain supplied. No coherence preservation across a step is claimed.

## Backfill audit (routine, note only)

Witness/NEGATIVE pair already present, so no formal addition.
Headline applied by name: `claims_total`, in
`claims_total_witness` at `witnessState` and total `4`.
NEGATIVE: `coherence_not_from_projection` (dropping coherence
of the lift — the projection alone does not supply it) and
`claims_not_determined_by_ownership`, both on the witness model.
Count: 33 declarations, each with a qualified `#print axioms`.
Header/note flag: the formal header's Results list names
`witness_coherent_and_values` but not the later
`claims_total_witness`, and its Status paragraph still carries
a compiled-in-the-library claim; this note does not repeat that
claim and no compilation was run in this round. Label remains
PARTIAL in both header and note; no upgrade.
