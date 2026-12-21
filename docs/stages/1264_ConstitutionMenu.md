# Stage 1264 — ConstitutionMenu

**Label: PARTIAL.** 16 declarations, `#print axioms` on each.
Integrated in v2.31, compiled in the library; CI compiles the integrated library. Manifest,
lakefile and axiom-log entries follow CI confirmation.

## Objective

Collect the object Milestone 3 governance choice maximises over:
for each constitution in a finite menu, held fixed, a Wave A
equilibrium and its discounted payoff value, set-valued because
equilibrium multiplicity (Stage 1245 fibres) persists. Values are
fixed-rule values — voting switched off inside each menu item —
and the header says so.

## Deviation recorded: Stage 1256 not landed

The design sketch applied Stage 1256's designed
`EndogenousEquilibrium` / `endogenous_equilibrium_exists`. Neither
name exists in `formal/` at drafting time (grep-verified), so no
Stage 1256 name is cited. The stage builds on landed Stage 1255
instead: `FixedRuleEquilibrium` is the per-date object (domain
state at the menu item in the singleton-menu invariant domain,
derived selection satisfying `DerivedRegime`), clearing and
literal `DateConsistency` are theorems via
`ctxOf_consistency` / `derived_clearing`, and the value is the
discounted sum of the Stage 1253 payoff channel over `T` dates at
the fixed rule. Existence is conditional on a domain state and
the named Stage 1255 regime conditions, not on a supplied context
path. When Stage 1256 lands, its path equilibrium should restrict
to this object date by date; the value definition is unchanged.

## Definitions

- `singletonMenu menu c r`: constitutions `{c}`, access regimes
  `{r}`, identity agendas, channels inherited; fields own
  line/type.
- `FixedRuleEquilibrium par b menu c r`: state, selection,
  singleton-domain membership, constitution/access identification,
  regime; fields own line/type.
- `equilibriumValue menu β T c eq i`: discounted sum of
  `amendmentPayoff menu eq.s.x c i` over `range T`. Discount one
  allowed (finite horizon, no contraction needed).
- `menuEquilibriumValues par b menu β T c r i`: set of values of
  all fixed-rule equilibria at the item.
- `MenuEquilibrium par b menu β T`: selection `eqOf` per menu
  item, `valueOf`, `value_mem`; fields own line/type. Selection
  is data after existence — different selections are different
  governance games (Stage 1245).

## Theorems

- `singleton_successor_fixed`: Stage 1253 `ruleSuccessor` at a
  singleton menu is constantly the menu item; Stage 1244
  `rule_fixed` as derived special case.
- `menu_constitution_equilibrium_exists`: domain state at
  `(c, r)` plus regime gives a fixed-rule equilibrium with
  literal `DateConsistency` and clearing at unit cost. Domain
  membership transports ambient menu → singleton menu clause by
  clause (only the two membership clauses change).
- `menu_values_nonempty`: value correspondence inhabited wherever
  existence hypotheses hold.
- `value_selection_exists`: choice over the finite menu gives a
  `MenuEquilibrium` selection.
- `equilibrium_value_formula`: value = annuity factor × per-date
  payoff; at discount one, `T` × payoff.
- `menu_value_not_unique` (NEGATIVE): (1) raising the selection's
  issuance rate by one gives a distinct equilibrium at the same
  item — selection not unique; (2) those two have equal value at
  every discount/horizon — landed payoff channels read shares and
  constitution only, so that fibre (and a Stage 1245 dispatch
  fibre transported through these channels) is payoff-irrelevant;
  (3) value multiplicity is conditional: distinct per-date
  payoffs give distinct values at discount one, positive horizon;
  (4) Stage 1253 `median_blocks_clearing` transported — fixed-rule
  value is not governed-equilibrium value once voting is on.
  Design correction flagged: the sketch's unconditional
  two-equilibria-different-values exhibit cannot be transported
  through the landed channels, which do not see dispatch or
  issuance; the conditional form plus the payoff-irrelevance leg
  is the honest statement.
- `menu_regressions`: constant channels ⇒ payoff-equal menu items
  (null case); value set is the Stage 1245 `IdentifiedSet` fibre
  of the value map; Stage 1241 `no_fake_convexity` transported
  (finite selection, no Kakutani over rules).
- `constitution_menu_witness`: non-vacuity (below).

## Non-vacuity witness

Extends the Stage 1255 `consistency_witness` instance to a
two-constitution menu: witness constitution and the same with
`version + 1`, distribution channel `fun k => k.version`, audit
incidence and access value zero. Both items have fixed-rule
equilibria (second at the witness state with constitution field
replaced, all other fields unchanged; domain and regime transport
field by field), both value sets at `T = 2`, `β = 1` inhabited,
values computed and distinct: `2 * version` vs
`2 * (version + 1)` at full ownership (`s.x 0 = 1` from the
simplex). Menu choice is payoff-relevant through the channel;
every existence hypothesis is discharged at a concrete economy.

## Supplied vs derived

Supplied: menu and payoff channels, parameters/bounds, domain
state at the item, Stage 1255 regime conditions, discount and
horizon, selection after existence. Derived: singleton successor
fixed, per-constitution equilibrium with consistency and
clearing, value nonemptiness, selection existence, value formula,
multiplicity boundaries.

## Citations verified

Grep-verified in `formal/`: Stage 1255 `DerivedSelection`,
`DerivedRegime`, `ctxOf`, `ctxOf_consistency`, `derived_clearing`,
`consistency_witness`; Stage 1253 `GovernanceMenu`,
`amendmentPayoff`, `ruleSuccessor`, `median_blocks_clearing`;
Stage 1254 `DomainBounds`, `InvariantStates`; Stage 1245
`IdentifiedSet`; Stage 1241 `no_fake_convexity` (five-component
statement, fifth leg dropped); `GovRanges` inside the domain
definition; `Constitution` / `AccessRegime` field shapes;
`EndogenousState` constructor shape. Binder types annotated;
no section-implicit citation needed a named argument beyond
qualified names (all cited theorems take explicit parameters as
used). No sorry/admit, no variable named with the lambda glyph,
no forbidden mentions.

## Risks for CI

- `set`-introduced menu/constitution/state in the witness:
  projection reduction (`menu.distribution`, `c'.version`,
  `s'.x`, `GovRanges c' r` against the witness ranges) relies on
  defeq through the local definitions; `show` forms are used for
  the payoff computations, but domain/regime transport tuples
  (`hs'`, `hr'`) rely on defeq of `Adequate`, `labourMap`,
  `expenditureAt`, `savingsAt`, `capOf` at the replaced state —
  all read only unchanged fields (`K`, `Kc`, `x`, `ℓ`, budget,
  book, stocks), checked against definitions, not compiled.
- Anonymous-constructor flattening: `InvariantStates` membership
  tuples (15 components, counted against Stage 1254),
  `DerivedRegime` transport in the NEGATIVE (19 fields, counted
  against Stage 1255), `MenuEquilibrium` selection construction.
- `choose` over menu membership hypotheses in
  `value_selection_exists`; `dif_pos` rewriting of the value
  selection.
- `split_ifs <;> rfl` in `singleton_successor_fixed` (identity
  agenda projections).
- `Finset.sum_mul` direction in `equilibrium_value_formula`;
  cast arithmetic in the witness distinctness leg
  (`linarith` then `exact_mod_cast`, `omega`).
- Unused-import lint: all five imports used by qualified name
  (`EndogenousDateConsistency`, `GovernanceFeedbackAndAmendment`,
  `InvariantDomainAndTruncation`,
  `ComputeEquilibriumMultiplicityBoundaries`,
  `ContractGovernanceCorrespondence`).

## Stricter audit fix

`value_selection_exists` no longer uses an exists True form.
The hypothesis is nonempty equilibrium at each menu item.
The conclusion exports constitution and access fields.
It exports the value formula and value membership.
`menu_value_not_unique` is renamed.
The new name is `selection_multiplicity_value_conditional`.
Selection multiplicity is proved. Value multiplicity is not.
Distinct payoffs give distinct values conditionally.
The median leg is removed from this theorem.
It remains Stage 1253 content. Status remains PARTIAL.


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
## Composition update: Stage 1256 imported and used

The deviation section above is superseded. Stage 1256
`EndogenousFiniteHorizonExistence` is now imported, and
`menu_value_from_finite_horizon_existence` applies its
`endogenous_equilibrium_exists` at the singleton menu for one
menu item, under a closed good set there as a named hypothesis.
It gives a path equilibrium at every finite horizon from the
initial state, a `FixedRuleEquilibrium` from the date-zero state
and selection of the horizon-one path, literal `DateConsistency`,
clearing at unit cost, and an inhabited value correspondence.
Whole-domain goodness remains open in Stage 1256, and voting at
the ambient menu is not switched on. Label remains PARTIAL.

## Check-first backfill: witness+NEGATIVE pair

No headline witness+NEGATIVE pair in the stricter form was
present (`constitution_menu_witness` and the NEGATIVE
`selection_multiplicity_value_conditional` existed, but no
witness applying a headline by name with a same-model
hypothesis-dropping NEGATIVE). Added, additions only:
`selection_value_witness` extracts a fixed-rule equilibrium
from `constitution_menu_witness`, applies
`selection_multiplicity_value_conditional` and
`equilibrium_value_formula` by name (distinct selection, equal
values; value at discount one, horizon two is twice the payoff,
and the payoff is the constitution version); and
`selection_value_hT_necessary`, the same witness economy and
menu items with distinct per-date payoffs (version vs
version + 1) at horizon zero, dropping the named hypothesis
`hT : 0 < T` — both values are zero, so distinct payoffs give
no distinct values there. Value multiplicity remains
conditional as stated above; label remains PARTIAL, no
upgrade.
