# Stage 1770 - CanonicalJointTuple

# Canonical joint tuple (Stage 1770)

Integrated in v2.34. This is the first
stage of the residual-closure plan in `ROADMAP_1770_PLUS.md`,
following `RESIDUAL_FEASIBILITY_AUDIT.md`: define once a canonical
dated joint state, a primitives record, and a joint equilibrium
predicate, so that every later stage (1771--1781) is a theorem
about this one object instead of a bridge joining unidentified
tuples. Kill criterion throughout: if closing a residual needs a
new supplied *outcome* field, it is not closed.

**Field discipline (the point of this stage).** `Primitives`
contains only supplied primitives: patience weights, endowments,
technology, depreciation, institutional rule *parameters*
(issuance mix `lam`, retained share, contestability floor rule),
the `κ` normalisation level, the shock path, entry costs and
sector technology. It contains no saving share, no saving
fractions, no non-labour income, no price, wage, ownership-claim
price, successor share, ballot weight, retained amount, floor
outcome, ESC balance, sector allocation or active set. All of
those are coordinates of `JointState`, constrained -- not
supplied -- by `JointEquilibrium`. The `PrimitiveField` /
`OutcomeField` enumerations and `FIELD_AUDIT_1770.md` record the
audit: 13 primitive fields, 22 outcome fields, each list
exhaustive and duplicate-free, every primitive field classified
supplied and every outcome field classified derived-constrained.
That no outcome field occurs in `Primitives` is a property of the
structure definition itself, checked by inspection against the
enumeration; Lean has no theorem form for "this structure has no
further fields", and none is pretended here.

**What the predicate does and does not do.** `JointEquilibrium`
imposes, at every date, simplex shares, `κ` proportional to
patience at the supplied normalisation level, aggregate saving
share and non-labour income as dated outputs, household budgets,
production, cash-profit split into dividends and retained
earnings at the rule share, goods clearing, ownership-claim
issuance clearing at price `ph`, normalised positive goods
prices, ballot weights equal to ownership shares, the floor
coordinate maintained at the rule level with a contestability
cap on shares, ESC assets equal to capital and ESC balance,
sector allocations summing to capital, and an endogenous active
set by entry cost against claim-price-valued sector technology;
and, between dates, capital accumulation and an ownership
successor mixing the Stage 909 saving step with equalising
issuance at rate `1 - lam`; plus viability (positive capital
forever) and a boundedness transversality condition. It does
**not** yet impose household or firm optimality, Euler equations,
envelope conditions, or existence: deriving `κ`, prices and the
path from optimality is Stages 1771--1774, and until then this
predicate is an accounting/successor/price/ballot/ESC/active-set
constraint system, honestly labelled PARTIAL as economics. In
particular the Stage 1028 ten components are **not** restated
dated on this tuple here; that identification is the obstruction
recorded for 1771--1772, not a claim of this stage.

**Results.** `field_audit`: the field classification counts,
exhaustiveness and duplicate-freedom. `equilibrium_derived_coordinates`:
at any joint equilibrium the dated saving share, non-labour
income, ballot weights, floor, ESC balance and `κ` normalisation
are the constrained outputs stated above, at every date.
`kappa_ratio_derived`: ratios of dated saving fractions equal
ratios of patience weights -- ratios are derived, the level is
the supplied normalisation. `witness_equilibrium`: a one-agent,
one-good, one-sector constant path is a joint equilibrium for
every positive scale, so the predicate is non-vacuous.

**Built on.** Stage 909 `ConstrainedShares.saveStep` (ownership
successor and the scale NEGATIVE). no neighbouring stage is imported;
Stages 1677--1679 (κ scale fibre and normalisation), 1749
(residual list) and 1656 (PARTIAL compute-regime tuple) are the
audit context this definition answers, not dependencies.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Patience, endowments, technology, depreciation, rule parameters (`lam`, retained share, floor rule), `κ` normalisation level, shocks, entry costs, sector technology | Supplied (`Primitives`, 13 fields) |
| Capital, shares, dated `s`/`κ`/`m`, prices, wage, `ph`, retained, floor outcome, ballot, ESC balances, sector allocations, active set, consumption, hours, output, investment, dividends | State coordinates (22 fields), constrained by `JointEquilibrium`; not supplied |
| Ratios of `κ`; ballot = shares; ESC balance; dated `s`/`m` formulas | Derived from the predicate, every date |
| Existence of an equilibrium path for general primitives; optimality/Euler derivation of `κ` and prices; Stage 1028 ten components dated on this tuple | Not claimed; Stages 1771--1774 |
| Uniqueness of the equilibrium path; `κ` level from successor shares | False in general; NEGATIVE below |

**NEGATIVE.** `kappa_level_not_identified_NEGATIVE`: distinct
positive patience profiles `(1, 2)` and `(2, 4)` give the
identical Stage 909 saving step at equal shares, so successor
shares cannot pin the `κ` level -- the normalisation primitive
is load-bearing, permanently. `equilibrium_not_unique_NEGATIVE`:
the same witness primitives admit joint equilibria at two
different capital scales, so no uniqueness claim is available
without further named conditions (Stage 1775).
`predicate_not_vacuous_or_universal`: the predicate has a
witness and also rejects a state whose ballot weights differ
from its shares.

**Non-vacuity.** `witness_concrete`: the scale-one witness path,
with every coordinate computed.

**Status: PARTIAL (definition stage).** The canonical tuple and
its field discipline are defined and audited, the predicate is
non-vacuous and non-universal, and the two NEGATIVE boundaries
are proved at this tuple. Existence for general primitives,
optimality derivation, and identification with the 1028/1038/
1117/1179 paths are not proved and not claimed.


Fix batch 1667 to 1781: StrongJointEquilibrium integrated. Label PARTIAL. Strong existence for general primitives is OPEN.
## Downstream composition update

Stages 1772 to 1779 now import this stage or Stage 1771 where
they previously imported neither, and state the conclusions
that hold at this tuple directly, applying
`equilibrium_derived_coordinates`, `kappa_ratio_derived`,
`equilibrium_not_unique_NEGATIVE` or `witness_equilibrium` as
named in each file. Where a downstream stage carries its own
tuple or base predicates, identification with this tuple
remains OPEN for the exact field or coordinate mismatch stated
in that stage. No statement in this stage changed.

Update stages 1782 to 1784: s_eq is the corrected successor leg. Old form s equals sum kappaS x. New form surviving capital plus sY equals aggregate patience times surviving capital plus div plus retained. Witness s is 1/4. Original leg NEGATIVE. Label PARTIAL.
