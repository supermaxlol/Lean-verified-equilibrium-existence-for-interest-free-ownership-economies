# Stage 1652 — JointEquilibriumMultiplicityNegative

# Joint equilibrium multiplicity, NEGATIVE (Stage 1652)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1652:
`JointEquilibriumMultiplicityNegative`. stage integrated in v2.33; not
integrated into the formal library and integrated in v2.33. Classified
BRIDGE by the overlap audit: multiplicity exhibits already exist, and
this file constructs no fresh example. It maps the named regimes
onto one statement, with each leg kept at exactly the strength the
base proves. In particular the audit's Stage 1283 citation is
carried at its proved strength, not its title: the base itself
downgrades `CRRAMultiplicity.multiplicity_exhibit` to two zeros of a
scalar excess-demand function and proves by `walras_gap` that
neither zero is an equilibrium of the stated endowment economy.
Quoting it as equilibrium multiplicity would overclaim, so the
downgrade is inside the headline. Genuine equilibrium multiplicity
is carried by the overlapping-payoff exhibit, whose certificate is
actual global household optimality with exact budgets and clearing.

**Headline.** `joint_multiplicity_negative` composes, inside its
proof, `OwnershipMultiplicity.two_actual_equilibria` (two actual
equilibria of one two-household, two-asset, four-state economy, with
distinct prices and distinct holdings),
`CoordinationLockIn.two_equilibria` (Stage 1305: under a supplied
threshold value function, all-stay and all-leave are both equilibria
and all-leave pays every agent strictly more),
`CRRAMultiplicity.multiplicity_exhibit` with
`CRRAMultiplicity.walras_gap` (two distinct positive scalar zeros,
each with goods excess demand exactly half its price, hence not
equilibria of the stated economy), and
`ComputeEquilibriumMultiplicityBoundaries.fibre_characterisation`
(Stage 1245: the second equilibrium's price vector is outside the
identified set of the first, so the multiplicity is not an
identification artefact). No identification between these regimes
and a Stage 1647--1650 joint tuple is supplied or claimed; they
share no common tuple in the base.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Overlapping-payoff economy data `OwnershipMultiplicity.D`, `endowment`, `initial`, `supply`, and its two price/holding pairs | Supplied concrete exhibit in the base; budgets, clearing and global optimality are proved there, not assumed |
| Coordination values `vA, exitCost, vB`, non-negative exit cost, lone-switcher and full-coordination inequalities | Supplied (Stage 1305 hypotheses); the threshold form of `vB` is a modelling choice in the base |
| Scalar exhibit parameters (curvature `2`, taste `1 / 2`, fixed supply `3 / 2`) | Supplied inside `CRRAMultiplicity.exhibitExcess`; the fixed supply is not the stated households' endowment, which is exactly the Walras gap |
| Two actual equilibria with distinct prices and holdings | Derived (`OwnershipMultiplicity.two_actual_equilibria`) |
| All-stay and all-leave equilibria, all-leave strictly better for every agent | Derived (Stage 1305 `two_equilibria`) |
| Two distinct positive scalar zeros; goods excess at each zero equal to half its price and positive | Derived (Stage 1283 `multiplicity_exhibit`, `walras_gap`) |
| Second price vector outside the first's identified set | Derived (Stage 1245 `fibre_characterisation` at the exhibit prices) |
| Multiplicity of one Stage 1647--1650 joint equilibrium tuple; equilibrium multiplicity in the scalar CRRA exhibit; selection or welfare ranking across regimes; no-equilibrium regimes | Not claimed; the scalar leg is explicitly not equilibria, and no-joint-equilibrium is Stage 1626's question, not this stage's |

**NEGATIVE.** `uniqueness_and_canonical_selection_false_NEGATIVE`:
unconditional market-price uniqueness is false in the
overlapping-payoff class (`OwnershipMultiplicity.
market_price_uniqueness_false`), and the scalar zero predicate does
not canonically select a price (`CRRAMultiplicity.
selection_not_canonical`). Any uniqueness or selection claim for
the joint programme must therefore carry its regime conditions, as
Stage 1651 does.

**Non-vacuity.** `witness_concrete` reuses Stage 1305
`coordination_witness`: three agents, incumbent value `10`,
alternative value `8 + 2 * m`, exit cost `1`, where all-stay and
all-leave are both equilibria with numbers, alongside the distinct
exhibit prices.

**Status: PARTIAL (BRIDGE).** Multiplicity is proved as stated in
each named regime from the base theorems, including the scalar
leg's downgrade. This is not multiplicity of one joint equilibrium
tuple, because the base contains no identification of these regimes
with that tuple, and none is invented here.
