# Stage 1775 - UniquenessMultiplicityDichotomy

# Uniqueness / multiplicity dichotomy (Stage 1775)

Roadmap 1770--1781, residual 6 (joint uniqueness vs multiplicity,
class C: the unconditional claim is false and the NEGATIVE
boundary is the closure). Integrated in v2.34. Canonical discipline: primitives (economy parameters,
validity, `lam`, coordination payoffs, welfare criterion) are
supplied; equilibrium paths, stationary coordinates and ballot /
adoption coordinates are constrained state coordinates of the
named equilibrium predicates, never free outcome fields. Stated
on the base equilibrium predicates because the Stage 1770
canonical tuple is a stage integrated in the v2.34 candidate and is not imported;
identification with that tuple is not claimed.

**Results.** The dichotomy, both sides at full equilibrium level
(not scalar zeros):
`conditional_economic_uniqueness`: at supplied valid primitives
the productive-ownership economy has exactly one infinite-horizon
equilibrium path and, for `lam < 1`, exactly one stationary
equilibrium (Stage 1028 `EndToEnd.uniqueEquilibrium` /
`stationaryUnique` composed in proof), and any two stationary
candidate pairs `(k, L)`, `(k', L')` satisfying the patient-holder
Euler condition and the labour fixed point at the same primitives
coincide (Stage 977 `JointUnique.unique` applied to each).
`multiplicity_two_equilibria_ranked`: in the coordination regime
all-stay and all-leave are both equilibria -- true equilibria of
`CoordinationLockIn.Equilibrium`, not zeros of a scalar excess
function -- all-leave Pareto-dominates all-stay and ranks strictly
higher under the named payoff-sum criterion (Stage 1305
`CoordinationLockIn.two_equilibria` composed in proof).

**Built on.** Stage 1028 `EndToEnd.uniqueEquilibrium`,
`stationaryUnique`, `productive_ownership`; Stage 977
`JointUnique.unique`; Stage 1016
`IntegratedStability.lambda_one_continuum`; Stage 1305
`CoordinationLockIn.two_equilibria`; Stage 1299
`WelfareComparison.no_general_ranking`. All composed in proof;
no equilibrium predicate is redefined.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Economy `e`, validity, `lam < 1` for stationary uniqueness | Supplied primitives / named condition |
| Stationary candidate pairs with Euler + labour equations | Constrained state coordinates satisfying the named equations |
| Uniqueness of economic equilibrium and stationary coordinates | Derived under the named conditions |
| Coordination payoffs `vA exitCost vB`, ranking criterion (Pareto / payoff sum) | Supplied primitives / named criterion |
| Two distinct equilibria, Pareto ranking, sum ranking | Derived |
| Unconditional uniqueness across regimes / institutions | False; NEGATIVE below |
| Criterion-free welfare ranking of regimes | False; NEGATIVE below |
| Identification with the Stage 1770 canonical tuple; uniqueness of its full joint coordinates incl. institutional ones | Not claimed; PARTIAL residual |

**NEGATIVE.** `full_sale_continuum_NEGATIVE`: at `lam = 1` with
equal saving fractions every simplex split is stationary
(Stage 1016), so two distinct splits are two distinct stationary
distributions -- the `lam < 1` condition is load-bearing, not
technical. `no_criterion_free_ranking_NEGATIVE`: Pareto dominance
between regimes runs in both directions on Stage 1299 exhibits,
so multiplicity cannot be ranked without a named criterion.

**Non-vacuity.** `witness_concrete`: the Stage 1028 ten-component
productive-ownership conclusion (including both uniqueness legs)
at valid primitives with `lam < 1`, and the concrete coordination
numbers (three agents, payoffs `10` all-stay against `13`
all-leave, both equilibria).

**Status: PARTIAL.** The dichotomy is proved at base-predicate
level: conditional economic uniqueness, true two-equilibrium
multiplicity with ranking under a named criterion, and NEGATIVE
boundaries where the conditions fail. Remaining: restatement on
the Stage 1770 canonical tuple once it exists (the multiplicity
exhibit must then be two full joint equilibria differing
institutionally, which no base predicate yet states), and any
uniqueness claim for institutional coordinates, which the
NEGATIVEs bound permanently.

**Kill criterion.** A capstone claiming uniqueness without its
conditions, or a multiplicity exhibit that is scalar zeros rather
than equilibria, fails this stage's gate.

**Not claimed.** Unconditional joint uniqueness (proved false in
this class), selection of one equilibrium by the theory, or a
criterion-free welfare ranking.


Fix batch 1667 to 1781: Imports Stage 1770 for witness bridge. Headline identification with canonical tuple OPEN. Label PARTIAL.
## Composition update: Stage 1770 imported

`canonical_tuple_multiplicity` states two distinct joint
equilibria at the Stage 1770 witness primitives, with derived
ballot and saving fraction coordinates at both, applying Stage
1770 `equilibrium_not_unique_NEGATIVE` and
`equilibrium_derived_coordinates`. Conditional uniqueness on
the canonical tuple, and identification of the base uniqueness
predicates with it, remain OPEN: the base predicates lack the
canonical institutional coordinates, and the multiplicity
exhibit differs in capital scale, not institutionally. Label
remains PARTIAL.
