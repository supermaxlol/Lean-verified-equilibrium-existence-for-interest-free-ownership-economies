# Stage 1774 - EnvelopeInteriorityTVC

# Envelope, interiority and TVC (Stage 1774)

Roadmap 1770--1781, residual 5 (envelope/Euler growth, Ramsey TVC,
Class B interiority). Integrated in v2.34. Canonical discipline: primitives (technology `α A δ`,
patience `β`, curvature `σ`, utility `u`, Inada behaviour) are
supplied; consumption, marginal utility and gross return are
constrained state coordinates (`Constrained` below), never free
outcome fields. This stage is stated on its own constrained state
because the Stage 1770 canonical tuple is a stage integrated in the v2.34 candidate and is
not imported; identification with that tuple is not claimed.

**Results.** `envelope_euler_finite_optimum`: at an interior date
of a finite-horizon optimum the Euler equation
`u' c_s = β * u' c_{s+1} * R(k_{s+1})` is derived from optimality,
composing Stage 997 `RamseyEuler.euler` in proof -- Euler growth
is an output here, not a hypothesis. `crra_marginal_hasDerivAt`
and `crra_euler_growth`: for CRRA curvature `σ ≠ 1` marginal
utility is `c ^ (-σ)` at interior `c`, and the Euler equation is
equivalent in content to the growth law `(c' / c) ^ σ = β * R`.
`concave_interior_supergradient`: concave utility differentiable
at interior consumption is supported by its derivative on `x ≥ 0`
(the Stage 1680 argument restated, since sibling drafts are not
imported), so the derived `d` coordinate is a supergradient.
`inada_no_supergradient_at_corner`: under the Inada primitive
(marginal utility unbounded near zero) no finite supergradient
exists at zero consumption, so a corner cannot carry the
supergradient leg -- interiority is forced wherever that leg is
used. `tvc_of_bounded`: Ramsey TVC
`β ^ T * d T * k (T + 1) → 0` derived from `|β| < 1` and bounded
`d T * k (T + 1)`, the bounded-holdings route of Stage 1684 in
Ramsey coordinates.

**Built on.** Stage 997 `RamseyEuler.euler` (composed in proof);
Mathlib `ConcaveOn.le_slope_of_hasDerivAt` /
`slope_le_of_hasDerivAt`; Stage 297
`LucasTransversality.crra_supergradient` composed in
`crra_supergradient_interior`.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Primitives `α A δ β σ`, utility `u`, concavity, Inada behaviour | Supplied |
| Finite-horizon plan, feasibility, optimality, interior dates | Supplied hypotheses of the envelope leg |
| State coordinates `c`, `d = deriv u c`, `R = rgross … k` | Constrained by `Constrained`, not free fields |
| Euler equation at interior dates | Derived from optimality (Stage 997) |
| CRRA marginal utility and growth law | Derived |
| Supergradient at interior consumption | Derived |
| Absence of a corner supergradient under Inada | Derived |
| Ramsey TVC | Derived only under bounded `d T * k (T + 1)`; unbounded case is the NEGATIVE |
| Interiority of the infinite-horizon Class B optimum itself | Not claimed; Inada excludes a supergradient-carrying corner, it does not construct the optimum |
| Identification with the Stage 1770 canonical tuple / Stage 1656 tuple | Not claimed; stage integrated in the v2.34 candidate |

**NEGATIVE.** `corner_supergradient_NEGATIVE`: square-root
utility at zero consumption has no finite non-negative
supergradient (Stage 1681 boundary restated), and
`tvc_unbounded_NEGATIVE`: with `β = 1 / 2` and
`d T * k (T + 1) = 2 ^ T` the TVC product is constantly `1`, so
boundedness in `tvc_of_bounded` is load-bearing.

**Non-vacuity.** `witness_concrete`: CRRA `σ = 2`, `c = 1`,
`c' = 2`, `β * R = 4` satisfies the marginal Euler equation and
the growth law `(2 / 1) ^ 2 = 4`, with positive marginal utility.

**Status: PARTIAL.** Envelope Euler growth is derived at interior
dates of a finite optimum, CRRA growth and interior
supergradients are derived, Inada excludes the corner
supergradient, and Ramsey TVC is derived under bounded holdings.
Remaining: interiority/existence for the infinite-horizon joint
tuple, TVC identification at that tuple, and Stage 1770 tuple
identification. Quoting this as unconditional Class B
decentralisation overclaims by those legs.

**Kill criterion.** If Euler growth or TVC has to re-enter as a
hypothesis of the capstone, or interiority needs a supplied
outcome field, this stage stays PARTIAL and the capstone wording
must say so.

**Not claimed.** An envelope theorem for a value function
(differentiability of `V`), supergradients at corners, or that
corners do not arise in any particular optimum.


Fix batch 1667 to 1781: Imports Stage 1770 for witness bridge. Headline identification with canonical tuple OPEN. Label PARTIAL.
## Composition update: Stage 1770 imported

`canonical_tuple_interior_coordinates` states positive capital,
compute capital and claim price, and the dated saving share
equation, at the Stage 1770 tuple, applying
`equilibrium_derived_coordinates`. Identification of the Ramsey
state and Euler leg with that tuple is OPEN: the canonical
tuple has no marginal utility or gross return coordinate and
imposes no Euler equation, and the Ramsey state has no
ownership, price, ballot, retained, floor, ESC, sector or
active-set coordinates. Label remains PARTIAL.

Update stages 1782 to 1784: canonical interior coordinates carry corrected successor leg. Label PARTIAL.
