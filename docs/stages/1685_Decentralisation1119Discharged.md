# Stage 1685 -- Decentralisation1119Discharged

# Decentralisation 1119 discharged (Stage 1685)

Roadmap closure 1667--1696, Milestone 47, Stage 1685:
`Decentralisation1119Discharged`. Integrated in v2.34. Classified COMPOSE by the overlap audit. Stage
1119 `ConcaveDecentral.planner_is_equilibrium` /
`equilibrium_is_planner` are conditional on a supplied
supergradient sequence; Stage 1634 derived that sequence
only for interior CRRA. This stage derives it for every concave
utility differentiable at interior consumption along the path
(Stage 1680's argument, restated since sibling drafts are not
imported), and composes both Stage 1119 directions at the
constructed sequence `d t = deriv u (cons α A δ k t)`.

**Results.** `decentralisation_derived`: both directions of Stage
1119 with derived, non-negative supergradients, conditional on
Euler growth and transversality for the constructed sequence and
on interiority/differentiability along the path.

**Built on.** Stage 1119 `planner_is_equilibrium` and
`equilibrium_is_planner` composed in proof; Mathlib convex slope
lemmas for the supergradient construction.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Technology, discount, concave `u`, path `k > 0` | Supplied |
| Interior consumption, differentiability at each date, `0 ≤ deriv u (cons …)` | Supplied; interiority load-bearing (Stage 1681) |
| Supergradient sequence `d t = deriv u (cons …)` and support on `x ≥ 0` | Derived here |
| Euler growth and Ramsey transversality for `d` | Supplied (Stage 1684 derives tuple TVC, a different statement) |
| Household optimality and planner optimality, both directions | Derived (Stage 1119 at constructed `d`) |
| Envelope theorem deriving Euler growth from optimality | Not claimed; open |

**NEGATIVE.** `corner_blocks_discharge_NEGATIVE`: at zero
consumption square-root utility has no finite supergradient, so
the interiority hypothesis cannot be dropped from the discharge.

**Non-vacuity.** `witness_concrete`: linear utility has derived
supergradient `1` at consumption `1`; the path hypotheses of the
headline remain supplied data, not witnessed.

**Status: PARTIAL (COMPOSE).** The supergradient leg of Stage 1119
is discharged for general concave interior-differentiable utility,
not only CRRA. Euler growth, transversality, interiority and
utility convergence remain supplied exactly as tabled; quoting
this as unconditional decentralisation overclaims by those legs.

**Not claimed.** Unconditional decentralisation, Class B
interiority, or Euler growth from planner optimality.

Strict witness: `headline_witness` applies the headline at concrete zero-utility, constant-capital data. Strict NEGATIVE: `alternative_value_drop_NEGATIVE` drops the alternative-value convergence hypothesis in the same model.
