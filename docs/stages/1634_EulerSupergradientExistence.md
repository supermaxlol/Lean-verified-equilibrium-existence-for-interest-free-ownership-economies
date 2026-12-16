# Stage 1634 — EulerSupergradientExistence

# Euler supergradient existence (Stage 1634)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 42,
Stage 1634: `EulerSupergradientExistence`. stage integrated in v2.33; not
integrated into the formal library and integrated in v2.33. Classified
COMPOSE by the overlap audit. Stage 1633 is dropped as a duplicate
of the landed transversality results and is not created; accordingly
transversality is not re-derived here and remains an explicit
hypothesis below.

Stage 1119 (`ConcaveDecentral.planner_is_equilibrium` and
`equilibrium_is_planner`) decentralises a planner path for any
concave utility, but only conditional on a supplied supergradient
sequence `d`, its Euler equation and transversality. Existence of
such supergradients for the general Class B optimum is explicitly
open there. This stage discharges the supergradient-existence leg on
the interior smooth subclass where it can be discharged from the
base: CRRA power utility with exponent `p ∈ (0, 1)` at strictly
positive consumption, where Stage 297
`LucasTransversality.power_sg_nonneg` gives the explicit
supergradient `c ^ (p - 1)` on the whole half-line `x ≥ 0` that
Stage 1119 quantifies over. The sequence `d` fed into Stage 1119 is
therefore constructed here, not supplied. What is not discharged is
named in the table: the Euler equation in consumption-growth form,
transversality, interiority of the path and convergence of the
utility sums remain hypotheses, and the general concave case
remains open.

**Headline.** `crra_planner_is_equilibrium_derived` and
`crra_equilibrium_is_planner_derived` compose, inside their proofs,
`crra_supergradient_exists` (from Stage 297
`power_sg_nonneg`) with Stage 1119
`ConcaveDecentral.planner_is_equilibrium` and
`ConcaveDecentral.equilibrium_is_planner` at the constructed
sequence `d t = (cons α A δ k t) ^ (p - 1)`. Both directions of the
Stage 1119 decentralisation therefore hold for CRRA utility with
derived, positive supergradients, conditional on the Euler growth
equation and transversality stated for that constructed sequence.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Technology `α`, `A`, `δ`; discount `β`; CRRA exponent `p ∈ (0, 1)` | Supplied parameters |
| Planner path `k`, positivity `0 < k t` | Supplied |
| Interiority `0 < cons α A δ k t` at every date | Supplied hypothesis; the corner NEGATIVE shows it cannot be dropped |
| Supergradient sequence `d t = (cons α A δ k t) ^ (p - 1)` | Derived: constructed here, positivity and the supergradient inequality on `x ≥ 0` proved from Stage 297 |
| Euler equation `d t = β * Rp α A δ k (t + 1) * d (t + 1)` | Supplied in consumption-growth form for the constructed `d`; not derived from planner optimality (no envelope theorem in the base) |
| Transversality `β ^ T * d T * k (T + 1) → 0` | Supplied for the constructed `d`; Stage 1633 is dropped, so no new derivation is claimed here |
| Household holdings `a'`, planner plan `q`, utility limits `U`, `U'` and their convergence | Supplied, exactly as in Stage 1119 |
| Household optimality `U' ≤ U` and budget identity at path prices; planner optimality `U' ≤ U` | Derived (Stage 1119 at the constructed `d`) |
| Supergradients for general concave or Class B utility; interiority of the Class B optimum; endogenous labour and share dynamics | Not claimed; open exactly as Stage 1119 left them |

**NEGATIVE.** Two boundaries. `no_supergradient_at_corner_NEGATIVE`:
at zero consumption the square-root utility (the `p = 1 / 2` member
up to the factor `2`) has no finite supergradient at all, so the
interiority hypothesis is load-bearing and supergradient existence
cannot be extended to corners by continuity.
`log_candidate_fails_at_zero_NEGATIVE`: the log supergradient
`1 / c`, valid on `x > 0` by Stage 297 `log_sg`, does not satisfy
the Stage 1119 inequality on the stated domain `x ≥ 0` at `c = 1`,
because the `Real.log 0 = 0` convention makes the inequality fail
at `x = 0`. Log utility therefore does not discharge Stage 1119
through this route without a domain change; CRRA power utility
does, which is why the headline is stated for `p ∈ (0, 1)`.

**Non-vacuity.** `witness_concrete` instantiates the derived
supergradient at `p = 1 / 2`, `c = 4`: a positive supergradient
exists there and satisfies the Euler relation at `β = 1 / 2`,
`R = 2` with constant consumption. The planner-path hypotheses of
the headline (Euler growth along a path, transversality, utility
convergence) remain supplied data and are not witnessed here.

**Status: PARTIAL (COMPOSE).** Supergradient existence is proved
and composed into both Stage 1119 directions on the interior CRRA
subclass. This is not an envelope theorem, not supergradient
existence for the general Class B optimum, and not an unconditional
decentralisation: Euler growth, transversality and interiority are
supplied exactly as tabled, and the corner and log-boundary
NEGATIVEs delimit where the construction stops.
