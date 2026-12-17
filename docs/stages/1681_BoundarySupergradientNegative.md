# Stage 1681 -- BoundarySupergradientNegative

# Boundary supergradient, NEGATIVE (Stage 1681)

Roadmap closure 1667--1696, Milestone 47, Stage 1681:
`BoundarySupergradientNegative`. Integrated in v2.34. Classified BRIDGE by the overlap audit: Stage
1634 already proved the corner and log-boundary failures inside the
CRRA stage; this stage collects the boundary of Stage 1680 in one
place and adds the interior kink, separating three distinct
failures -- no finite supergradient at a corner, the log candidate
failing on the Stage 1119 domain `x ≥ 0`, and non-uniqueness (not
non-existence) at an interior kink.

**Results.** `no_supergradient_at_corner_NEGATIVE`: square-root
utility at zero consumption has no finite supergradient.
`log_candidate_fails_at_zero_NEGATIVE`: the interior log
supergradient `1 / c` (Stage 297 `log_sg`, composed here on
`x > 0`) does not satisfy the Stage 1119 inequality on `x ≥ 0`.
`kink_supergradients_interval`: at the interior kink of
`min x 1` every slope in `[0, 1]` is a supergradient, so interior
non-differentiability costs uniqueness, not existence.

**Built on.** Stage 297 `LucasTransversality.log_sg` composed in
proof; Stage 1119's domain `x ≥ 0` is the domain tested.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Utilities `√x`, `log x`, `min x 1`; points `0`, `1` | Supplied exhibits |
| Non-existence at the corner; log failure at `x = 0` | Derived |
| Supergradient interval at the kink | Derived |
| Supergradients for general concave utility at corners | Not claimed; the exhibit shows they can fail |
| A domain change for Stage 1119 to `x > 0` | Not made; named as the log route's price |

**NEGATIVE.** The two NEGATIVEs above are the stage: interiority
in Stage 1680 and the `x ≥ 0` domain in Stage 1119 are both
load-bearing, for different reasons.

**Non-vacuity.** `witness_concrete`: `1 / 2` is a supergradient of
`min x 1` at the kink `x = 1`, and `log_sg` supports log at
`c = 1` on `x > 0`.

**Status: PROVED (BRIDGE).** The boundary of supergradient
existence is exact: corners can have none, log needs a domain
change, kinks have an interval. Stage 1685 therefore keeps
interiority as a hypothesis, honestly.

**Not claimed.** That corners arise in the Class B optimum, or
that they do not; that is interiority of the optimum, still open.

Strict witness: already present in `witness_concrete`. Strict NEGATIVE: `kink_slope_two_drop_NEGATIVE` drops the slope bound at the same kink.
