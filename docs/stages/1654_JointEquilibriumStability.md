# Stage 1654 — JointEquilibriumStability

# Joint equilibrium stability (Stage 1654)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 44,
Stage 1654: `JointEquilibriumStability`. stage integrated in v2.33; not
integrated into the formal library and integrated in v2.33. Classified
BRIDGE by the overlap audit: stability machinery exists and is
transported to the joint fixed point, not re-proved. The transport
used here is Stage 1330
`EndogenousStationaryConvergence.endogenous_stationary_converges`
(convergence of every component of a derived-basin path to the
Stage 1273 stationary tuple, at geometric rate, with the limit
identified) joined at the same allocation rule to Stage 1330
`basin_slope_sharp` (both endpoints of the slope region fail).
Stage 1016 `IntegratedStability.step_tendsto` / `varying_converge`
(share-path stability in the Stage 1024 economy) and Stage 1185
`ComputeTransitionStability.convergence` (goods/compute/share legs at
separate tuples) are not identified with the Stage 1273 tuple here;
no common state for the three stability results is supplied in the
base, and claiming one would overclaim the bridge. Draft 1594 is a
name only.

**Headline.** `joint_equilibrium_stability` composes, inside its
proof, Stage 1330 `endogenous_stationary_converges` and
`basin_slope_sharp` at one stationary tuple `st`, one derived basin
`D` and one off-stationary stock `K0`: goods and compute capital,
ownership shares, hours, cash, reserves and derived labour converge
to the stationary tuple, goods capital at geometric rate `D.q`, the
allocation converges to the stationary selection's allocation, the
stationary stock is a fixed point of the reduced map, every positive
limit of a reduced path is the stationary stock -- and, in the same
statement, slope `1 - par.δ + D.m = 1` makes the reduced map the
identity with no convergence from `K0`, while slope `-1` gives an
exact two-cycle with no convergence. Stability and its exact basin
boundary are one theorem, so the basin cannot be quoted wider than
the slope region `0 ≤ 1 - par.δ + D.m ≤ D.q < 1` that `D` carries.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par`, menu, domain bounds `b`, stationary tuple `st` | Supplied |
| Derived basin `D`: path, selections, affine allocation rule, slope region, exact affine gap steps with coefficients bounded by `D.q < 1`, eventual constitution/access constancy | Supplied structure (Stage 1330 `DerivedBasin` fields); deriving basin membership from primitives is not proved here |
| Off-stationary stock `K0 ≠ st.sStar.K` for the boundary legs | Supplied hypothesis |
| Convergence of all tuple components, geometric goods rate, allocation limit, reduced-map fixed point, limit identification | Derived (Stage 1330 `endogenous_stationary_converges` in the headline proof) |
| Failure at both slope endpoints: identity map, exact two-cycle | Derived (Stage 1330 `basin_slope_sharp` at `D.alloc`, in the headline proof) |
| Global stability from arbitrary initial states; derivation of the affine gap steps; identification with Stage 1016 share stability or Stage 1185 transition convergence; stability of the Stage 1656 capstone tuple beyond this stationary tuple | Not claimed; global basin remains PARTIAL |

**NEGATIVE.** `clearing_not_stability_NEGATIVE` is Stage 1330
`clearing_not_convergence_retained` (Stage 1185
`clearing_not_stability` transported): at boundary gain the compute
path satisfies its dated stock-flow recursion at every date yet is an
exact two-cycle and does not converge. Dated clearing at the joint
tuple does not imply stability; the slope/basin hypotheses are
load-bearing.

**Non-vacuity.** `witness_concrete` reuses Stage 1330
`derived_basin_witness`: at the Stage 1273 stationary instance the
constant path with constant allocation is a derived basin with rate
`1 - par.δ`, and goods, compute and allocation convergence hold at
concrete coordinates. Off-stationary basin membership is not
witnessed there and remains supplied.

**Status: PARTIAL (BRIDGE).** Local-to-basin stability of the joint
stationary tuple is proved as stated, with sharp slope boundary.
Global stability is not proved: the basin and its affine gap steps
are supplied structure, and no identification with the Stage 1016 or
Stage 1185 stability tuples is claimed.
