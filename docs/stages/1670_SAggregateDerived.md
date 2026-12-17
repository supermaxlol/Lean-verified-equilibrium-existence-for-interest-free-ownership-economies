# Stage 1670 -- SAggregateDerived

# Aggregate saving share derived (Stage 1670)

Roadmap Closure 1667--1716, Milestone 46, Stage 1670:
`SAggregateDerived`. Integrated in v2.34. Classified COMPOSE by the overlap audit.

Stage 1656 left `par.s` a supplied field; Stage 1106 pinned `s`
only stationary; Stage 1631 joined the aggregate share at
distribution-weighted patience. This stage defines the derived
object once, `derivedS α βi x δ K Y` = Stage 1177 `saveShare` at
aggregate patience `aggPatience βi x` (Stage 1181), as an explicit
function of the distribution `x`, and proves: aggregate patience
lies between the type bounds, each type obeys its own Euler
equation (Stage 1181), next policy wealth is the derived share of
compute-augmented output plus surviving capital (Stage 1177
`saving_share_partial`), the derived share equals `sstar` exactly
at the stationary capital-output ratio exactly where the Euler
equation holds (Stage 1177 `stationary_share`), the Stage 1117
owner path carries the same share with the same characterisation,
the Stage 1106 stationary pin is recovered at aggregate patience,
and at a vertex distribution the derived share is the share at
that type's patience.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Type patience `βi`, distribution `x`, bounds `b ≤ βi i ≤ B` | Supplied; law of `x` is Stage 1674 |
| Technology `A, α, γ, δ`, paths `L, C`, initial wealth positivity | Supplied |
| Owner-path data and stationary tuple | Supplied; identified only through `α, δ`, aggregate patience |
| `derivedS` as function of distribution; bounds on aggregate patience; per-type Euler | Derived (Stage 1181) |
| Next-wealth equation at derived share; `sstar` characterisation | Derived (Stage 1177) |
| Owner-path share and characterisation; stationary pin recovered | Derived (Stages 1117/1106) |
| Vertex values of `derivedS` | Derived (Stage 1181 vertex leg) |
| Distribution-free constant `s`; convergence `s_t → sstar`; aggregate path = representative path | Not claimed; NEGATIVE below, M50 |

**NEGATIVE.** `derivedS_distribution_dependent_NEGATIVE`: under
unequal patience the derived share at the vertex on one type
differs from that at the vertex on the other (whenever the shares
at the two patience values differ, e.g. at unit capital-output
ratio). There is no distribution-free aggregate saving share; a
constant-`s` reading off the stationary state is false in exactly
this way.

**Non-vacuity.** `witness_concrete`: patience `(1/2, 3/4)` at
equal shares, aggregate patience `5/8`, derived share `1/8` at
`α = δ = 1/2`, `K = Y = 1` -- inside the type bounds, different
from both type weights.

**Status: PARTIAL (COMPOSE).** Aggregate `s` is derived as a
function of the current distribution, with the stationary pin as
its Euler special case. It is not a constant of the economy, and
convergence along the joint path is not claimed here.

Strict witness: `headline_witness` applies the headline at concrete one-type data with a concrete stationary tuple. It states the bound and Euler legs. Strict NEGATIVE: `simplex_drop_NEGATIVE` drops the simplex hypothesis and falsifies the upper-bound leg.
