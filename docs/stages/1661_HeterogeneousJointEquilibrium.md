# Stage 1661 — HeterogeneousJointEquilibrium

# Heterogeneous joint equilibrium (Stage 1661)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 45,
Stage 1661: `HeterogeneousJointEquilibrium`. stage integrated in v2.33; not
integrated into the formal library and integrated in v2.33. Classified
COMPOSE by the overlap audit: the separate heterogeneity layers exist
-- heterogeneous issuance/owners (Stage 356), heterogeneous firm
technology (Stage 1368), heterogeneous household welfare (Stage
1353), heterogeneous patience transported in Stage 1635
(`heterogeneous_patience_household_bridge`, a draft, cited by name
only and not imported), and Stage 1598
`HeterogeneousOwnershipAgents` (name only, not imported). What is new
here is only their composition at one tuple: the same household
saving/wealth profile `(s, x)` whose wealth-weighted aggregate
`B s x` clears the units market and generates the post-trade owner
shares, the same access institution `A` flooring every household's
next share, a firm population selected firm-by-firm at common prices
`(p, w)`, and household allocations compared type-by-type. No
representative household, firm or owner is introduced, and no new
state, correspondence or equilibrium notion is defined.

**Headline.** `heterogeneous_joint_equilibrium_composition` composes,
inside its proof, `HeterogeneousIssuance.B_ge` and
`HeterogeneousIssuance.B_le` (the aggregate saving rate trapped
between the lowest and highest type rates),
`HeterogeneousIssuance.clearing_exists` (Stage 356, at
`b = B s x`: the units market clears at `Q = B s x * D / (1 - B s x)`),
`HeterogeneousIssuance.post_sum` and
`HeterogeneousIssuance.post_nonneg` (post-trade owner shares are a
distribution), `HeterogeneousIssuance.floor_every_step` (the access
institution `A` with equal-issuance fraction `σ` floors every next
share at `g * σ * c / (1 + g)`, whatever a household's patience or
access), `HeterogeneousFirmTechnology.active_iff_cutoff` (Stage 1368,
per firm: active exactly when productivity clears that firm's own
cutoff `w / (p - fixedCost j / capacity j)`) and
`HeterogeneousHouseholdWelfare.pareto_trans` (Stage 1353: Pareto
dominance across types is transitive).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Household saving rates `s`, wealth shares `x`, rate bounds `lo`, `hi` with `hi < 1` | Supplied; `s` is not derived from patience/utility here (Stage 1635 / Stage 1636 territory) |
| Dividends `D`, issuance growth `g`, equal fraction `σ`, equal share `c`, access set `A` | Supplied institution/issuance data; the rule is not chosen here |
| Firm population `P` (productivity, fixed cost, capacity, entry, salvage per firm) and common prices `p`, `w` | Supplied; prices are not derived from clearing against household demand here |
| Type utilities `u` and allocations `cAlloc`, `dAlloc`, `eAlloc` with the two Pareto dominances | Supplied; the criterion is chosen, not derived (Stage 1353) |
| Aggregate `B s x ∈ [lo, hi]` | Derived (Stage 356 `B_ge`, `B_le`) |
| Clearing value `Q = B s x * D / (1 - B s x)` with `B s x * (Q + D) = Q` | Derived (Stage 356 `clearing_exists` at `b = B s x`) |
| Post-trade owner shares nonnegative, summing to `1` | Derived (Stage 356 `post_nonneg`, `post_sum`) |
| Next-share floor `g * σ * c / (1 + g)` for every household | Derived (Stage 356 `floor_every_step`) |
| Per-firm active/cutoff characterisation at `(p, w)` | Derived (Stage 1368 `active_iff_cutoff`) |
| Transitivity of the type-wise Pareto ranking | Derived (Stage 1353 `pareto_trans`) |
| One common fixed point deriving `s`, `x`, `p`, `w`, `D` and the allocations jointly; heterogeneous institutions beyond the access set `A` | Not claimed; Stage 1656 capstone and Stages 1657--1659 |

**NEGATIVE.** `heterogeneous_consumption_share_not_wealth_share_NEGATIVE`:
a household whose saving rate differs from the aggregate `B s x`
does not have consumption share equal to wealth share, by Stage 356
`consumption_share_iff`. The Stage 250 representative link between
consumption share and wealth share therefore fails exactly where
heterogeneity bites; collapsing `(s, x)` to one representative type
would assert the false equality.

**Non-vacuity.** `witness_concrete`: two households saving `1 / 2`
and `1 / 4` at equal wealth shares give aggregate `B = 3 / 8`,
distinct type rates, and units-market clearing at dividends `5`, so
the heterogeneity and clearing hypotheses are inhabited at concrete
coordinates.

**Status: PARTIAL (COMPOSE).** The composition is proved as stated
from the named base theorems. This is not a heterogeneous joint
fixed-point existence theorem: saving rates, wealth shares, prices,
dividends, the access institution and the allocations remain supplied
exactly as tabled above, and joining them into the single endogenous
tuple is Stage 1656, not this stage.


Correction: no joint fixed point is proved in this stage. The headline is a composition under supplied saving rates, shares and prices.


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
