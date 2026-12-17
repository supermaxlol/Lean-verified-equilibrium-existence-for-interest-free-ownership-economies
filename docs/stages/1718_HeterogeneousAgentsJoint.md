# Stage 1718 -- HeterogeneousAgentsJoint

# Heterogeneous agents, joint (Stage 1718)

Integrated in v2.34. Base is v2.33 through Stage 1666.
This file composes named published base theorems in-proof; it
redefines no equilibrium predicate and imports no neighbouring stage.

**Kill criterion applied.** Deriving the saving profile `s` from
patience/utility, or prices and dividends from clearing against
household demand, inside this tuple would require new supplied
fields joining models the base does not identify. Per the kill
criterion those fields are not introduced and no unidentified tuples
are conjoined (in particular the firm-technology and welfare legs of
Stage 1661 are not re-conjoined here): every headline leg
lives on the one heterogeneous tuple `(s, x, A, D, g, σ, c)`, and
the label is PARTIAL.

**Headline.** `heterogeneous_agents_joint_PARTIAL`: at one
heterogeneous tuple the wealth-weighted aggregate `B s x` lies
between the type bounds, the units market clears at
`Q = B s x * D / (1 - B s x)` and that clearing value is the unique
one, post-trade owner shares form a distribution, and the access
institution floors every household's next share. Composes Stage 356
`HeterogeneousIssuance.B_ge`, `B_le`, `clearing_exists`,
`clearing_unique`, `post_sum`, `post_nonneg`, `floor_every_step`.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Saving rates `s`, wealth shares `x`, bounds `lo, hi`, dividends `D`, issuance `g, σ, c`, access set `A` | Supplied; `s` is not derived from patience/utility here |
| `B s x ∈ [lo, hi]`; clearing at the Stage 356 value and its uniqueness; post-trade shares a distribution; next-share floor | Derived in-proof from the named Stage 356 theorems |
| One common fixed point deriving `s, x, p, w, D` jointly; identification with the Stage 1656 tuple | Not claimed; PARTIAL residual (kill criterion) |

**NEGATIVE.** A household saving at a rate different from the
aggregate does not consume in proportion to its wealth share
(Stage 356 `consumption_share_iff`): the representative-household
link fails exactly where heterogeneity bites.

**Non-vacuity.** Two households saving `1 / 2` and `1 / 4` at equal
wealth shares give `B = 3 / 8` and unique clearing value `3` at
dividends `5`.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at saving rates `![1/2, 1/4]`, equal wealth shares, bounds `1/4` and `1/2`, dividends `5`, issuance `g = 1`, `σ = 1/2`, `c = 1`. `wealth_sum_drop_NEGATIVE` drops the wealth-share sum at `![1, 1]`; the aggregate bound leg fails. No hollow leg; the clearing value is the derived Stage 356 value.

**Status: PARTIAL (COMPOSE). Heterogeneous clearing, uniqueness,
distribution and floor at one tuple proved; derivation of `s` and
joint fixed point not claimed.**
