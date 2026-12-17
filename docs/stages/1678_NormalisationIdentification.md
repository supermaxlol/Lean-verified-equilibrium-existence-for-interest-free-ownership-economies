# Stage 1678 -- NormalisationIdentification

# Normalisation identification (Stage 1678)

Roadmap closure 1667--1696, Milestone 47, Stage 1678:
`NormalisationIdentification`. Integrated in v2.34. Classified COMPOSE/BRIDGE by the overlap audit: the
scale fibre is Stage 1318 `kappa_not_identified_on_path`; this stage
constructs the canonical representative of each fibre -- weights
normalised to sum to one -- and proves it is the unique normalised
point of the fibre, which is the form in which patience can be
identified from successor shares.

**Results.** `normalised` divides by the total weight.
`normalised_sum_one`: the representative sums to one.
`saveStep_normalised`: it gives the same saving step as the
original weights. `normalised_unique_in_fibre`: any rescaling of
the weights that also sums to one is the representative, so the
normalisation cuts the Stage 1677 fibre in exactly one point.

**Built on.** Stage 909 `ConstrainedShares.saveStep`, unfolded in
proof; the fibre being cut is Stage 1318
`HouseholdOptimalityBinding.kappa_not_identified_on_path`.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Weights `w` with `∑ i, w i ≠ 0`; shares `x` | Supplied |
| Normalised representative, its sum, its saving step | Derived |
| Uniqueness of the normalised point in the scale fibre | Derived |
| Original level of `w` | Destroyed by normalisation; NEGATIVE |
| That normalised patience equals `par.βi` unnormalised | Not claimed; Stage 1679 |

**NEGATIVE.** `normalisation_loses_level_NEGATIVE`: `(1, 2)` and
`(2, 4)` have the same normalised representative. Normalisation
identifies the fibre, not the level; quoting normalised weights as
patience levels overclaims by exactly the scale.

**Non-vacuity.** `witness_concrete`: `(1, 2)` normalises to
`(1/3, 2/3)`, summing to one.

**Status: PROVED (COMPOSE/BRIDGE).** The canonical representative
exists, is unique in its fibre, and preserves the saving step. The
Stage 1656 `κ` residual is narrowed to: `κ` is identified up to
scale, and exactly identified once a normalisation is imposed --
the level itself still needs Stage 1679's condition.

**Not claimed.** Recovery of unnormalised patience, or that any
equilibrium imposes this normalisation.

Strict witness: `headline_witness` applies fibre uniqueness at weights `(1, 2)`, scale `1 / 3`. Strict NEGATIVE: `scale_one_drop_NEGATIVE` drops the sum-to-one hypothesis.
