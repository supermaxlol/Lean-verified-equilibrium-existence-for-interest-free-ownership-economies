# Stage 1560 - DecentralisedPriceCoordination

# DecentralisedPriceCoordination (Stage 1560)

TEER roadmap 1517--1616, Stage 1560: `DecentralisedPriceCoordination`. stage integrated in v2.33, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `DecentralisedEquilibriumImplementation.price_alignment_iff_and_gap` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `DecentralisedEquilibriumImplementation.price_alignment_iff_and_gap`)
* `mispriced_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.

## Witness and NEGATIVE fix

Witness replaced: it no longer takes an economy and price-alignment hypotheses. It exhibits a concrete economy with curvature two and price equal to the Pigouvian price two, private and social allocation both four, and applies `headline` there. NEGATIVE is now the same economy shape at price one, with private allocation nine halves above social four. Composition: `headline` uses `DecentralisedEquilibriumImplementation.price_alignment_iff_and_gap`. Hollow test: quadratic allocation alignment only. OPEN: derivation of benefit, curvature, externality and price from a market process. Status remains PARTIAL.
