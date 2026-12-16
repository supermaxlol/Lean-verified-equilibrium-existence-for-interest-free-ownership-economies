# Stage 1546 - OwnershipReproductionProposition

# Ownership reproduction proposition (Stage 1546)

TEER roadmap 1517--1616, Milestone 33 (1537--1546), productive ownership, Stage 1546: `OwnershipReproductionProposition`.
stage integrated in v2.33 in `workspace/drafts-1517-1616/`; integrated in v2.33 into the
formal library, and neighbouring stages are prose-cited only, not
imported. Roadmap requirement: Characterise conditions under which ownership structures reproduce and evolve alongside productive assets.

Overlap: landed `IntergenerationalOwnershipReproduction`, `OwnershipDynamics` and `ControlInheritance` already characterise ownership reproduction; this file is a bridge/interface layer stating the levy-share fixed point and joining it to landed pro-rata persistence. Gate B content beyond this layer is not claimed.

**Results.**

* `shareNext`
* `equal_share_fixed`
* `gap_form`
* `zero_rate_persists_NEGATIVE`
* `headline` (proof uses `OwnershipComposition.vec_sum`)
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above.

**Supplied:** the current share, the redistribution rate, the household count, and the pro-rata parameters in the headline.
**Derived:** the next share, its fixed point and gap contraction form, and the NEGATIVE.

**Built on.** `OwnershipComposition.vec_sum`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that the redistribution rate is chosen, stable politically, or matched to productive-asset growth. Witness numbers are stated numbers, not measurements.

## Witness and NEGATIVE fix

Witness now applies `headline` to two households with shares one quarter and three quarters at rate one half, plus the fixed-point legs. NEGATIVE unchanged: zero rate preserves an unequal share. Composition: `headline` uses `OwnershipComposition.vec_sum`. Hollow test: share arithmetic plus bridge, not asset reproduction. OPEN: joining share reproduction to productive-asset growth in the canonical state. Status remains PARTIAL.
