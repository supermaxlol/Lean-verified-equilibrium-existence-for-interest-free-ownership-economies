# Connect bridge EscIdentification

Author: Shehzad Ahmed
Status: PARTIAL (identification/separation bridge only).
Counts unchanged 0 / 2 / 10. Not a numbered stage.

## Semantic specification

Registry Entry 6 (`ESC-1`..`ESC-6`), core schema Stages
1060-1069. `EscPrimitives.Obligation` and
`EscPrimitives.Settlement` are the same data (`settle` is
an equivalence, so `Settlement` is a deprecable alias, not
a second schema object; the alias step inside
`EscPrimitives` is not executed in this round).
`RightsObligations.book`/`total` (Stage 1064) is the sum of
per-contract `EscPrimitives.triggered` totals, and
duty-equals-right and claims-total transport to the book
(Stages 1064/1067 composed). `FinancingClaims.Claim`
(obligation plus holder) is strictly finer than obligation:
assignment changes the holder, not the obligation.

## Supplied vs derived

Supplied: contracts, recognised ids, holders. Derived:
the equivalence, book accounting, and the separation.

## Witness and NEGATIVE

Witness `witness_concrete`. NEGATIVEs:
`claim_ne_obligation_NEGATIVE` (claim identity is not
obligation identity), `no_recognition_NEGATIVE` (an
unrecognised contract creates no obligation in the book).

## Not claimed

Schema versioning or claim-identity persistence across the
`ESC-2`..`ESC-6` appearances; those remain untranslated
coexistence, and bridges are not schema versioning.
