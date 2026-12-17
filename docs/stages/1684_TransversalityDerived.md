# Stage 1684 -- TransversalityDerived

# Transversality derived (Stage 1684)

Roadmap closure 1667--1696, Milestone 47, Stage 1684:
`TransversalityDerived`. Integrated in v2.34. Classified COMPOSE/BRIDGE by the overlap audit: draft
Stage 1633 was dropped as a duplicate of the landed transversality
results, and Stage 1634 left transversality supplied. This stage
composes the landed derivation -- Stage 1272
`TransversalityNoBubble.tvc_derived` -- into the closure sequence
and states exactly which transversality is derived (bounded
holdings on the infinite tuple) and which is not (the Ramsey
`β ^ T * d T * k (T + 1) → 0` of Stage 1119 for a general path).

**Results.** `transversality_derived_on_tuple`: on every infinite
endogenous equilibrium tuple, every type's household
transversality and the claim transversality hold, derived from
domain-bounded holdings -- not supplied. `claim_price_fundamental`
is composed alongside: under the pricing recursion and
non-negative dividends the claim price is the discounted dividend
sum.

**Built on.** Stage 1272 `tvc_derived`, `claim_price_fundamental`,
`bubble_without_tvc`, `transversality_witness`, all composed in
proof.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menu, bounds, infinite tuple `eq` | Supplied |
| Household TVC and claim TVC on the tuple | Derived (Stage 1272) |
| Pricing recursion, non-negative dividends for the fundamental leg | Supplied hypotheses of that leg |
| Ramsey-path TVC `β ^ T * d T * k (T + 1) → 0` in Stage 1119 | Not derived here; remains supplied in Stage 1685 unless the path is the tuple's |
| Identification of tuple TVC with Ramsey TVC | Not claimed |

**NEGATIVE.** `bubble_without_tvc_NEGATIVE`: without bounded
positions a positive zero-dividend bubble price meets the Euler
recursion at every date and violates transversality (Stage 1272).
Transversality is derived from boundedness, not from the Euler
equation alone.

**Non-vacuity.** `witness_concrete`: Stage 1272
`transversality_witness` inhabits the tuple hypotheses.

**Status: PROVED (COMPOSE/BRIDGE).** Transversality on the joint
tuple is derived, closing that leg of the Stage 1656 residual for
tuple paths. The Ramsey-path form in Stage 1119 is a different
statement and stays supplied in Stage 1685; conflating them would
overclaim.

**Not claimed.** Transversality for arbitrary paths, or that the
Stage 1119 hypothesis is discharged in general.

Strict witness: OPEN. The headline needs a supplied infinite tuple `eq`, available only existentially in the imports. Strict NEGATIVE: OPEN for the same reason. The bubble NEGATIVE is a different model and is not counted as strict.
