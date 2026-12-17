# Stage 1694 -- OwnershipPriceDividendYield

# Ownership price and dividend yield (Stage 1694)

Roadmap closure 1667--1696, Milestone 48, Stage 1694:
`OwnershipPriceDividendYield`. Integrated in v2.34. Classified COMPOSE/BRIDGE by the overlap audit.
Stage 1272 defines the ownership claim price as the constant
issuance price `par.ph` and the per-unit dividend as the date
distribution, and derives transversality and the fundamental
valuation. This stage states the dividend yield at that price and
keeps the supplied/derived boundary exact: the price level is
supplied, the yield and valuation are derived.

**Results.** `dividendYield` is dividend over claim price.
`ownership_price_yield`: claim price equals `par.ph` at every
date, yield times price equals dividend, transversality holds
(Stage 1272 composed), and under the pricing recursion with
non-negative dividends the price is the discounted dividend sum.

**Built on.** Stage 1272 `claimPrice`, `dividendOf`, `tvc_derived`,
`claim_price_fundamental`, `bubble_without_tvc`,
`transversality_witness`, composed in proof.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Issuance price `par.ph`, tuple, validity | Supplied; price formation away from `par.ph` not claimed |
| Dividend `dividendOf … t` | Read off tuple distribution; derived as per-unit dividend in Stage 1272 |
| Yield `dividend / ph`, yield × price = dividend | Derived here |
| Transversality; fundamental valuation under pricing recursion | Derived (Stage 1272); recursion supplied for valuation leg |
| Market price discovery for ownership claims | Not claimed |

**NEGATIVE.** `price_not_pinned_by_dividends_NEGATIVE`: a positive
zero-dividend bubble price satisfies the Euler recursion and
violates transversality (Stage 1272). Dividends alone, without
transversality/boundedness, do not pin the ownership price.

**Non-vacuity.** `witness_concrete`: Stage 1272 witness tuple with
transversality.

**Status: PARTIAL (COMPOSE/BRIDGE).** Yield and valuation at the
supplied issuance price are derived; the price level itself is
supplied. Quoting a derived ownership price level would overclaim
by exactly `par.ph`.

**Not claimed.** Endogenous ownership price formation, or yield
constancy across dates.

Hollow legs: the claim-price leg is the unfolded definition of `claimPrice`, and the yield leg is the definition of `dividendYield` with division cancelled. Strict witness: OPEN. The headline needs a supplied infinite tuple `eq`, available only existentially in the imports. Strict NEGATIVE: OPEN for the same reason. The bubble NEGATIVE is a different model and is not counted as strict.
