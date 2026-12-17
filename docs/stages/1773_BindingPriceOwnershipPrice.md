# Stage 1773 - BindingPriceOwnershipPrice

# Binding price and ownership price in the tuple (Stage 1773)

Integrated in v2.34. This stage attacks
residual 3 of `RESIDUAL_FEASIBILITY_AUDIT.md` (binding price in
tuple plus ownership-price level, class A with a class C
sub-boundary), with residual 2's `κ` wording folded in as the
roadmap directs. Stage 1770 is being drafted in parallel, so this
file carries the audit's canonical specification itself, in its
own namespace: `Primitives` supplied only (including the `κ`
normalisation level, a named primitive), every outcome (`s`,
`kappa`, `m`, `p`, `w`, `ph`, shares, ballot, retained, floor,
ESC, sector) a `JointState` coordinate constrained by
`JointEquilibrium`, never a primitive field. In particular `ph`
is not a parameter field anywhere in this file.

**Results.** `binding_price_in_tuple_PARTIAL`: at any canonical
state with positive capital, the price/wage/compute/sector
coordinates can be taken to be the Stage 1320 endogenous clearing
tuple at that capital. price floored at unit cost, slack-or-
binding regime disjunction with rent sign. composing
`endogenous_clearing_exists`, `clearing_price_floor` and
`clearing_regimes`, with all other coordinates unchanged.
`price_unique_in_tuple`: two states at the same capital satisfying
the price leg have identical price coordinates and compute
quantities, composing `clearing_price_unique`; the binding price
in the tuple is therefore determined, not chosen.
`ph_clearing_yield`: the ownership price coordinate clears the
claim market, `ph * newClaims = lam * (s * output)`, aggregate
non-labour income equals the dividend pool, and dividend yield is
the pool over `ph`. `kappa_mod_scale_normalised`: the `kappa`
coordinate is patience ratios times the normalisation level, and
rescaling `kappa` leaves the ownership successor unchanged.

**Built on.** Stage 1320 `EndogenousFactorPriceClearing`:
`endogenous_clearing_exists`, `clearing_price_floor`,
`clearing_regimes`, `clearing_price_unique`, `witness_clearing`,
`witness_unit_cost` (signatures as composed in Stages
1687/1688/1693); Stage 1272
`TransversalityNoBubble.bubble_without_tvc` (NEGATIVE, as in
Stages 1684/1694); Stage 909 `ConstrainedShares.saveStep` with
the Stage 1677 scale-invariance argument; Stages 1678/1679
normalisation discipline for the `kappa` leg.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `Primitives`: patience, technology `A α γ`, depreciation, rule parameters, endowments, compute technology `q a`, capacity `cap`, `kappaNorm` level | Supplied primitives only |
| Binding/slack clearing price `p`, wage `w`, compute `Kc`, sector allocation at a state | Derived, composing Stage 1320; uniqueness derived |
| `ph`, claim-market clearing, dividend yield, aggregate `m` | Derived from the legs |
| `kappa` ratios; `kappa` level given `kappaNorm` | Derived; level itself is the named normalisation primitive |
| `kappa` level from successor shares alone; `ph` from dividends alone | Not derived; NEGATIVE boundaries below |
| Price path along a full equilibrium path; identification with Stage 1770/1771 modules | Not claimed; integration |

**NEGATIVE.** `kappa_level_not_identified_NEGATIVE`: patience
profiles `(1, 2)` and `(2, 4)` give the identical saving step, so
successor shares never pin the `kappa` level (residual 2, class
C). `dividends_not_pin_ph_NEGATIVE`: a positive zero-dividend
bubble price satisfies the pricing recursion and violates
transversality (Stage 1272), so dividends alone do not pin `ph`;
claim clearing plus the fundamental leg in this tuple does.

**Non-vacuity.** `witness_concrete`: Stage 1320 binding clearing
at price `2` strictly above unit cost `1`, rent `1/4`. the pin
is not the general price, inside this stage's price leg.

**Status: PARTIAL.** The binding price is in the tuple at a state,
unique there, and `ph`/`kappa` have exactly the derived-or-
normalised status the audit requires. What remains is carrying
the price leg along a whole dated equilibrium path (existence is
Stage 1771 with the slack leg; replacing that leg pathwise is
integration work), the fundamental `ph` leg is stated at total
claims normalised to one rather than derived from a pricing
recursion with transversality on this tuple, and the
specification must still be identified with Stage 1770's module.

**Not claimed.** Binding price at every date of the Stage 1771
path; bubble-free valuation on this tuple; `kappa` level or `ph`
level beyond the stated normalisation/fundamental legs.

**Kill criterion.** If `ph` or the clearing price has to enter as
a parameter field of the tuple rather than a clearing output, or
the normalisation level is presented as derived from shares, this
stage is not closed and stays PARTIAL.


Fix batch 1667 to 1781: Imports Stage 1770. Translation differs from Stage 1771 in active and div. Label PARTIAL.
## Composition update: Stages 1770 and 1771 imported

`canonical_tuple_price_kappa_ballot` states ownership price
positivity, ballot equal to shares, floor at the rule level,
saving fractions at the normalisation level, and saving
fraction ratios at the Stage 1770 tuple, applying Stage 1770
`equilibrium_derived_coordinates` and `kappa_ratio_derived`.
Identification of this file's tuple with Stage 1770 or 1771 is
OPEN for the field and leg mismatches stated in the header
table. Label remains PARTIAL.

Update stages 1782 to 1784: canonical s_eq is corrected successor leg. This translation satisfies it iff CorrectedSEqCondition. Retained identification survivor. Label PARTIAL.
