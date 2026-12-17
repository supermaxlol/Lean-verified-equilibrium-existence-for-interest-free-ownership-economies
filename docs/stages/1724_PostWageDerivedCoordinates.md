# Stage 1724 -- PostWageDerivedCoordinates

# Post-wage restated in derived coordinates (Stage 1724)

Integrated in v2.34. Base is v2.33 through Stage 1666
plus the 1667--1716 closure drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
income, wealth or share object and imports no neighbouring stage.

**Headline.** `post_wage_derived_coordinates_PARTIAL` restates
Stage 1662 `post_wage_regime_restriction` with the ownership
distribution substituted by the derived successor shares
`θ = OwnershipShareMap.shareSuccessor par con γi x` and the
ownership floor substituted by the derived equal-part floor
`(1 - lamUsed con x) * γi / card I / (1 + γi)` (Stage 1257
`successor_simplex_floor`): at labour share `0`, income is the
derived share of revenue, total income is revenue, the derived
floor is an income floor, and at zero labour income wealth and
consumption demand are the derived share of profit and of
aggregate demand. Simplex and floor for `θ` are derived, not
supplied hypotheses; the substitution is definitional in the
statement and no second tuple is conjoined.

**Kill criterion applied.** Revenue `R`, profit `π`, prices,
wage shares, and the restriction `lam = 0` itself remain
supplied: deriving automation (`lam = 0`) from firm choice,
revenue/prices at a joint fixed point, or transfers replacing
wages would need new supplied fields. Per the kill criterion
the stage stops at PARTIAL and does not conjoin the Stage 1656
tuple or a post-wage existence leg.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `par`, validity, constitution bounds, issuance `γi`, current shares `x` on the simplex | Supplied |
| Wage shares `wsh` summing to `1`, revenue `R ≥ 0`, profit `π`, weights `α`, prices `p`, labour incomes `L h = 0` | Supplied; `lam = 0` imposed, not derived |
| Ownership distribution `θ = shareSuccessor par con γi x`, on the simplex | Derived (Stage 1257) |
| Ownership floor `(1 - lamUsed con x) * γi / card I / (1 + γi) ≤ θ i` | Derived (`successor_simplex_floor`) |
| Income `= θ h * R`, total `= R`, derived-floor income bound, wealth `= θ h * π`, demand share | Derived in-proof (Stages 251/250, the Stage 1662 legs, at derived `θ`) |
| Derivation of `lam = 0`, `R`, `π`, prices; joint fixed point; transfers | Not claimed; PARTIAL residual |

**NEGATIVE.** Assetless post-wage household receives zero income
at any positive revenue (Stage 251 `assetless_income`,
Stage 1662 NEGATIVE): derived coordinates
create no claim without an ownership share.

**Non-vacuity.** Successor shares `(3/8, 5/8)` (Stage 1257
witness, via Stage 1668 values recomputed from base) at revenue
`8` give post-wage incomes `3` and `5`, totalling `8`.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline on the stationary witness parameters with constitution floor `0`, issuance `1/4`, unit shares and wage shares, zero labour incomes, revenue and profit `8`. `labour_income_drop_NEGATIVE` sets labour income `1`, dropping `L h = 0`; the wealth leg fails. Hollow legs named: income and wealth equalities unfold their definitions at zero labour share and zero labour income.

**Status: PARTIAL (BRIDGE restatement). Post-wage restriction
at derived ownership shares and derived floor; automation,
revenue and prices still supplied, by the kill criterion.**
