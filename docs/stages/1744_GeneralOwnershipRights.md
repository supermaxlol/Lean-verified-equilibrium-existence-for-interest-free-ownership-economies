# Stage 1744 -- GeneralOwnershipRights

# General ownership rights (Stage 1744)

Integrated in v2.34. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no neighbouring stage.

**Headline.** Ownership rights in the base are general over the
issuance rule: for any constitution with voted mixing weight
`lamUsed con x`, any issuance rate `γi ≥ 0` and any current shares
on the simplex, the successor shares are on the simplex with the
derived equal-part floor, strictly positive for every holder iff
issuance is positive and the rule is not pure pro-rata
(`general_ownership_rights_PARTIAL`, base
`OwnershipShareMap.successor_simplex_floor`). The underlying
one-parameter family is general in `lam ∈ [0, 1]`: simplex
preservation and strict positivity at `lam < 1`
(`VotedOwnership.issue_simplex`, `equal_part_positive`).

**Kill criterion applied.** The constitution, its bounds, the
issuance rate and current shares are supplied; deriving the
constitution/rule from ballot equilibrium at derived shares, or
ownership rights beyond share claims (control, transfer,
enforcement rights as separate objects), would need new supplied
fields. Per the kill criterion this stage stops at PARTIAL: rights
here are share/floor/positivity rights, not a general rights bundle.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, constitution + bounds, issuance `γi`, current shares `x` | Supplied |
| Successor shares on simplex; derived floor; positivity iff `γi > 0 ∧ lamUsed < 1` | Derived (`successor_simplex_floor`) |
| Rule/constitution derived; control/transfer/enforcement rights; price of rights | Not claimed; PARTIAL residual |

**NEGATIVE.** `pro_rata_no_rights_NEGATIVE`: at `lam = 1` issuance
freezes shares exactly (`VotedOwnership.issue_one`), so an assetless
holder stays assetless -- ownership rights do not broaden under
pure pro-rata issuance, however large `γi`.

**Non-vacuity.** `witness_concrete`: base share-map witness --
successor shares `(3 / 8, 5 / 8)` from `(1 / 2, 1 / 2)` at
`γi = 1 / 4`, on the simplex.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the headline at the base witness parameters and constitution with issuance `1/4` and shares `(1/2, 1/2)`, and the issuance leg at `γ = 1`, `lam = 1/2`, shares `(1, 0)`. `hl1_drop_NEGATIVE` drops `lam < 1` in the same issuance model at `lam = 1`; the positivity leg is false at the assetless holder. No hollow leg identified in the headline conclusion.

**Status: PARTIAL (BRIDGE). Rule-general share rights at supplied
constitution/issuance; derived constitution and non-share rights
remain open.**
