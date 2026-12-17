# Stage 1764 -- EntrantDilutionRace

# Entrant dilution race (Stage 1764)

Integrated in v2.34. Gap-sweep-2 stage
(`GAP_SWEEP2_1759_PLUS.md` §5): population entry versus issuance,
composing the exact published base `DemographyAndMigration`
(Stage 1375; lifecycle 1372, intergenerational 1376, human
capital 1599 and the 1732 bridge are cited, not reproved). No
equilibrium predicate is redefined and no neighbouring stage is
imported.

**Headline.** The race has an exact threshold. If total ownership
claims grow by factor `g` while the entrant population grows by
factor `h > g`, ownership per capita is multiplied by exactly
`g / h < 1` and strictly falls (`issuance_race_threshold`).
Issuance growing in exact proportion to population holds capital
per capita constant (`issuance_matching_entrants_preserves`,
composing `DemographyAndMigration.capital_and_ownership_dilution`),
while entrant children at fixed adults strictly raise the
dependency ratio (`entrant_dependency_rises`, composing
`DemographyAndMigration.dependency_and_support`). Entrants must
acquire claims at the population growth rate merely to stand
still.

**Kill criterion applied.** Fertility/mortality/pension dynamics,
the entrants' claim-acquisition path over time, and the
identification of population/shares with the Stage 1656/1716
joint tuple would each be a new supplied field; they are
labelled PARTIAL below and the stage stops there.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Initial claims `S`, population `p`, growth factors `g, h` | Supplied hypotheses |
| Demographic economy fields (child-rearing cost etc.) | Supplied (base structure) |
| Exact dilution factor `g / h`; matching-issuance constancy; dependency rise | Derived in-proof from the named base theorems |
| Fertility/mortality/pension dynamics; entrant acquisition path; tuple identification | Not claimed; PARTIAL residual |

**NEGATIVE.** `fixed_shares_dilute_NEGATIVE`: with total shares
fixed, any entrant population growth strictly lowers ownership
per capita -- no issuance-free stationarity.

**Non-vacuity.** `witness_concrete`: claims `100` over population
`10` is `10` per capita; issuance factor `3/2` against population
factor `2` gives `15/2 < 10`.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the headline at shares `100`, population `10`, issuance factor `3/2`, entrant factor `2`. `hgh_drop_NEGATIVE` drops `g < h` in the same model at issuance factor `3`; that hypothesis and the dilution leg are both false. Hollow leg: the exact factor equality is algebra of the unfolded definition `ownershipPerCapita = totalShares / population`, so that leg is PARTIAL as derivation.

**Status: PARTIAL.** The race threshold is exact; the demographic
dynamics and tuple-identification residuals above are not
discharged.
