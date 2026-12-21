# Stage 1294: Investment equivalence

**Status: PARTIAL.** Equivalence of pinned quantities in the
slack-price restricted model under named conditions; not a
general Modigliani–Miller theorem.

## What is proved

- `ArmFunds` / `armFunds`: one arm's funds arithmetic —
  saving + retained + equity + net borrowing − interest.
  `armFunds_r0` recovers Stage 1251 `fundsOf` at zero external
  legs.
- `funds_eq_of_substitution`: replacing `b` of equity with `b`
  of net borrowing, interest drag compensated by gross
  retained higher by exactly the interest, leaves funds
  unchanged.
- `investment_equivalence`: same controls both arms, goods
  split pinned at Stage 1251 `allocRequired`, interior rate
  condition `Rd = Rg = Rc`, no default, borrowing inside cap
  ⇒ same goods split, same compute investment (`invCOf`
  residual of equal funds), return equalisation, lender paid
  at face (Stage 1291 `payoff_eq_face_iff_not_default`).

## NEGATIVE results

- `equivalence_fails_default`: default state cuts lender
  payoff below face by the shortfall; funds and compute
  investment fall by exactly the shortfall (units: shortfall
  / `ph`). R1 investment strictly lower at equal initial
  value.
- `equivalence_fails_collateral`: binding cap below the
  substituted amount cuts funds by `b − cap` and compute
  investment by `(b − cap) / ph`. Land collateral itself is
  Stage 1295.
- `equivalence_fails_rate_gap`: `Rd ≠ Rg` ⇒ interior split
  not optimal; value difference is `(Rg − Rd) * (x − y)`
  (Stage 1182 `portfolioValue`). MM without the rate
  condition is false in this model, stated plainly.

## Witness

Frozen Stage 1256 aggregates: `θ = 2/7, Y = 4, e = 7/2,
resource = 1, ph = 1`, required split `1/2`, funds `1` both
arms (R0 retained `3/4` + equity `1/4`; R1 retained `7/8`,
debt `1/4` at `Rd = 3/2 = Rg = Rc`, interest `1/8`, face
`3/8` ≤ receipts `1`, cap `1/2`), compute investment `1/2`
both arms. Failure numbers: receipts `1` vs face `3/2`,
shortfall `1/2`; cap `1/8` vs required `1/4`.

## Supplied vs derived

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Controls | Supplied |  |
| Quoted `Rd` | Supplied |  |
| Cap | Supplied |  |
| Substitution amount | Supplied |  |
| Compensation of interest drag by retained/distributions | Supplied | Named hypothesis in the arm construction |
| Funds equality | Derived |  |
| Pinned split equality | Derived |  |
| Residual investment equality | Derived |  |
| Signed failure gaps | Derived |  |

## Dependencies and honesty

Imports Stage 1291 `DebtContractPrimitive` (drafted, not yet
integrated), Stage 1251 `FundingPortfolioAndGoodsClosure`,
Stage 1182 `HouseholdPortfolioComputeEquilibrium`. The regime
overlay (1292) and equal-value replacement map (1293) are
drafting in parallel; this stage states the funds arithmetic
they must deliver, with substitution/compensation named
rather than hidden. Design import
`ComputeInvestmentFundingClearing` (1209) trimmed: no
statement from it is used, avoiding unused-import lint.
Existence in either arm and welfare ranking (1299) are not
claimed. Not compiled locally; CI compiles the integrated library.

## Backfill audit (witness / NEGATIVE pair)

Check-first: `investment_equivalence_witness` evaluated the
frozen numbers but did not apply `investment_equivalence`
by name; the existing NEGATIVEs drop named hypotheses in
general form but not at the witness numbers as one
same-model pair. Added one pair:
`investment_equivalence_headline_witness` applies
`investment_equivalence` by name at the frozen numbers
(every named hypothesis discharged there), and
`equivalence_without_hnodefault_NEGATIVE` keeps those
numbers with `hph`, `hRd`, `hRgRc` and `hcap` holding but
receipts `1 / 4` against face `3 / 8`, where the named
hypothesis `hnodefault` fails and the paid-at-face
conclusion fails with it. Additions only; status remains
**PARTIAL**, not a general Modigliani–Miller theorem, no
existence or welfare claim added.
