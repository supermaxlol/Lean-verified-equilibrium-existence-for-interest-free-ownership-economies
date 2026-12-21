# Stage 1312: Comparative statics — revaluation

**Label: PARTIAL** (dichotomy proved as stated; one operator, one
date, share, own funds, amount sought and output held fixed).

## What is proved

- `capacity_strict`: the borrowing bound `χ * land` strictly
  rises with land value at `χ > 0`, binding or not. Precision
  stated plainly in the header: "revaluation raises borrowing
  capacity" is true of the bound and false, in the non-binding
  region, of investment. The prediction is about investment.
- `investment_mono_revaluation`: investment weakly rises with
  land value (Stage 1295 `investment_r1_mono_land` cited).
- `binding_response`: both land values binding — response
  exactly `χ * (land' - land)`, strictly positive.
- `crossing_response`: binding before, covered after — response
  exactly the shortfall `sought - (own + χ * land)`.
- `nonbinding_zero_response`: bound already covers the amount
  sought — response exactly zero. Flat leg proved, not
  approximated.
- `observable_rate_response`: same dichotomy for the Stage 1309
  investment-rate observable, output fixed.
- `revaluation_prediction`: sign + regions + observable bundled,
  the form Stages 1314/1315 consume.
- `null_consistent_with_nonbinding`: satisfiability statement —
  parameters with positive share and amount sought, investment
  at the full amount sought, land doubling, exact zero response
  because pledgeability does not bind. This is all "consistent
  with" means here. Not a proof about Dhaka or any named
  economy; which region an observed null sits in is empirical.

## NEGATIVE

`null_not_confirmation`: exact zero response four ways —
(1) R1 non-binding (land 2 to 4, bound 1 to 2 unused,
investment 1/2 throughout); (2) R0, no debt market, land does
not enter the formula; (3) R1 zero amount sought; (4) R1 with
`χ = 0`, constraint binding before and after, investment stuck
at 0. A null does not select among non-binding pledgeability,
no debt market, no investment demand, and no pledgeability.
Rivals outside the held-fixed list (rate rise, falling amount
sought, R0 verification failure) named in the header, not
modelled. Feeds Stage 1313.

## Witness

Stage 1295 numbers: `χ = 1/2`, own 0, sought 1/2. Binding:
land 1/2 to 1, investment 1/4 to 1/2, response 1/4. Crossing:
land 1/2 to 2, response 1/4 (the shortfall). Non-binding: land
2 to 4, investment 1/2 throughout, response 0, bound 1 to 2.
Investment rate at output 2: 1/8 to 1/4 binding, flat 1/4
non-binding.

## Supplied vs derived

| Item | Supplied / derived | Source / status |
|---|---|---|
| Own funds, pledgeability share `χ`, amount sought, output, land values before and after (`land`, `land'`) | Supplied parameters | Share, own funds, amount sought and output held fixed; one operator, one date |
| `borrowingBoundAt`, `investmentR1At`, `investmentR0At`, `investment_r1_mono_land`, `investment_r1_eq_sought_of_bound` | Supplied, cited | Stage 1295 `CollateralConstraint`; `response` is defined via `investmentR1At`, not restated |
| `ModelQuantities`, `observableMap`; the `quantitiesAtLand` field values (debt 1, `invG` 0, shares `![1]`, default mass 0, state mass 1, `invC` set to the R1 investment) | Supplied interface, constructed here | Stage 1309 `ObservableMap`. Remainder: no mapping lemma from operator quantities onto `ModelQuantities` beyond the `invC` assignment is proved here; that interface identification is inherited from Stage 1309 and remains open |
| `capacity_strict`, `investment_mono_revaluation`, `binding_response`, `crossing_response`, `nonbinding_zero_response` | Derived here | Bound response and the binding / crossing / non-binding investment dichotomy proved as stated |
| `observable_rate_response`, `revaluation_prediction`, `null_consistent_with_nonbinding` | Derived here | Observable-level dichotomy, bundled statement, and the satisfiability form of "consistent with" |
| `null_not_confirmation` (NEGATIVE), witness values | Derived here | Exact zero response four ways; numeric witness computed. Which region any observed null sits in is empirical, not derived |

## Built on / not claimed

Stage 1295 `CollateralConstraint`, Stage 1309 `ObservableMap`.
Not claimed: that any observed episode sat in either region,
that a null confirms non-binding pledgeability, aggregation
across operators of differing binding status, endogenous land
values, or response of sought/rate to the revaluation.
Consistent is not confirmed.

## Backfill pair

`witness_binding_response_backfill` applies `binding_response`
by name at own funds 0, share `1/2`, land `1/2` revalued to 1,
sought `1/2`. `negative_binding_response_without_hbind_backfill`
keeps `hpos`, `hχ` and `hland` with land revalued to 2, drops
only `hbind` (`own + χ * land' ≤ sought`), and the response is
not `χ * (land' - land)`. The existing `null_not_confirmation`
NEGATIVE and `revaluation_witness` remain as stated; label
remains PARTIAL, no claim upgraded.
