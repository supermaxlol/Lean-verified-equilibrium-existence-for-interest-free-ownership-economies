# Stage 1249: EndogenousIncomeExpenditureSaving — income, expenditure and saving derived

**Status: PARTIAL.** Wave 11, eliminating Stage 1244's supplied
`DateConsistency` clause by clause. This stage closes
`expenditure_pos` and `savings_nonneg` and the income side of
Stage 1243's `BudgetConsistent`. Integrated in v2.31, compiled in the library; CI is
the integrated library build. Manifest, lakefile and axiom-log entries
follow CI confirmation. No complete-economy claim is made.

## Concepts recorded

Income continues Stage 1248: wage income at chosen hours plus
dividend income (share of the rent bill per unit mass), plus the
type's share of the aggregate distribution `D`, with distribution
shares `distShare i = s.x i / par.μ i` (ownership per unit mass),
so mass-weighted distributions are exactly `D`.

Saving is one concept only: Stage 1183 no-borrowing saving
`max 0 (desiredSaving (par.βi i) Rg W y)` at resources `W` and
expected future income `y` both equal to current income. The
stationary expectation is named, not derived; non-stationary
future income is later content. The Stage 1178 CRRA saving share
is a different object (infinite-horizon share, defined not
derived as an argmax) and is not used as the definition; it
appears only in the regressions. At `W = y` saving is the
marginal rate `max 0 ((βi * Rg - 1) / (Rg * (1 + βi)))` times
income, rate in `[0, 1)`, constraint binding exactly when
`βi * Rg ≤ 1`.

The distribution is the absorber for the slack-price spending
equation `θ * expenditure = γ * Y`. Expenditure is affine in `D`
with slope `1 - ∑ i, s.x i * marginalSavingRate (par.βi i) Rg`
in `(0, 1]`, so marginal distributions are never fully saved in
this concept; absorber failure is by the free-cash bound `Dmax`
(Stage 1212 interface) or by a target below zero-distribution
expenditure. Interior taste `0 < par.θ < 1` is a named
strengthening of `ParamsValid`.

Saving weights `par.κ` remain supplied and are not identified
with patience: `saveStep` is rescaling-invariant, so weights
different from `par.βi` give the same successor shares.
Identification is a modelling choice for the issuance stage.

## What is proved

- `distShare`, `incomeOf`, `marginalSavingRate`, `savingOf`,
  `savingsAgg`, `expenditureOf`: definitions above.
- `income_aggregate`: aggregate income is wage bill plus rent
  bill plus distribution.
- `savings_nonneg_identity`: income non-negative at
  non-negative `D`, saving is rate times income, aggregate
  saving non-negative, expenditure plus saving exhausts factor
  income plus distribution, rates in `[0, 1)`, constrained
  region with Stage 1183 wedge and shortfall identity, Euler
  equality outside it.
- `expenditure_affine`: affine form, slope in `(0, 1]`, strict
  monotonicity in `D`.
- `distribution_meets_spending`: existence in `[0, Dmax]`
  exactly under the endpoint inequalities; required `D`
  explicit and unique; expenditure positive there, compute
  spending `γ * Y`, Stage 1172 demand optimal at any positive
  price.
- `income_clause_equality`: Stage 1243 `income_le` is an
  equality at the derived fields.
- `saving_weights_not_identified`: rescaling invariance,
  non-patience weights with identical successor shares,
  Stage 1181 aggregate patience bounds.
- `distribution_cannot_absorb` (NEGATIVE): target above
  expenditure at the bound, or below base expenditure, is
  unreachable; slope bounds included.
- `income_saving_regressions`: Stage 1146 aggregate spending
  (supplied saving share identified), stationary aggregate
  consumption, CRRA Euler form, saving-share continuity,
  free-cash distribution bound, canonical gross return
  positivity, each in its own hypotheses.

## Imports

`EndogenousLabourAndHours` (1248, draft), `HouseholdComputeDemand`
(1172), `CRRAComputeHouseholds` (1178),
`NoBorrowingComputeEquilibrium` (1183),
`UnequalPatienceComputeGE` (1181),
`HouseholdBestResponseCorrespondence` (1240),
`OptimalComputeRetentionPayout` (1212),
`ComputeBudgetWalrasConsistency` (1243),
`ComputeMarketClearingMap` (1242),
`PartialDepreciationHouseholdSaving` (1177), `HouseholdSaving`,
`ComputationalOwnershipEquilibrium` (1146), `JointHouseholdSaving`,
`IntegratedStationary`, `ConstrainedShares`, `FactorPrices`.
Section-implicit citations carry named arguments
(`demand_derived`, `constraint_wedge`,
`aggregate_saving_heterogeneous`, `savingBR_continuous`,
`reserve_first_constrains`, `spending_derived`,
`aggregate_consumption`, `euler_crra`, `grossReturn_pos`).

## Limits

Stocks, shares, compute quantity, derived labour, gross return
and distribution bound are given. The slack price itself, the
budget derivation of free cash, non-stationary income
expectations, and any identification of `par.κ` are later
stages. No claim about a real economy.

## Priority 1 and 3 fix

Witness added. `distribution_meets_spending_witness` applies the headline in the shared one-type economy. Labour is one quarter. Expenditure is three plus distribution. The target is four. Status remains PARTIAL.

## Backfill NEGATIVE

NEGATIVE added. The witness was already present:
`distribution_meets_spending_witness` applies the headline by
name in the shared one-type economy.
`distribution_meets_spending_hRg_necessary_NEGATIVE` drops the
single named hypothesis `hRg : 0 < Rg` in the same economy: at
`Rg = -1` desired saving equals income, expenditure is zero at
every non-negative distribution, and the uniqueness leg of
`distribution_meets_spending` fails at distributions `0` and
`1`. Corrected count: sixteen declarations (six definitions,
ten theorems). Status remains PARTIAL; no label upgrade. Not
compiled in this round; CI is the verdict.
