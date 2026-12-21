# Stage 1210: RiskAdjustedComputeEquityValuation


Status: **PARTIAL**. The full-sale issue in `equity_value_clears_issue` uses the derived equity value as the Stage 1208 pre-issue value. Partial-sale and cash-short clearing at that value are not joined here.
**Status: PARTIAL.** Value given state prices and a supplied cash-flow
process. Price formation is Stages 1208/1213, liquidity is Stage 1211,
span endogeneity is Waves 8/10.

## What this stage does

Compute equity already had a cash flow (Stage 1126), state prices
(Stage 1197), vintage value bounds (Stage 1165) and a forward
valuation operator. This stage makes the enterprise join: equity
value is the state-price value of the owner cash-flow claim, the
covariance with normalised marginal utility signs the gap to expected
cash flow, book value is measured against market value across an
obsolescence wave, and the fair issue price for new claims is anchored
at market value with the off-price transfer signed.

Quantifier discipline: valuation identities statewise over shock
states; expectation comparisons under a supplied law `μ`; no
almost-sure claim. No debt instrument or interest payment appears;
the safe factor `β` is a state-price normalisation.

## Results

- `value_state_price`: equity value is the state-price sum of Stage
  1126 `cashFlow`; ownership shares summing to one exhaust it exactly
  (`claims_conserve`); a demand shortfall reduces value by exactly
  the state-price value of unserved demand (`claim_bears_demand`
  summed at state prices). Owners bear demand risk in value.
- `value_fixed_point`: multi-date value is the unique bounded fixed
  point of the valuation recursion and equals the discounted sum
  (`ForwardValuation.value_fixed`, `value_unique`, `value_eq`);
  stationary regression `cf / (1 - β)` for constant cash flow; at
  `β = 1` no bounded value exists (`beta_one_no_bounded`).
- `covariance_discount_signed`: at `ψ s = μ s * g s`, `E_μ[g] = 1`,
  value is expected owner cash flow plus `cov μ (ownerClaim) g`
  (Stage 1197 `claim_covariance_discount`), and that covariance is
  exactly `B * cov μ p g`: only the price leg covaries, reserve and
  running-cost legs are state-independent. Sign of the discount
  derived, not a supplied risk premium.
- `book_vs_market`: market value between extremal vintage unit
  values times total stock (Stage 1165 `value_bounds`); wave gap
  exactly total stock times capitalised price gap, borne by owners
  in share proportion (`book_value_overstates_after_wave`), strictly
  positive with positive stock and falling price (`wave_loss_pos`);
  cheaper vintages worth more by the capitalised cost gap
  (`cheaper_vintage_worth_more`); book value the replacement-cost
  mark `q * totalStock`.
- `issue_price_anchor`: issuing `n` claims at `π` against pre-issue
  market value `V` over `N` claims: subscriber gain
  `n * (V - N * π) / (N + n)`, zero at fair price `π = V / N`,
  strictly negative above it, existing owners gain the opposite.
  Derives the pre-issue value leg Stage 1208 takes as supplied;
  issuing at a stale book mark above market is a signed transfer.
- `equity_value_clears_issue` (composition): derived equity value
  is the Stage 1208 pre-issue value in a full-sale issue. With
  enough subscriber cash, Stage 1208 `issue_clears_at_pstar` gives
  issue price equal to equity value and zero subscriber gain. The
  anchor transfer is zero. Proceeds are issue size times value.
- `return_decomposition`: value additive over cash-flow components
  at state prices (cash yield plus continuation); cash-yield leg
  Stage 1126 `owner_return` `p / q - δh` with its hurdle equivalence;
  statewise return equalisation fails (Stage 1190
  `no_statewise_return_equalisation`). Equalisation holds only
  state-price-weighted.
- `expected_discounting_overstates` (NEGATIVE): safe-rate
  discounting of expected cash flow overstates value by exactly
  `-β * cov μ cf g` when cash flow covaries negatively with marginal
  utility (positively with income). Naive DCF bias signed and sized.
- `value_not_liquidity` (NEGATIVE): strictly positive state-price
  value with zero subscriber cash funds no positive spend; valuation,
  funding, liquidity are three objects. Incomplete span: two
  positive state-price vectors price the safe claim alike and an
  untraded claim at `1 / 2` vs `1 / 4` (Stage 1197
  `state_prices_not_unique_incomplete`): untraded-component value is
  interval-valued.

- Backfill witness/NEGATIVE (added in this round, not compiled here;
  CI confirmation pending): `issue_price_anchor_witness` applies
  `issue_price_anchor` by name at `V = 10`, `N = 2`, `n = 2`, `π = 6`
  with both hypotheses checked;
  `issue_price_anchor_NEGATIVE_dropping_hn` drops the named hypothesis
  `hn : 0 < n` in the same model with `n = -1`, where the
  above-fair-price subscriber gain is `2`, not negative. Status stays
  PARTIAL; no label upgrade.

Definitions: `equityValue` (Stage 1197 `priceOf` of the enterprise
claim), `bookValue` (replacement-cost mark), `ownerClaim` (Stage 1126
`cashFlow` at state-contingent price). 14 declarations, each with
`#print axioms`.

## Built on

Stage 1126 `ComputeClaims` (`cashFlow`, `cash_flow`, `owner_return`,
`claims_conserve`, `claim_bears_demand`); Stage 1197
`StateContingentComputeClaims` (`priceOf`,
`claim_covariance_discount`, `state_prices_not_unique_incomplete`);
Stage 1189 `CorrelatedComputeShockLaw` (`cov`); `ForwardValuation`
(`value`, `value_fixed`, `value_unique`, `value_eq`, `dsum`,
`exists_unique_bounded`, `beta_one_no_bounded`); Stage 1165
`OperatorValueBounds` (`Val`, `totalStock`, `value_bounds`,
`book_value_overstates_after_wave`, `wave_loss_pos`,
`cheaper_vintage_worth_more`); Stage 1190
`StochasticComputeCapitalPolicy` (`grossReturnC`,
`no_statewise_return_equalisation`); Stage 1188
`ComputeTechnologyMarkovShocks` (`TechShock`); `MarkovStationary`
(`Law`); Stage 1208 `ComputeEquityIssueClearing` (`EquityIssue`,
`issuePrice`, `proceeds`, `issue_clears_at_pstar`). All
section-implicit citations supply named arguments.

## Supplied vs derived

Supplied: cash-flow process (state-contingent price `p`, hardware
price `q`, outflow rate `δh`, running cost `c`, stock `B`), state
prices or law `μ` with normalised marginal utility `g`, discount
contraction `β < 1`, vintage stocks and running costs, issue size and
price. Derived: equity value and fixed-point form, covariance
discount identity and sign, book–market gap, fair issue anchor and
signed transfer, return decomposition, both NEGATIVE boundaries.

## Corrections to the design

- Stage 1208 is imported. `equity_value_clears_issue` joins the
  derived value to its full-sale clearing theorem. Partial-sale and
  cash-short clearing at the derived value are not joined here.
- Stage 1189's `price_cov_bridge` is specialised to a single-asset
  CRRA price (`CorrelatedCRRA.priceC`) on a product state space, so
  it is not instantiated; the general-claim covariance identity of
  Stage 1197 `claim_covariance_discount` (proved from Stage 1189
  `cov`) is used, and the owner-claim covariance is reduced to
  `B * cov μ p g` directly.
- The design's stationary regression ("recovers the 1182/1186
  return-equalisation value") is stated as the capitalised constant
  cash flow `cf / (1 - β)` via `exists_unique_bounded` uniqueness,
  rather than importing the Stage 1182/1186 equilibrium objects;
  the equalisation content itself is carried by
  `return_decomposition`.
- `value_not_liquidity`'s funding leg is stated in its minimal exact
  form (zero cash funds no positive spend). The interval-valued leg
  is Stage 1197's exhibited pair.

## Not claimed

That market value equals book value after a wave (opposite proved);
that safe-rate discounting of expected cash flow values equity
(opposite proved); that positive value implies funding or liquidity
(opposite proved); that state prices or untraded-component values
are unique under incomplete markets (opposite proved); price
formation (Stages 1208/1213); any almost-sure statement; any number
about a real enterprise.

Manifest, lakefile and axiom-log entries follow CI confirmation.
