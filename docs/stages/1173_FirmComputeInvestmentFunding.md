# Stage 1173: Firm compute investment funded

Module: `formal/FirmComputeInvestmentFunding.lean`
Namespace: `FirmComputeInvestmentFunding`
Status: **PARTIAL**. Subscriptions are defined as allocated saving plus retained reserve. Allocation and reserve are supplied. Household choice is not derived. (11 audited declarations)

Stage 1147 derived compute investment and Stage 1149 gave one firm a dated
budget, but Stage 1140's subscriptions `S` were supplied and Stage 1130's
household saving was already allocated to goods capital. This stage states
the consolidated funding identity: goods investment plus compute investment
in money terms equals household saving plus retained operator cash, with no
external-funds term and no debt instrument anywhere in the identity.

## Results

- `funding_identity` (headline): summing Stage 1149's `budget_identity`
  over operators, with aggregate finance-in equal to the saving allocated to
  operators, aggregate cash unchanged across the date, and aggregate capex
  the compute bill, total investment equals saving plus aggregate retained
  operating cash (`retainedOf`: receipts and resale less operating lines and
  distributions).
- `subscriptions_defined_from_supplied_parts`: Stage 1140's `S` is allocated saving plus
  retained reserve; solvency is exactly construction, outside option and
  buffer fitting inside actual funds (`financeable_iff` through Stage 1149
  `financeable_budget`). `S` is derived, not supplied.
- `replacement_funded_iff`: capacity-preserving investment
  (`I_t = required t`, Stage 1150) is fundable iff
  `q * required t ≤ savings + retained - invGoods`; when actual investment
  is exactly funded, the funds gap against replacement is exactly
  `q * shortfall t`.
- `no_external_funds`: investment is bounded by saving plus retained cash;
  zero of both means zero investment of either kind.
- `distribution_crowds_out`: distributions up by `Δ` at fixed receipts,
  operating lines and saving lower retained cash and funded compute
  investment by exactly `Δ` each.
- `derived_investment_terms`: the identity at Stage 1130/1147 values —
  goods investment is `Kp (t+1)`, holdings sum to it (`capital_clears`),
  incomes exhaust output (`incomes_exhaust`), and `q * I_t` plus resource
  cost is derived spending `M_t` (`spending_split`).
- `unfunded_investment_impossible` (NEGATIVE): a plan above saving plus
  retained satisfies no funding identity, and ownership claims on the funds
  sum to exactly the funds (Stage 1126 `claims_conserve`), still below the
  plan.
- `unfunded_capex_insolvent` (NEGATIVE): capex taking dated outflows above
  opening cash plus inflows makes the Stage 1149 budget insolvent next date.
- `double_funded` (NEGATIVE): sizing investment against saving plus retained
  plus reserve overstates funds by exactly the reserve; the reserve is
  already inside retained cash (Stage 1149 `reserve_double_count`).

- `funding_identity_witness`: headline applied by name to one operator at
  date `0` (receipts `10`, finance-in `3`, operating lines `2 + 3 + 1`,
  distributions `1`, capex `6`, retained cash `3`), saving `5`, goods
  investment `2`, compute investment `6`;
  `funding_identity_NEGATIVE_dropping_hcash` (NEGATIVE) is the same
  operator with capex `5`, dropping only `hcash` (aggregate cash
  unchanged): cash rises by `1` and investment no longer exhausts saving
  plus retained cash. Backfill pair not compiled in this round; no CI
  verdict in evidence.

## Supplied vs derived

Supplied: allocation of saving between goods and compute capital (portfolio
choice is Stage 1182), distribution policy, prices, Stage 1149 budget lines.
Derived: total fundable investment, subscriptions `S`, replacement
fundability condition. Funds are ownership saving and retained earnings
only; no debt or interest term appears.

## Built on

Stage 1147 (`inv`, `resourceCost`, `spending_split`), Stage 1149 (`Budget`,
`budget_identity`, `financeable_budget`), Stage 1150 (`required`,
`shortfall`), Stage 1140 (`financeable_iff`), Stage 1126
(`claims_conserve`), Stage 1130 (`kap`, `capital_clears`,
`incomes_exhaust`). Stage 1169 (investment motive) is not imported: this
stage proves funding, not motive.

## Status and limits

PARTIAL: identity, defined subscriptions and fundability are closed, but the
saving allocation and distribution policy are supplied, no subscription
market clears (Stage 1207), and joint clearing is Stage 1174. The headline
consolidation assumes aggregate operator cash is unchanged across the date
and finance-in is exactly the allocated saving; relaxing either adds a
cash-change term to the identity rather than changing its content.

Compile status: the witness/NEGATIVE backfill above is not compiled in
this round and has no CI verdict in evidence. Manifest, lakefile and
axiom-log entries follow CI confirmation.

## Batch F hollow audit

PARTIAL funding identity. Allocated saving and retained reserve are supplied, and subscriptions are defined from them. Household allocation choice is OPEN. Subscriptions existential witness is defined sum, first conjunct rfl. Funding identity aggregation is substantive under supplied finance, cash and capex identifications.
