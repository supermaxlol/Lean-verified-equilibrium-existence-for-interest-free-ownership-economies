# Stage B3: EscReplacementAndDistribution — reserve first, owners last

**Status: PARTIAL.** The milestone theorem is closed under its stated hypotheses,
but prices, metering, admission, the reserve policy shape and ownership shares are
supplied, the buyer is assumed to pay what settles, and settlement is not truth
without the Stage 1143 audit condition. Integrated in the integrated library, compiled in the library; CI compiles the integrated library.

## What is proved

Stage B1 derived dated receipts from recognised-and-settled activity; Stage B2 put
those receipts into the firm budget and derived financeability from settled
activity. This stage closes the chain: settled receipts fill the replacement
reserve before owners are paid, replacement capex is the money value of Stage
1150's required replacement, and distributions come only from free cash after the
reserve obligation and the buffer for later bills.

The reserve policy is a stated rule, not an optimisation. `topUp` is the top-up
shape — earmark the smaller of available free cash and the uncovered obligation —
and `ReserveFirst` is the exact-obligation form used in the headline: each date
the reserve is earmarked exactly the required replacement spend, draws pay exactly
capex, capex is exactly that spend, and no finance arrives after construction.

- `topUp_bounds`: the top-up rule is non-negative, bounded by available free cash
  and by the uncovered obligation, and equals whichever is smaller.
- `esc_net_operating`, `cumulative_net`: with no resale or finance-in, dated and
  cumulative net cash are operating surplus from settled receipts less replacement
  capex less distributions.
- `replacement_funded_from_receipts` (headline): under the reserve-first policy,
  with investment meeting Stage 1150's requirement each date and cumulative
  operating surplus covering cumulative replacement capex and distributions net of
  opening cash at every date, the project is solvent through the horizon, capacity
  is maintained at every date, and the reserve returns to its non-negative opening
  level at every date. The sinking fund is filled by settled receipts, not supplied
  rent.
- `sinking_fund_from_receipts`: the constant case is Stage 1141's sinking fund with
  rent identified as constant operating surplus from settled receipts; a cycle
  whose surplus covers its replacement needs no buffer.
- `distributions_only_free`: a distribution bounded by free cash after the reserve,
  less the buffer for later net flows, is at most free cash, splits by shares,
  pays each owner a non-negative amount, and leaves every later bill affordable
  (Stages 1144, 1140).
- `payout_before_reserve_unfunds` (NEGATIVE): distributing the whole operating
  surplus each date while replacement capex recurs drives cash down by at least
  the capex floor per date and breaks solvency in finite time (Stage 1149); in
  cycle form the buffer needed is the full replacement every cycle (Stage 1141
  `payout_unfunds`). Recognition does not rescue a payout policy that starves
  replacement.
- `obsolescence_not_covered_by_receipts_reserve` (NEGATIVE): after a shock that
  cuts net rent per unit below replacement upkeep, no start is sustainable (Stage
  1139 `obsolete_unsustainable`) even with receivables exactly zero at every date,
  while the reserve still maintains quantity (Stage 1138) and owners bear the value
  loss by share (Stage 1144). ESC integrity does not insure technology risk.
- `deterrence_condition_for_truth`: if `price ≤ a * F` a false job does not profit
  (Stage 1143); if `a * F < price` false-job gains are unbounded, and a certified
  false job that settles contributes exactly `price` to receipts (Stage B1
  `false_job_funds`). The bridge proves settlement-financed, and
  settlement-financed plus deterred; never work-financed outright.
- `esc_project_milestone` (capstone): dated book, budget lines, reserve-first
  policy, investment meeting the requirement and the cumulative receipts condition
  give solvency, maintained capacity, a non-negative reserve, distributions only
  from free cash by share, and financeability exactly when construction, outside
  option and buffer fit inside subscriptions — which, solvency being proved, they
  do. Composition of B1–B3 with Stages 1140 and 1144.

## Built on

Stage B1 (`receipts`, `receivables`, `false_job_funds`), Stage B2 (`escBudget`,
`esc_net`, `financeable_from_activity`), Stage 1149 (`Budget`, `net`, `cash`,
`reserve`, `freeCash`, `Solvent`, `solvent_iff_cumulative`, `reserve_accounting`,
`payout_unfunds_path`), Stage 1150 (`required`, `trichotomy`), Stage 1141
(`sinking_fund`, `payout_unfunds`), Stage 1144 (`dividends_by_share`,
`losses_by_share`), Stage 1143 (`false_job_unprofitable`, `underaudit_profits`),
Stage 1138 (`reserve_not_insurance`), Stage 1139 (`obsolete_unsustainable`),
`FormationLedgerCore` (`bufferNeeded`, `CashSafe`, `buffer_nonnegative`).

## Not claimed

Governance choice of price, penalty or fee (Stage 1145), optimising the reserve
policy, unequal-patience dynamics, stochastic receipts, multi-buyer books, or any
number about a real economy. The exact-obligation `ReserveFirst` form is the
policy hypothesis; the `topUp` rule shape is proved bounded but the headline is
not stated for every top-up path — a reserve that can only earmark what free cash
allows needs the cumulative condition to bind date by date, which is what the
headline assumes.

## Next

Milestone B is assembled: completed work, recognised claim, settled receipt,
project cash, investment, replacement, distributions from free cash. Wave 8
generalises the chain (multi-buyer books, buyer budgets, settlement-unit dynamics)
citing B1–B3 as the compute instance.
