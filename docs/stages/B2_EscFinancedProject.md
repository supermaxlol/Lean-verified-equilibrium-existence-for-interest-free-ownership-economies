# Stage B2: EscFinancedProject — receipts enter the firm budget

**Status: PARTIAL.** Financeability is derived from recognised-and-settled activity,
but prices, costs and construction subscriptions are supplied, the buyer is assumed
to pay what settles, and settlement is not truth (a certified false job funds the
project identically to a real one, Stage B1 `false_job_funds`; joining financeability
to truth needs the Stage 1143 audit deterrence condition). Integrated in the integrated library, compiled in the library;
CI compiles the integrated library.

## What is proved

Stage B1 derived dated receipts from recognised-and-settled activity; Stage 1149 gave
the firm a dated budget whose receipts line was still supplied. This stage
instantiates that line: `escBudget` is Stage 1149's `Budget` with receipts replaced
by B1's derived series. No buyer escrow pre-funding is assumed; settlement risk stays
visible as the receivables gap. Receipts may be negative, so the ESC budget need not
satisfy `Budget.Valid`; no theorem assumes it.

- `esc_budget_identity`, `esc_net`: cash and net flow are settled receipts plus
  resale and finance-in less all cost lines. Owed-but-unsettled amounts do not
  appear; there is no other inflow.
- `financeable_from_activity` (headline): with opening cash `S - (K + R)` and no
  finance-in after construction — subscriptions fund construction only — solvency
  over any horizon holds iff `K + R + bufferNeeded (net path) ≤ S`, the net path
  built from settled receipts. The buffer is the maximum cumulative deficit of
  recognised-and-settled activity (Stage 1140's criterion through Stage 1149's
  bridge).
- `bufferNeeded_antitone`: pointwise smaller net flows need a weakly larger buffer.
- `recognition_lag_costs_buffer`, `recognition_lag_strict`: delaying a receipt by
  one date weakly raises the required buffer, and by exactly the amount delayed when
  the delayed date is the binding deficit. Settlement speed is a financing cost with
  an exact price in extra subscriptions.
- `bufferNeeded_ge_of_losses`: losing at least `s` every date needs buffer at least
  `n * s` over `n` dates.
- `unrecognised_cannot_fund` (NEGATIVE): nothing ever recognised ⇒ receipts exactly
  zero however much work was completed (Stage B1), so unavoidable outflows of at
  least `s > 0` per date exhaust every fixed opening cash in finite time and the
  buffer grows at least linearly. Physical productivity without recognition is
  financially inert.
- `receivables_overstate` (NEGATIVE): booking owed increments instead of settled
  receipts overstates cash at `T` by exactly `receivables T - receivables 0`; if
  that growth exceeds owed-basis cash, the project is insolvent on the settled basis.
- `competitive_receipts`: at full settlement, receipts `p * B`, capex `q * δh * B`,
  operating cost `c` give Stage 1126's `cashFlow` net each date; at the competitive
  price `p = q * (δh + ρ)` with `c = 0`, net is the owners' surplus `q * ρ * B`, no
  buffer is needed, and financeability reduces to `K + R ≤ S`. The earlier
  competitive results are recovered as the full-recognition, instant-settlement
  special case, cited not re-proved.

## Built on

Stage B1 (`DatedBook`, `receipts`, `receivables`, `owed_increment_eq`,
`unrecognised_unpaid`), Stage 1149 (`Budget`, `budget_identity`,
`financeable_budget`), Stage 1140 (`buffer_nonneg_path`, `nonnegative_replicate_no_buffer`
regime, `no_reserve_forever` shape), Stage 1126 (`cashFlow`, `cash_flow`),
`FormationLedgerCore` (`bufferNeeded`, `CashSafe`, `safe_iff_buffer`). Capex policy
is a supplied budget line here; binding it to Stage 1147's derived investment is
Stage 1149's `capex_funded`, cited at integration if wanted.

## Not claimed

Price formation, the buyer-side budget, that subscriptions are chosen by households,
governance of price or penalty, replacement-reserve and distribution policy (Stage
B3), or any number about a real economy.

## Next

B3 fills the replacement reserve first from settled receipts and distributes only
free cash to owners by share, assembling the full chain: completed work, recognised
claim, settled receipt, project cash, investment, replacement.
