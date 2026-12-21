# Stage 1149: ComputeFirmBudgetPath (The compute firm budget path)

File: [`formal/ComputeFirmBudgetPath.lean`](../../formal/ComputeFirmBudgetPath.lean) (18 audited declarations; imports `ComputeAssetRegister`, `ComputeCapitalTransition`, `ComputeProjectFinanceability`, `ComputeClaims`, `GridCapacityInvestment`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

The dated money account for the compute firm. Each date cash moves by receipts, resale proceeds and new finance in, less input cost, wages, maintenance, capex and distributions out; the replacement reserve is a sub-account inside cash, earmarked by reserve-in and drawn to pay capex. Input cost is the non-labour input payments over Stage 1135's input set, with wages and maintenance as separate lines outside it. Supplied: every dated flow line, opening cash and reserve, owner shares, prices, and the distribution and reserve policies. Derived: cash and reserve paths, free cash, solvency, and the funding conditions below.

**Results.**

* budget_identity, horizon_accounting: the dated identity, telescoping over any horizon — closing cash plus cumulative outflows equals opening cash plus cumulative inflows.
* reserve_step, reserve_accounting, reserve_integrity: the reserve reconciles, and under validity plus earmarking no faster than net cash arrives, 0 <= reserve t <= cash t at every date.
* solvent_iff_cumulative, cashSafe_range', cashSafe_bridge, financeable_budget: solvency is opening cash covering the maximum cumulative deficit; Stage 1140's opaque net-cash list is now constructed from named budget lines, so its financeability criterion (subscriptions covering construction, outside option and buffer) applies to the itemised firm.
* distributions_bounded: solvency through the next date bounds the distribution; the total splits to owners by supplied shares (Stage 1126).
* capex_funded: capex at Stage 1147's derived investment plus the resource-cost lines absorb exactly derived spending M_t; capex buys exactly the register's additions (Stage 1148); the stock is maintained exactly when capex equals the money value of total outflow.
* reserve_covers_replacement: with reserve-in set to the dated replacement need q * (wear + retired + resold) and draws paying capex, the reserve stays non-negative exactly when cumulative capex is covered by opening reserve plus cumulative need.
* receipts_absorbed: at Stage 1135 competitive prices receipts equal input payments and equal spending, so distributions and capex cannot also be funded from receipts.
* payout_unfunds_path (NEGATIVE): distributing the whole operating surplus each date while replacement capex recurs makes cash fall by at least the capex floor each date; solvency fails in finite time.
* reserve_double_count (NEGATIVE): cash + reserve overstates spendable funds by exactly the reserve, and a distribution sized against cash + reserve leaves closing cash at -reserve.
* one_date_specialisation: one date with the Stage 1126 lines is Stage 1126's cash flow after reserve.

* `reserve_integrity_witness`: witness applying `reserve_integrity` by name to a constant-flow budget (receipts `10`, input cost `2`, wages `2`, maintenance `1`, capex `3`, distributions `1`, other flows `0`, opening cash `5`, opening reserve `2`); `reserve_integrity_NEGATIVE_dropping_hv` (NEGATIVE) is the same budget with opening reserve `7` against opening cash `5`, dropping the single named hypothesis `hv : b.Valid`: the earmarking step `hstep` still holds, yet the reserve exceeds cash at date `0`. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stages 1147, 1148, 1126, 1140, 1141, 1135.

Status: **PARTIAL**. The identity, solvency characterisation and negative boundaries are proved for the stated budget, but revenue, prices, wages and the distribution and reserve policies are supplied and no equilibrium is derived; the firm-budget equilibrium third of the objective waits for Stages 1155 and 1212.

## Not claimed

Revenue recognition from events (Wave 8). Subscription demand derived from household choice (Stage 1207). Replacement or distribution policy choice (Stages 1150, 1212). Operator dispatch behind receipts (Stages 1153-1155). Any equilibrium price or wage. Any number about a real economy.
