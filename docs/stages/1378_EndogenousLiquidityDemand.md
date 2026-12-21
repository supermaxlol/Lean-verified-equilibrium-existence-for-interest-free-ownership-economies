# Stage 1378: Endogenous liquidity demand

**Status: PARTIAL.** Roadmap 1367–1416, Stage 1378: why
households and firms demand liquid balances and transaction
services. The landed base has money held in equilibrium and
taxed by money growth (`EndogenousMoney.balances_anti`,
`young_balances`, `own_money`), precautionary saving under
risk (`CRRAPrecaution.precautionary`), and worst-case reserve
coverage (`ReserveChoice.covers_iff`, `best_worst_case`).
Grep of `formal/` for liquid/transaction/precautionary finds
those legs but no stage deriving liquidity demand from its
motives. This stage derives it: settlement float plus
expected-shock provisioning gives need; quadratic shortage
cost against the opportunity cost of holding (productive
return forgone, not interest) gives demand strictly below
need. stage integrated in v2.32 only; integrated in v2.32, not compiled
locally (no local Lean toolchain/oleans), no compile claim.
Neighbouring stages prose-cited only, not imported.

## Model

`LiquidityEconomy`: `householdTransactions`,
`firmPayments` (wages/inputs due before revenue),
`householdIncome`, `firmRevenue`, `settlementLag`,
`serviceEfficiency`, `shockProbability`, `shockExposure`,
`shortagePenalty` k, `opportunityCost` r, `transactionFee`.
Transactions need for volume T: `lag·T/efficiency`.
Precautionary need: `p·X` (expected shock, not worst case).
Need N = sum per sector. Cost of holding m against N:
`r·m + (k/2)(N−m)²` (quadratic chosen for exact algebra; no
empirical claim).

## Results

- `need_decomposition`: need = transactions + precautionary
  per sector, positive under positive primitives;
  firm−household need gap = `lag·(firmPayments −
  householdTransactions)/efficiency`.
- `optimal_balance`: cost completes the square around
  `m* = N − r/k`, unique global minimiser; minimised cost
  `rN − r²/(2k)`; marginal shortage penalty avoided
  `k(N−m*) = r` exactly.
- `demand_positivity_and_gap`: demand < need both sectors,
  uncovered gap exactly `r/k` each; demand > 0 iff
  `r < kN`; aggregate = total need − `2r/k`. Partial
  coverage is the optimum.
- `comparative_statics`: demand rises with volumes (by
  `lag·Δ/efficiency`), lag, shock probability, exposure,
  penalty; falls with opportunity cost (by `Δ/k`) and with
  better payment technology.
- `transactions_constraint`: balances at transactions need
  settle exactly the volume; below it, settleable volume is
  capped below it (cash-in-advance backwards); velocity·m =
  volume, lower demand at fixed volume = higher velocity.
- `transaction_services`: service use `T/efficiency`,
  spending fee×use; better technology cuts use, spending
  and balances (substitutes); fee rise raises spending
  proportionally; doubling efficiency halves transactions
  need, cuts demand by half the old transactions need and
  minimised cost by `r·transactionsNeed/2` — adoption
  worthwhile iff adoption cost below that saving.
- `precautionary_coverage`: `pX < X` for p<1; coverage =
  demand/X; full coverage iff `N − r/k ≥ X`.
- `aggregate_and_supply`: aggregate = sector sum; aggregate
  velocity × aggregate demand = total volume; supply above
  demand = positive excess; holding excess above demand
  raises cost by `(k/2)·excess²`. Supply ≠ demand.
- `household_firm_asymmetry`: demand gap = need gap (common
  `r/k` cancels); larger payment volume demands more by the
  exact amount; liquidity ratios in (0,1) when demand
  positive and below income/revenue. Working capital is the
  same demand at larger volume.
- `cited_liquidity_legs_beside_headline`: `EndogenousMoney.balances_anti`
  (named args γ/β/G/μ/μ′/e1/e2/m/m′), `young_balances`,
  `own_money` (M0/N0/G/μ/m named, `Mstock`/`Npop`/`price`/
  `ret` qualified), `ReserveChoice.covers_iff`/
  `best_worst_case` (Lmax/C/T/I named, `covers` qualified),
  `CRRAPrecaution.precautionary` (γ/β/R/p/ρ named,
  `CRRAValueIteration.Hyp`, `CRRAVerification.sstar`,
  `CRRAPrecaution.sure` qualified), cited whole.

## NEGATIVE

- `need_is_not_demand_NEGATIVE`: full-need holding costs
  `r²/(2k)` more than optimum; if `r ≥ kN`, formula demand
  ≤ 0 and zero balances minimise cost over m ≥ 0 despite
  positive need. Need does not imply demand.
- `technology_does_not_eliminate_NEGATIVE`: at every finite
  efficiency demand > `pX − r/k`; positive at every finite
  efficiency when precautionary motive exceeds the gap.
  Cashless payments ≠ liquidity-free economy.
- `optimal_balances_do_not_fully_insure_NEGATIVE`: need ≤ X
  ⇒ demand < X, coverage < 1, uncovered shortfall > 0.
  Optimal liquidity is partial insurance.
- `fee_does_not_move_demand_NEGATIVE`: demand identical at
  any fee in this model; cheaper services alone release no
  balances, only more efficient ones do. Proved model limit.

## Witness (concrete)

Household transactions 40, firm payments 60, income 80,
revenue 120, lag 1/2, efficiency 1, p=1/5, X=50, k=2, r=2,
fee 1/20. Transactions needs 20/30, precautionary 10, needs
30/40, demands 29/39 (gap 1 each), aggregate 68, minimised
costs 59/79 vs 60 at full household need and 900/1600 at
zero, service use 40/60 costing 2/3, velocities 40/29 and
20/13, coverage 29/50 and 39/50, ratios 29/80 and 13/40,
doubled efficiency: household demand 19, cost 39 (saving
20), opportunity cost +2: demand 28, supply 100: excess 32.
Headline positivity hypotheses discharged in the statement.
`witness_concrete` exhibits all.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Volumes, income/revenue scales | Transactions/precautionary need split |
| Settlement lag, service efficiency | Optimal balance, uniqueness, min cost |
| Shock probability and exposure | Partial coverage, exact gap `r/k` |
| Quadratic shortage form, penalty k | Positivity threshold `r < kN` |
| Opportunity cost r, fee | All comparative statics |
| Landed money/precaution/reserve legs | Cash-in-advance cap; velocity |
|  | Service use/spending; adoption price |
|  | Coverage; aggregate; excess cost |
|  | Household–firm asymmetry; 4 NEGATIVEs |

## Built on / not claimed / honest gaps

Built on `EndogenousMoney`, `CRRAPrecaution`,
`ReserveChoice` (landed, grep-verified in `formal/`), cited
as proved there. Not claimed / gaps: GE price of liquidity
(r supplied, not solved from ownership return or money
growth); heterogeneous agents; inventory lot-sizing /
square-root rule; credit lines/overdrafts as substitutes;
inside money/deposits; ownership-linked liquid assets;
dynamic buffer-stock income risk; join to landed GE; any
optimal money-supply/payment/reserve policy or real-economy
number. Fee irrelevance and partial insurance are
inside-model statements.

CI risk: stage integrated, integrated in v2.32; integration build
+ axiom harvest are first full compiler check. Main risks:
`div_lt_div_iff₀`/`div_le_iff₀`/`le_div_iff₀`/`lt_div_iff₀`
forms and argument order; `sq_le_sq'` argument form in the
corner NEGATIVE; `field_simp`+`ring` on square-completion
and structure-update `show` steps (comparative statics,
adoption, asymmetry); cited-bundle restatements matching
sources exactly (especially `precautionary` with qualified
`sstar`/`sure`/`Hyp`, and `balances_anti`/`IsEq`); witness
`norm_num` over structure updates. File is 1,123 lines,
slightly over the ~700–1,000 target, mostly statement
width; no content padding.

Fix note. New `liquidity_headline` joins need, optimal balance and demand gap legs. `headline_witness` applies it. `headline_NEGATIVE` drops positive opportunity cost. Status stays PARTIAL. OPEN: endogenous shock exposure and lag.
Composition OPEN: `cited_liquidity_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL. Count check (this backfill round, not compiled locally): 39 declarations, 39 qualified `#print axioms`, count-matched; `headline_witness` applies `liquidity_headline` by name and `headline_NEGATIVE` is the same witness model with `opportunityCost := -2`, dropping `0 < opportunityCost`.
