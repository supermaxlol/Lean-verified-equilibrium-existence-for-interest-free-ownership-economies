# Stage 1404: Cross-border ownership and settlement

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 18
(1402–1406), Stage 1404: international ownership claims,
investment flows, settlement, repatriation. Landed base:
distribution rule pays exactly its total, waterfall pays
smaller of pool and claims
(`DynamicSettlement.distribution_total`, `waterfall_total`);
units at stated value recover amount raised, par claims
above assets leave a holder short
(`FinancingClaims.units_value`, `par_trilemma`); least
foreign share, home-retained surplus, net foreign-exchange
condition (`ImportedCapital.share_star`, `home_retained`,
`nfx_pos_iff`, 814) — grep-verified in `formal/`. Separate
draft only; integrated in v2.32.
Neighbours 1402, 1403, 1405–1406 prose-cited only, not
imported.

## Model

One home asset partly owned abroad, one foreign asset
partly owned at home, one period of flows. Home asset and
profit in home currency, foreign asset and flows in foreign
currency, nominal rate converts. Ownership = share of value
and of distributable profit; no interest-bearing claim —
shares, entitlements, withholding levy, settlement,
reserves.

## Results

- `ownership_shares_and_value`: foreign/domestic-owned
  values = share/complement · asset value, sum to it;
  non-negative at share in [0,1]; higher share raises
  foreign-owned value.
- `profit_entitlement_and_repatriation`: entitlement =
  share · profit; retained = profit − repatriation;
  repatriation within entitlement leaves ≥ domestic share
  retained, full repatriation leaves exactly it.
- `withholding_and_net_repatriation`: levy + net =
  repatriation; net positive iff levy rate < 1 at positive
  repatriation; higher rate lowers net exactly.
- `investment_flows`: capital balance = inflow − outflow;
  sign/zero comparisons exact; gross flows sum; extra
  inflow raises balance exactly.
- `balance_of_payments`: overall = trade + capital + income
  receipts − repatriation (foreign), no residual; surplus/
  deficit comparisons exact.
- `settlement_finality`: shortfall = due − paid, zero iff
  paid in full, positive iff paid short; fee + net received
  = paid; overpayment = negative shortfall of the excess.
- `reserve_and_repatriation_capacity`: next reserve =
  reserve + overall balance; ≥ 0 iff deficit within
  reserve; repatriation within reserve + receipts covered.
- `ownership_abroad_and_net_position`: home-owned value
  abroad and income entitlement = share abroad · foreign
  asset/profit; net position vs foreign value of
  foreign-owned home stake; equal stakes ⇒ zero.
- `control_threshold`: foreign share above/below 1/2 leaves
  domestic share below/above 1/2; equal at 1/2; shares sum
  to 1.
- `transfer_limit`: repatriation foreign ≤ limit iff
  repatriation home ≤ limit · rate at positive rate; excess
  converts exactly.
- `valuation_and_exchange_rate`: foreign value of stake =
  share · asset / rate; higher rate lowers it, home value
  unchanged; converting back returns home value.
- `cross_border_ownership_and_settlement` (headline):
  values sum to asset, retained ≥ domestic share, positive
  net repatriation, overall = four components, zero
  shortfall when paid in full, reserve solvency, domestic
  majority below half foreign share, transfer limit.

## NEGATIVE

- `repatriation_beyond_profit_NEGATIVE`: share 2/5 of
  profit 200 entitles 80; repatriation 120 exceeds by 40,
  retained 80 vs domestic share 120. Ownership entitles a
  share of profit, not a fixed payment beyond it.
- `settlement_shortfall_NEGATIVE`: due 50, paid 30,
  shortfall 20; fee 1/100 on paid = 3/10, net received
  297/10, below due by 203/10. Part payment ≠ finality.
- `reserve_drain_NEGATIVE`: trade −20, capital −10, income
  5, repatriation 35 foreign ⇒ overall −60; reserve 40 →
  −20. Combined balance drains the reserve.
- `transfer_limit_breach_NEGATIVE`: repatriation 160 home
  at rate 4 = 40 foreign vs limit 30, excess 10 foreign /
  40 home, though share 2/5 of profit 400 entitles 160.
  Entitlement ≠ permission to transfer.

## Witness (concrete)

Home asset 1000, foreign share 2/5, foreign-owned 400,
domestic-owned 600. Profit 200, entitlement 80,
repatriation 80 home / 20 foreign at rate 4, retained
120. Withholding 1/10: levy 8, net 72. Exports 60,
imports 40, trade balance 20; inflow 50, outflow 30,
capital balance 20. Foreign asset 500, home share abroad
1/5, home-owned abroad 100, profit abroad 100, income
receipts 20. Overall balance 40, reserve 90, next 130.
Settlement due/paid 25, shortfall 0, fee rate 1/100, net
received 99/4. Transfer limit 30. Net position 0.
20 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Asset value, foreign share, profit | Owned values, entitlement, retained |
| Nominal rate, repatriation home | Repatriation foreign, stake value foreign |
| Withholding/fee rates | Levy, net repatriation, settlement fee/net |
| Exports/imports, inflow/outflow | Trade, capital, overall balances |
| Reserve, settlement due/paid | Next reserve, shortfall |
| Foreign asset, share abroad, profit abroad | Value/income abroad, net position |
| Transfer limit, savings, receipts | Limit excess both currencies, cover |

## Built on / not claimed / honest gaps

Built on `DynamicSettlement`, `FinancingClaims`,
`ImportedCapital` (814), cited as proved there. Not
claimed / gaps: shares, values, profit, flows supplied,
not measured positions or predicted flows; entitlement
share of supplied profit ≠ guaranteed return; settlement
paid in full ≠ legal finality in any payment system;
majority share as stated ≠ actual control/voting rights;
many assets/owners/jurisdictions, beneficial-ownership
chains; flows and valuation as equilibrium outcomes; legal
enforceability; rate formation (1403), sovereign/currency
risk and transfer restrictions as policy (1405),
open-economy equilibrium (1406), stock dynamics as flows
accumulate, join to landed GE; no real numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain claim — first full check is integration build +
axiom harvest. Main risks: `nlinarith` on entitlement/
retained and withholding bounds; `div_le_iff₀`/
`lt_div_iff₀` forms in transfer limit; `field_simp` with
only `0 < rate` in conversion back and valuation;
`div_le_div_of_nonneg_left` argument order; tuple indices
in headline; named-argument citations
(`DynamicSettlement.distribution_total` implicit ι/x,
`FinancingClaims.par_trilemma` implicit ι,
`ImportedCapital` implicits); `GovernanceComparison.mix`
reached transitively through `DynamicSettlement` (as in
Stage 1379 draft); import weight of `FinancingClaims`;
`noncomputable section` placement.
Audit (recounted 2026-12-21, plain read only, not
compiled in this round): 31 declarations, 31 qualified
`#print axioms`, fields one per line. Earlier line count
removed as stale after the headline-witness addition.

## Headline witness fix

- `headline_witness` present, applying
  `cross_border_ownership_and_settlement` by name at
  `witnessSystem` for its retained-profit leg only: the
  stated conjuncts are repatriation ≤ foreign profit
  entitlement, and the resulting domestic share ≤ retained
  profit. It does not state or discharge the hypotheses
  of the headline's other legs; the earlier claim that it
  satisfies every headline hypothesis was overstated and
  is corrected here. Four NEGATIVEs present as listed.
- Label stays PARTIAL, not upgraded. OPEN gaps stay as
  stated above. Not compiled in this round.
Composition OPEN: `cited_ownership_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.
