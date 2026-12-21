# Stage 1406: Open-economy productive equilibrium

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 18
(1402–1406), Stage 1406, milestone capstone: joint
equilibrium across multiple economies with trade, ownership
and cross-border financial claims. Landed base: least
foreign share, home-retained surplus, net foreign-exchange
condition (`ImportedCapital.share_star`, `home_retained`,
`nfx_pos_iff`, 814); money's price return and real wealth
identity (`EndogenousMoney.price_return`, `cons_id`); units
at stated value recover amount raised, par claims above
assets leave a holder short (`FinancingClaims.units_value`,
`par_trilemma`) — grep-verified in `formal/`. Separate
draft only; integrated in v2.32.
Neighbours 1402–1405 prose-cited only, not imported.

## Model

Two economies, one period. Home output, consumption,
investment, saving, asset value, profit in home currency;
foreign counterparts and all trade, capital, income, reserve
flows in foreign currency; nominal rate home per foreign.
Ownership = share of asset value and distributable profit
in each economy; no interest-bearing claim. Equilibrium =
stated clearing and mirror conditions checked at supplied
numbers, not solved for.

## Results

- `two_economy_goods_clearing`: each goods gap = output −
  consumption − investment − net exports in own currency;
  zero iff output = stated absorption; extra output raises
  gap exactly.
- `mirrored_trade_balances`: balances = exports − imports;
  mirrored exports/imports ⇒ foreign balance = −home
  balance, sum zero, home surplus iff foreign deficit.
- `capital_and_income_mirror`: home capital = inflow −
  outflow; foreign capital and net income components are
  negatives of home components; together sum to zero.
- `overall_balances_sum`: overall = trade + capital + net
  income each side; two overalls sum to two trade balances,
  hence zero under mirrored trade; home surplus iff foreign
  deficit then.
- `ownership_across_economies`: owned values sum to asset
  value in each economy; cross entitlements = cross share ·
  other profit; net position vs foreign value of
  foreign-owned home stake; equal stakes ⇒ zero.
- `parity_and_real_rate`: real rate = 1 iff nominal =
  parity, above/below 1 iff nominal above/below parity, at
  positive price levels.
- `savings_investment_and_net_lending`: saving −
  investment − net exports = 0 iff saving = investment +
  net exports, each economy in own currency; extra saving
  raises surplus exactly.
- `reserves_across_economies`: next reserves together =
  reserves together + overalls together, unchanged under
  mirrored trade; each next reserve ≥ 0 iff deficit within
  its reserve.
- `productive_ownership_reproduction`: retained = profit −
  cross entitlement = domestic share at full payment, each
  economy; retained + entitlement = profit; higher cross
  share raises entitlement.
- `joint_equilibrium_conditions`: zero gaps + mirrored
  trade + nominal at parity ⇒ output = absorption both
  sides, overalls sum zero, real rate 1, combined reserve
  unchanged.
- `scale_and_currency_units`: scaling both price levels
  leaves parity unchanged; home value of trade balance =
  rate · balance, sign preserved at positive rate;
  converting back returns foreign amount.
- `open_economy_productive_equilibrium` (headline): under
  clearing, mirror, parity conditions — both goods markets
  clear, trade and overall balances mirror, real rate 1,
  retained = domestic share, combined reserve unchanged,
  home overall surplus = foreign overall deficit; plus
  owned values sum and saving condition.

## NEGATIVE

- `both_surplus_NEGATIVE`: home 60−35 = 25, foreign
  45−35 = 10, sum 35 ≠ 0. Both cannot surplus against each
  other; one side's exports are the other's imports.
- `goods_gap_NEGATIVE`: output 900 vs consumption 600 +
  investment 300 + net exports 100 home ⇒ gap −100.
  Absorption beyond output ≠ equilibrium.
- `reserve_sum_NEGATIVE`: overalls 50 and 10 sum 60;
  reserves 90 + 70 = 160 would rise together to 220. In the
  mirrored layer combined reserve is unchanged.
- `entitlement_beyond_profit_NEGATIVE`: share 2/5 of profit
  200 entitles 80; payment 120 exceeds by 40, retained 80
  vs domestic share 120. Share of profit ≠ fixed payment.

## Witness (concrete)

Rate 4, prices 120/30, parity 4, real rate 1. Home output
1000, consumption 600, investment 300, exports 60, imports
35, trade 25, gap 0. Foreign output 500, consumption 400,
investment 125, exports 35, imports 60, trade −25, gap 0.
Capital inflow 50, outflow 30, income receipts/payments 20
each, overalls 45/−45. Reserves 90/70, next 135/25. Foreign
share home asset 2/5 of 1000, home share foreign asset 1/5
of 500, net position 0. Home profit 200, entitlement 80,
retained 120; foreign profit 100, entitlement 20, retained
80. Home saving 400, foreign saving 100. 21 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Output, consumption, investment each side | Goods gaps, absorption equalities |
| Exports, imports each side | Trade balances, mirror sum |
| Capital inflow/outflow, income flows | Capital/net income, overalls, sum |
| Rate, both price levels | Parity, real rate, converted balance |
| Cross shares, asset values, profits | Owned values, entitlements, retained |
| Saving each side | Saving-investment surpluses |
| Both reserves | Next reserves, combined reserve |

## Built on / not claimed / honest gaps

Built on `ImportedCapital` (814), `EndogenousMoney`,
`FinancingClaims`, cited as proved there; closes Milestone
18 as a checked set of joint conditions. Not claimed /
gaps: supplied numbers, not measured economies or predicted
equilibria; zero gaps and mirrored balances ≠ existence
theorem; unit real rate ≠ evidence parity holds; retained
share ≠ within-economy distribution claim; equilibrium
solved for with prices/rate/quantities as outcomes; many
economies, goods, sectors, supply chains; quantities
responding to real rate (1402); rate formation (1403);
settlement/repatriation mechanics (1404); sovereign and
currency risk when a balance cannot be paid (1405); stock
dynamics; empirical magnitudes; join to landed GE; no real
numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain claim — first full check is integration build +
axiom harvest. Main risks: `div_eq_iff`/`eq_div_iff`/
`lt_div_iff₀`/`div_lt_iff₀` parity forms with `nlinarith`
(as in 1403 draft); `mul_div_mul_left` and
`mul_div_cancel_left₀` argument forms in scale/units;
`nlinarith` on retained-profit bound; tuple indices in
joint conditions and headline (mirrored/overall/clearing
projections); named-argument citations (`ImportedCapital`
implicits, `EndogenousMoney.price_return`/`cons_id`
explicit binders, `FinancingClaims.par_trilemma` implicit
ι); import weight of `FinancingClaims`; `noncomputable
section` placement.
Audit: 1001 lines, 33 declarations, 33 qualified
`#print axioms` in declaration order, fields one per line,
clean token audit (no sorry/admit, no lambda, no tool
mentions).

## Headline witness fix

- `headline_witness`: the concrete witness record satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
Composition OPEN: `cited_open_economy_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

## Backfill check (witness/NEGATIVE pair)

- Pair already present, no formal edit this round: `witness_concrete`
  plus `headline_witness`, which states all seven hypotheses of the
  headline's first leg (both goods gaps zero, mirrored exports/imports,
  both price levels positive, nominal rate at parity) as conjuncts at
  `witnessSystem` and applies `open_economy_productive_equilibrium`
  by name for the last leg. Four NEGATIVEs present:
  `both_surplus_NEGATIVE`, `goods_gap_NEGATIVE`,
  `reserve_sum_NEGATIVE`, `entitlement_beyond_profit_NEGATIVE`.
- Label stays PARTIAL, not upgraded. Supplied two-economy numbers are
  concrete arithmetic, not an observed open-economy equilibrium.
- Audit count corrected above to the current formal file
  (1001 lines, 33 declarations, 33 qualified `#print axioms`).
- Not compiled in this round: no local compile was run; compile/CI
  verdict remains with the integration build and axiom harvest.
