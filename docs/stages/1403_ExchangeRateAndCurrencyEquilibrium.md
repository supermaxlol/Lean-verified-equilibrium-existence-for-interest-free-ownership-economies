# Stage 1403: Exchange rate and currency equilibrium

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 18
(1402–1406), Stage 1403: currency demand, exchange-rate
formation, alternative exchange-rate regimes. Landed base:
imported-hardware foreign-exchange surplus falls with
obsolescence/price, least foreign share, home-retained
surplus, net foreign-exchange condition
(`ImportedCapital.surplus_anti`, `share_star`,
`home_retained`, `nfx_pos_iff`, 814); money's price return
and real wealth identity (`EndogenousMoney.price_return`,
`cons_id`); reserve cover exactly at capacity reaching the
largest claim (`ReserveChoice.covers_iff`) — grep-verified
in `formal/`. stage integrated in v2.32 only; integrated in v2.32, no repo
edits or commits. Neighbours 1402 and 1404–1406
prose-cited only, not imported.

## Model

Two currencies, one basket. Nominal rate = home currency
per foreign unit. Parity rate = home price level / foreign
price level; real rate = rate · foreign prices / home
prices, so parity is exactly real rate 1. Receipts,
payments, reserves, intervention in foreign currency;
conversion multiplies by the rate and pays a fee share.
Peg and band are stated rates, not outcomes.

## Results

- `ppp_and_real_rate`: real rate = 1 iff nominal rate =
  parity; above/below 1 iff above/below parity, at positive
  price levels; deviation from parity exact.
- `currency_demand_and_supply`: excess demand = demand −
  supply each currency; zero iff equal, positive iff demand
  exceeds supply; excesses sum exactly.
- `conversion_and_fees`: converted = rate · amount; fee +
  net = converted; net positive iff fee share < 1 at
  positive converted value; converting back divides by rate.
- `trade_and_income_balance`: balance = export + income
  receipts − import − income payments; home value = rate ·
  balance, sign preserved at positive rate.
- `reserve_and_intervention`: next reserve = reserve +
  balance − intervention sales; ≥ 0 iff intervention −
  balance within reserve; sale proceeds exact.
- `peg_and_band`: in band iff two bounds; width exact;
  market rate at in-band peg is in band; two in-band rates
  differ by at most the width.
- `depreciation_and_competitiveness`: higher rate raises
  home import bill by rate increase · foreign import value,
  lowers foreign price of home basket.
- `pass_through`: home import price = rate · foreign price;
  rate/price changes move it by exact products, jointly
  with the cross term.
- `cross_rate_consistency`: cross rate = ratio of two
  third-currency rates; market = cross iff stated product
  equality; gap exact.
- `reserve_adequacy`: cover = reserve / imports; cover ≥
  stated multiple iff reserve ≥ multiple · imports.
- `scale_neutrality_currency`: scaling both price levels
  leaves parity unchanged; scaling rate and home prices
  leaves real rate unchanged; scaling rate alone scales it.
- `exchange_rate_and_currency_equilibrium` (headline):
  parity ⇒ unit real rate, zero excess demand ⇒ demand =
  supply, positive net conversion, balance sign preserved,
  intervention within reserve + balance, in-band peg.

## NEGATIVE

- `peg_beyond_reserve_NEGATIVE`: reserve 40, balance −10,
  intervention 50 ⇒ next reserve −20; sales exceed reserve
  + balance by 20.
- `parity_deviation_NEGATIVE`: prices 120/40, parity 3;
  rate 4 ⇒ real rate 4/3, deviation 1, while receipts 50
  vs payments 40 still balance +10. Deviation is a relative
  price, not a balance or free gain.
- `depreciation_deficit_NEGATIVE`: imports 40 cost 120 home
  at rate 3, 200 at rate 5; exports 50 converted at rate 3
  give 150 — home shortfall 50 despite foreign surplus 10.
  Conversion timing decides the home outcome.
- `band_breach_NEGATIVE`: band 14/5–16/5, peg 3, market
  7/2 outside; breach 3/10, deviation from peg 1/2.

## Witness (concrete)

Prices 120/40, parity 3, nominal rate 3, real rate 1.
Home money demand/supply 500/500, foreign 200/180, excess
20. Exports 50, imports 40, income receipts 20, payments
8, balance 22 foreign / 66 home. Reserve 90, intervention
5, next reserve 107. Band 14/5–16/5, width 2/5, peg 3.
Fee share 1/100 on converted exports 150: fee 3/2, net
297/2. Third-currency rates 6/2, cross rate 3. Reserve
cover 9/4. 20 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Price levels, nominal rate | Parity/real rates, deviation |
| Money demand/supply each currency | Excess demands |
| Export/import, income receipts/payments | Balance both currencies |
| Reserve, intervention sales | Next reserve, sale proceeds |
| Band bounds, peg, fee share | Width, deviation, fee, net |
| Third-currency rates, cover multiple | Cross rate, gap, reserve cover |

## Built on / not claimed / honest gaps

Built on `ImportedCapital` (814), `EndogenousMoney`,
`ReserveChoice`, cited as proved there. Not claimed /
gaps: prices, rates, demands, flows supplied, not measured
parities or predicted rates; unit real rate is accounting
at supplied prices, not evidence PPP holds; zero excess
demand at supplied demand/supply ≠ market-clearing theorem;
peg defended within reserves ≠ credible/desirable peg;
currency demand derived from agents; rate formation as
market-clearing outcome; expectations/risk premia/order
flow; regimes compared as equilibria; cross-border
ownership/settlement (1404), sovereign/currency risk
(1405), open-economy equilibrium (1406), trade quantities
responding to real rate (1402), join to landed GE; no real
numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain claim — first full check is integration build +
axiom harvest. Main risks: `div_eq_iff`/`eq_div_iff`/
`lt_div_iff₀`/`div_lt_iff₀` forms in parity and cross rate;
`nlinarith` closing the parity product equalities;
`field_simp` with only `0 < rate` hypotheses in conversion
back, reserve cover and scale neutrality (and a following
`ring` if `field_simp` closes the goal); `mul_div_mul_left`
argument order; tuple indices in headline; named-argument
citations (`ImportedCapital` implicits,
`EndogenousMoney.price_return`/`cons_id` explicit binders
passed by name, `ReserveChoice.covers_iff` implicits);
import weight of `EndogenousMoney`; `noncomputable
section` placement.
Audit (recounted 2026-12-21, plain read only, not
compiled in this round): 30 declarations, 30 qualified
`#print axioms`, fields one per line. Earlier line count
removed as stale after the headline-witness addition.

## Headline witness fix

- `headline_witness` present, applying
  `exchange_rate_and_currency_equilibrium` by name at
  `witnessSystem` for its parity leg only: the stated
  conjuncts are the two positive price-level hypotheses,
  nominal rate = parity rate, and the resulting real
  rate = 1. It does not state or discharge the hypotheses
  of the headline's other legs; the earlier claim that it
  satisfies every headline hypothesis was overstated and
  is corrected here. Four NEGATIVEs present as listed.
- Label stays PARTIAL, not upgraded. OPEN gaps stay as
  stated above. Not compiled in this round.
Composition OPEN: `cited_currency_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.
