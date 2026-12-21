# Stage 1379: Payment media and settlement equilibrium

**Status: PARTIAL.** Roadmap 1367–1416, Stage 1379: how
payment instruments are issued, accepted, circulated and
settled. The landed base has settled totals paying out
exactly (`DynamicSettlement.distribution_total`,
`waterfall_total`), money balances held and worth their
return (`EndogenousMoney.young_balances`, `own_money`), and
worst-case reserve coverage (`ReserveChoice.covers_iff`).
Grep of `formal/` for payment/acceptance/netting finds no
stage deriving the payment medium as an equilibrium object.
This stage derives it, keeping unit of account (face one),
means of settlement (acceptance, circulation, netting,
finality) and financing (productive backing whose return
funds the issuer) apart. stage integrated in v2.32 only; not
integrated, not compiled locally (no local Lean
toolchain/oleans), no compile claim. Neighbouring stages
prose-cited only, not imported.

## Model

`PaymentEconomy`: `paymentVolume` T (gross obligations),
`nettingShare` q, `turnoverRate` v, `acceptanceBenefit` b,
`acceptanceCost` c, `issuerRisk` θ, `recoveryRate` ρ,
`reserveBacking` R, `settlementLag` ℓ, `settlementFee` f,
`operatingCost` o, `backingReturn` r_b. Expected loss per
unit face: `θ(1−ρ)`; value `1−θ(1−ρ)`. Acceptance payoff at
share a: `b·a − c − θ(1−ρ)` (linear network benefit chosen
for exact threshold algebra; no empirical claim). Settled
volume `a·M·v` for stock M; net obligations `(1−q)T`.

## Results

- `value_and_discount`: value = `(1−θ)+θρ`, discount exactly
  `θ(1−ρ)`, value in [0,1] for θ,ρ in [0,1], par iff θ=0
  or ρ=1, positive value if θ<1.
- `acceptance_threshold`: payoff = `b(a−threshold)`,
  threshold `(c+θ(1−ρ))/b`; accepting pays iff a above
  threshold; threshold interior iff `0<c+loss<b`; payoff at
  0 is `−(c+loss)`, at 1 is `b−c−loss`.
- `acceptance_equilibria`: zero, full and interior-threshold
  acceptance are all equilibria at identical fundamentals
  when `0<c+loss<b`. Circulation is selected, not implied.
- `circulation_and_required_stock`: required stock
  `T/(a·v)` settles exactly T; settled volume scales in
  a/M/v; doubling acceptance halves required stock; stock
  falls in turnover and acceptance.
- `netting_and_settlement_liquidity`: net + saving = T;
  net < T iff q>0; net/T = `1−q`; netting moves neither
  value, threshold nor required stock.
- `backing_and_redemption`: ratio ≥1 iff R≥M; shortfall
  `M−R`, nonpositive iff full backing; extra issue raises
  shortfall unit-for-unit; backing covering gross covers net.
- `settlement_finality_and_exposure`: in-flight `ℓT`,
  expected loss `ℓT·θ(1−ρ)`; instant settlement zeroes both;
  halving lag halves exposure; lag does not move value.
- `issuer_sustainability`: profit = `(f−breakEvenFee)·
  settledVolume`; nonnegative iff fee ≥ break-even; backing
  return raises profit by its full amount; fee/operating
  shifts exact; backing return covering the loss provision
  ⇒ break-even fee ≤ operating cost.
- `comparative_statics`: threshold rises with c (by `Δ/b`)
  and θ, falls with ρ and b; discount rises θ, falls ρ;
  required stock rises T; net falls q by `Δ·T`.
- `settlement_equilibrium_bundle`: full acceptance +
  required stock + backing ≥ stock + fee ≥ break-even ⇒
  equilibrium, settled = T exactly, net ≤ T, no shortfall,
  ratio ≥1, positive payoff, issuer does not lose.
- `cited_settlement_legs_beside_headline`: `DynamicSettlement.
  distribution_total` (μ/T/x named), `waterfall_total`
  (Pool/cs named), `EndogenousMoney.young_balances`/
  `own_money` (M0/N0/G/μ/m named, `Mstock`/`Npop`/`price`/
  `ret` qualified), `ReserveChoice.covers_iff` (Lmax/C/T
  named, `covers` qualified), cited whole.

## NEGATIVE

- `issuance_without_acceptance_NEGATIVE`: at a=0 every stock
  settles 0, no stock settles T>0, and zero acceptance is an
  equilibrium even when full acceptance would pay. Issuance
  does not make a medium circulate.
- `par_not_guaranteed_NEGATIVE`: θ>0, ρ<1 ⇒ value <1,
  discount >0, even with backing covering the stock and
  instant settlement. Ratio/finality as modelled do not
  remove issuer risk; segregated bankruptcy-remote backing
  is a further institutional condition, not modelled.
- `netting_does_not_create_NEGATIVE`: q<1 ⇒ net >0, saving
  <T; netting leaves value, threshold, required stock
  untouched. It economises settlement liquidity only.
- `issuance_dilutes_backing_NEGATIVE`: extra issue against
  fixed backing strictly lowers the ratio, raises shortfall
  by exactly the issue; value/threshold unmoved by backing.

## Witness (concrete)

T=120, q=1/4, v=3, b=1/2, c=1/10, θ=1/10, ρ=1/2, R=50,
ℓ=1/5, f=1/50, o=1/100, r_b=1/25. Loss 1/20, value 19/20,
discount 1/20, threshold 3/10, payoffs −3/20 at 0 and 7/20
at 1 (both equilibria), required stock 40 settling 120, 80
at half acceptance, zero acceptance settling 0, net 90,
saving 30, ratio 5/4, shortfall −10, in-flight 24, expected
settlement loss 6/5, revenue 12/5, break-even fee 1/100
(backing return 2 = loss provision 2), profit 6/5, issuing
10 more: ratio 1, shortfall 0. Headline hypotheses
discharged in the statement. `witness_concrete` exhibits all.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Gross volume, netting share, turnover | Expected loss, value, discount, par condition |
| Acceptance benefit/cost (linear network) | Payoff, tipping threshold, 3 equilibria |
| Issuer risk, recovery rate | Settled volume, required stock |
| Reserve backing, settlement lag | Net obligations, saving, net/gross ratio |
| Fee, operating cost, backing return | Backing ratio, shortfall, dilution |
| Landed settlement/money/reserve legs | In-flight exposure and its expected loss |
|  | Revenue, profit, break-even fee |
|  | Comparative statics; bundle; 4 NEGATIVEs |

## Built on / not claimed / honest gaps

Built on `DynamicSettlement`, `EndogenousMoney`,
`ReserveChoice` (landed, grep-verified in `formal/`), cited
as proved there. Not claimed / gaps: competing media and
currency substitution; heterogeneous agents / structured
acceptance networks; intraday queues and gridlock; credit
and overdraft inside payments; bankruptcy-remote segregated
backing actually removing issuer risk; endogenous turnover
and netting share; issuer runs; GE price level for the
medium; join to landed GE; any optimal issuance/fee/reserve/
netting policy or real payment-system number. Linear network
benefit and expected-loss discount are modelling choices.

CI risk: stage integrated, integrated in v2.32; integration build
+ axiom harvest are first full compiler check. Main risks:
`div_lt_div_iff₀`/`le_div_iff₀`/`div_lt_div_of_pos_right`
forms; `field_simp`+`ring` on threshold factorisation,
required-stock and issuer-profit factorisation; structure-
update `show`/`rfl` steps (netting/finality/dilution
separations, comparative statics); `positivity` for
`0 < 1 * turnoverRate`; cited-bundle restatements matching
sources exactly (especially `distribution_total` instance/
sum form and named-argument filling); witness `norm_num`
over the equilibrium disjunctions. 37 declarations, 37
qualified `#print axioms`, count-matched.

Fix note. `headline_witness` applies `settlement_equilibrium_bundle` at the witness economy. `headline_NEGATIVE` drops the acceptance benefit hypothesis. Status stays PARTIAL. OPEN: acceptance benefit from network formation.
Composition OPEN: `cited_settlement_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL. Count check (this backfill round, not compiled locally): 37 declarations, 37 qualified `#print axioms`, count-matched; `headline_witness` applies `settlement_equilibrium_bundle` by name and `headline_NEGATIVE` is the same witness model with `acceptanceBenefit := 1 / 20`, dropping the acceptance-benefit hypothesis.
