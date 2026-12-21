# Stage 1380: Price level and inflation dynamics

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 13
(1377–1381), Stage 1380: price-level formation, inflation
dynamics and alternative nominal anchors. Landed base:
stationary price level clearing the money market
(`OLGMoney.price_clears`, `price_return`), money growth
taxing balances through the price path
(`EndogenousMoney.price_return`, `young_balances`),
inflation along equilibrium balance paths
(`MoneyDynamics.infl_path`, `infl_limit_gt`) — all
grep-verified in `formal/`. No landed stage states the
scalar dictionary: formation from money/velocity/output,
exact inflation decomposition, what each nominal anchor
requires and where anchors conflict. This stage builds it.
stage integrated in v2.32 only; integrated in v2.32, not compiled locally
(no local Lean toolchain/oleans), no compile claim.
Neighbouring stages prose-cited only, not imported.

## Model

`PriceEconomy`: `moneyStock` M, `realOutput` Y,
`velocity` V, `moneyGrowth` μ, `outputGrowth` g,
`velocityGrowth` ν, `targetInflation`, `anchorPriceLevel`,
`nominalOutputTarget`, `adjustmentSpeed` κ,
`expectedInflation`, `outputGap`, `supplyShock`
(positive favourable), `phillipsSlope`, `nominalClaim`,
`nominalRate`. Price level formed by clearing
`P = M·V/Y`; inflation factor `(1+μ)(1+ν)/(1+g)` exact,
not approximated.

## Results

- `price_level_formation`: P>0, `P·Y = M·V`, nominal
  output `M·V`, real balances `Y/V`, P unique clearing level.
- `inflation_dynamics`: next P = P × factor; π = factor−1
  = nextP/P−1; π>0 iff `(1+μ)(1+ν) > 1+g`, =0 iff equal,
  <0 iff below; constant velocity: π=(μ−g)/(1+g) exact.
- `comparative_statics_price`: doubling M or V doubles P,
  doubling Y halves P; μ↑ raises factor by exact
  `Δ(1+ν)/(1+g)`; ν↑ raises, g↑ lowers factor.
- `nominal_anchors`: money-growth anchor hits target at
  unique required μ `=(1+π*)(1+g)/(1+ν)−1`; price-level
  anchor hit by unique stock `anchorP·Y/V`;
  nominal-output anchor by unique stock `target/V`,
  implying P=`target/Y`; last two demand same stock iff
  `anchorP = target/Y`.
- `price_level_anchor_dynamics`: gap scales by `1−κ` per
  period, `(1−κ)^n` after n periods (induction on
  `pricePath`); 0<κ≤1: no overshoot either side, nonzero
  gap strictly shrinks in absolute value.
- `phillips_and_expectations`: π_Phillips = expected +
  slope·gap − shock; surprise exactly that term, sign iff
  shock < slope·gap; expectations pass through 1-for-1;
  anchored expectations + no gap/shock ⇒ π = target.
- `claims_and_real_return`: fixed claim real value divided
  by factor; π>0 loss fraction `π/(1+π)`, positive; gross
  real return `(1+i)/(1+π)` >1 iff i>π, =1 iff i=π, <1
  iff i<π.
- `seigniorage_and_dilution`: real seigniorage = new
  money/nextP = `μM/nextP`, positive if μ>0, equals
  `μ/(1+μ)` × next real balances; existing holders diluted
  by exactly the inflation factor.
- `cited_price_legs_beside_headline`: `EndogenousMoney.price_return`/
  `young_balances` (M0/N0/G/μ/m named, `price`/`ret`/
  `Mstock`/`Npop` qualified), `OLGMoney.price_clears`/
  `price_return` (M/N0/G/m named, `price` qualified),
  `MoneyDynamics.infl_path` (γ/β/G/μ/e1/e2/m named,
  `IsPath`/`infl` qualified), `infl_limit_gt`
  (γ/β/G/μ/e1/e2/ms named, `IsStat` qualified), cited whole.

## NEGATIVE

- `money_growth_is_not_inflation_NEGATIVE`: μ>0 with
  g=2μ+1, ν=0 ⇒ factor 1/2, π=−1/2 (deflation under
  positive money growth); same μ at g=0 vs g=1 gives
  π=μ vs (μ−1)/2. Money growth alone fixes neither sign
  nor size of inflation.
- `anchor_conflict_NEGATIVE`: P above anchor ⇒ returning
  to anchor next period requires π=anchorP/P−1<0, so
  cannot combine with positive target inflation. Level
  anchor ≠ rate anchor; after overshoot, opposite signs.
- `fixed_money_is_not_fixed_price_NEGATIVE`: μ=ν=0, g>0
  ⇒ π=−g/(1+g)<0, nextP<P. Fixed stock ≠ fixed level.
- `adjustment_overshoot_NEGATIVE`: κ=2 flips gap sign at
  same magnitude, never reaches anchor from off it; κ>2
  strictly enlarges gap. Faster ≠ stabilising.

## Witness (concrete)

M=400, Y=100, V=1/2, μ=1/2, g=1/4, ν=0, target 1/10,
anchorP=3, nominal target 300, κ=1/2, expected 1/10,
gap 1/5, shock 0, slope 1/2, claim 60, i=8/25. P=2,
nominal output 200, real balances 200, factor 6/5, π=1/5,
nextM 600, nextY 125, nextP 12/5, required μ=3/8, anchor
and nominal-anchor stocks both 600 (anchors coincide:
3=300/100), adjusted P 5/2 then path 11/4 (gap −1/4),
Phillips π=1/5, surprise 1/10, claim 30→25 real, gross
real return 11/10, seigniorage 250/3, holders' money
500/3 next period, doubled M ⇒ P=4, doubled Y ⇒ P=1.
Headline positivity/growth hypotheses discharged in the
statement. `witness_concrete` exhibits all (34 conjuncts).

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| M, Y, V; clearing form P·Y=M·V | Formed P, uniqueness, nominal output, real balances |
| Growth rates μ, g, ν | Exact inflation factor, sign thresholds |
| Target π, anchor P, nominal target | Required μ / anchor stocks, uniqueness, coincidence iff |
| Adjustment speed κ | Geometric gap dynamics, no-overshoot range |
| Expected π, gap, shock, slope | Phillips surprise, pass-through, anchored case |
| Nominal claim, nominal rate i | Claim erosion fraction, real-return threshold |
| Landed price/inflation legs | Seigniorage, dilution; 4 NEGATIVEs |

## Built on / not claimed / honest gaps

Built on `EndogenousMoney`, `OLGMoney`, `MoneyDynamics`
(landed, grep-verified in `formal/`), cited as proved
there. Not claimed / gaps: velocity/real balances solved
from liquidity demand (supplied here; neighbouring stage
prose-cited only); sticky/staggered price-setting;
expectations formation and anchor credibility; fiscal
backing / fiscal theory of the price level; exchange-rate
and imported-price channels; relative-price dispersion,
menu costs; welfare ranking of anchors; join to landed GE
or balance-path dynamics beyond citation; any real-economy
number or optimal/credible anchor claim.

CI risk: stage integrated, integrated in v2.32; integration build
+ axiom harvest are first full compiler check. Main risks:
`field_simp`+`ring` on formation/inflation/seigniorage
identities (nonzero facts supplied in context);
structure-update `show` steps (comparative statics,
anchors, NEGATIVEs with double updates);
`div_lt_div_iff_of_pos_right`/`div_lt_div_iff₀`/
`one_lt_div`/`div_eq_one_iff_eq` forms; `pricePath`
equation lemmas in the induction step (`simp only
[pricePath]`) and witness `norm_num [pricePath]`;
cited-bundle restatements matching sources exactly
(especially `infl_path` rpow statement and `IsPath`/
`IsStat` qualification); abs-value gap arguments in
anchor dynamics/overshoot NEGATIVE. 38
declarations, 38 qualified `#print axioms`, count-matched
(includes `price_headline`, `headline_witness`,
`headline_NEGATIVE`).

Fix note. New `price_headline` joins price formation, inflation and anchor legs. `headline_witness` applies it. `headline_NEGATIVE` drops positive money stock. Status stays PARTIAL. OPEN: endogenous velocity and expectations.
Composition OPEN: `cited_price_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

Backfill check (plain read, not compiled in this round): `headline_witness`/`headline_NEGATIVE` pair already present in formal; witness applies `price_headline` by name at `witnessEconomy`, NEGATIVE drops the named hypothesis `0 < moneyStock` (money stock `-400`, same witness model). No formal edit needed. Label remains PARTIAL, not upgraded.
