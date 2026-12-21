# Stage 1377: Real and nominal economy

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 13
(1377–1381): real production vs nominal prices, accounting
units, financial claims. Landed base prices factors in real
terms and exhausts real output (`FactorPrices.euler`,
`FactorPrices.homogeneous`), derives money's return and the
real wealth identity (`EndogenousMoney.price_return`,
`EndogenousMoney.cons_id`), and settles claims against a
pool (`FinancingClaims.par_trilemma`,
`FinancingClaims.units_value`) — all grep-verified in
`formal/`, cited whole with named arguments in
`cited_nominal_legs_beside_headline`. No landed stage states the real/nominal
dictionary itself; this stage builds it. stage integrated in v2.32 only;
integrated in v2.32, not compiled locally (no local Lean
toolchain/oleans), no compile claim. Neighbouring Milestone
13 stages prose-cited only, not imported.

## Model

`NominalEconomy`: `realOutput` Y, `labourInput` L,
`priceLevel` P, `moneyStock` M, `nominalWage` W,
`nominalClaim` D (fixed face value), `indexedShare` σ of
real output, `inflationRate` π, `nominalInterestRate` i,
`moneyGrowthRate` μ. Every real quantity is a deflation by P
or a ratio where P cancels; every nominal amount is P times
a real value. `redenominated e c` scales P, M, W, D by c and
touches nothing real.

## Results

- `nominal_real_dictionary`: nominal output = P·Y, deflation
  inverts inflation both directions, nominal output positive.
- `homogeneity_neutrality`: redenomination by any c > 0
  leaves real wage, real balances, real claim value, labour
  share, indexed claim, real output exactly unchanged;
  nominal output scales by c.
- `relative_prices_and_budgets`: nominal price ratios/order
  are relative ones; real value of nominal expenditure is
  relative-price cost; nominal affordability ⟺ relative cost
  within budget's real value.
- `quantity_equation_accounting`: M·V = P·Y exactly for
  V = PY/M, V > 0, real balances = Y/V, implied price level
  MV/Y at prevailing V is P, scaling with M at fixed V.
- `wage_share_and_surplus`: labour share = (W/P)·L/Y;
  nominal surplus = P × real surplus, same sign; labour +
  surplus share = 1; matched nominal wage/price rise leaves
  share unchanged.
- `nominal_versus_indexed_claims`: D/P strictly falls as P
  rises; indexed claim = σY at every P, nominal value PσY;
  break-even P* = D/(σY), indexed worth more above, nominal
  more below.
- `inflation_redistribution`: next real claim value =
  (D/P)/(1+π) < D/P; creditor loss exactly
  (D/P)·π/(1+π) > 0, equal to debtor gain.
- `seigniorage_and_dilution`: at μ = π, new money πM worth
  πM/(P(1+π)) real at new prices; aggregate real balances
  maintained; holder dilution = seigniorage exactly.
- `cited_nominal_legs_beside_headline`: the six landed legs above, whole.

## NEGATIVE

- `nominal_units_create_nothing_NEGATIVE`: scaling nominal
  magnitudes by c > 1 strictly raises nominal output,
  changes no real quantity. Nominal units are not resources.
- `claims_exceed_output_NEGATIVE`: nominal claims > nominal
  output ⟺ real claims > real output; then no payments from
  output honour both claims — someone paid below claim.
  Scalar shadow of landed `par_trilemma`.
- `nominal_profit_NEGATIVE`: 4P on s/2 presents as 2·(P·s):
  nominal profit doubles while real surplus halves.
- `positive_nominal_rate_NEGATIVE`: net real return exactly
  (i−π)/(1+π); 0 < i < π gives gross < 1, net < 0; i = π
  zero real; i > π positive real.
- `quantity_identity_NEGATIVE`: every P₂ > 0 fits MV = P₂Y
  at some V; doubled M fits unchanged P at V/2. Identity
  determines no price level, supplies no causation.

## Witness (concrete)

Y=100, L=50, P=2, M=400, W=3, D=60, σ=1/5, π=μ=1/4,
i=1/10. Nominal output 200, real wage 3/2, wage bill 150,
labour share 3/4, surpluses 50 nominal / 25 real, claim 30
real, indexed 20 real / 40 nominal, break-even 3, real
balances 200, velocity 1/2, implied P 2, next P 5/2, claim
then 24 real, loss 6, gross real return 22/25, net −3/25,
new money 100, seigniorage 40 = dilution 200−160, total real
claims 50 ≤ 100, tenfold redenomination: nominal output
2000, real wage still 3/2, real balances still 200, relative
prices 2, 5 → nominal 4, 10, ratio 2/5, profit illusion
(4P)(25/2) = 100 = 2×50. 37 conjuncts, hypotheses discharged
in statement. `witness_concrete` exhibits all.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Real output Y, labour L | Nominal/real dictionary, exact inverses |
| Price level P, money stock M | Redenomination neutrality |
| Nominal wage W, claim face D | Relative-price/budget invariance |
| Indexed share σ | Quantity equation as accounting |
| Inflation π, nominal rate i | Shares, surplus sign preservation |
| Money growth μ | Claim break-even D/(σY) |
| Landed money/claims/factor legs | Inflation transfer; seigniorage = dilution; five NEGATIVEs |

## Built on / not claimed / honest gaps

Built on `EndogenousMoney`, `FinancingClaims`,
`FactorPrices` (landed, grep-verified), cited as proved
there. Not claimed / gaps: equilibrium price level (money
demand, sticky prices, price-setting); many goods with
moving-weight price index; claim maturities/default; bank
money/credit creation vs landed ledger stages; exchange
rates between accounting units; join to landed GE; no real
economy neutrality claim (exact only for pure
redenomination — non-neutrality enters via fixed nominal
claims, measured); no optimal inflation; quantity equation
not claimed false, only undetermining alone.

CI risk: stage integrated, integrated in v2.32; integration build +
axiom harvest are first full compiler check. Main risks:
`show`-reduction of `redenominated`/structure-update
projections (neutrality, quantity scaling, wage share);
`field_simp` closing pure cancellation goals with no
following `ring` (dictionary, homogeneity, break-even,
quantity identity witness); lemma names `div_lt_div_iff`,
`div_lt_iff₀`, `lt_div_iff₀`, `le_div_iff₀`, `div_lt_one`,
`div_neg_of_neg_of_pos`, `lt_of_mul_lt_mul_left`,
`mul_nonpos_of_nonneg_of_nonpos`, `mul_lt_mul_left`;
`nlinarith` hints in break-even and budget clauses;
cited-bundle restatements matching sources exactly
(especially `price_return`/`cons_id` qualified
`price`/`ret`/`tr`); witness `norm_num` over
`redenominated` projections. Audit: 967 lines, 43
declarations, 43 qualified `#print axioms`, fields one per
line, clean token audit.

Fix note. New `nominal_headline` joins dictionary, homogeneity and quantity legs. `headline_witness` applies it. `headline_NEGATIVE` drops positive price level. Status stays PARTIAL. OPEN: price level formation.
Composition OPEN: `cited_nominal_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL. Count check (this backfill round, not compiled locally): 43 declarations, 43 qualified `#print axioms`, count-matched; `headline_witness` applies `nominal_headline` by name and `headline_NEGATIVE` is the same witness model with `priceLevel := -2`, dropping `0 < priceLevel`.
