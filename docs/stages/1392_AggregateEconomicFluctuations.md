# Stage 1392: Aggregate economic fluctuations

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 16
(1392–1396), Stage 1392, milestone opener: aggregate
output, employment, consumption, investment and
productivity fluctuations. Landed base: Solow one-step
capital map, steady state approached from below/above
(`SolowStep`, Stage 951); debt/ownership under a physical
shock, shortfall positive exactly in default, ownership
never defaults (`ShockIncidence`, Stage 807); aggregate
labour supply monotone in wage, bounded
(`LabourAggregate`, Stage 1004) — all grep-verified in
`formal/`, cited whole in `cited_fluctuation_legs_beside_headline`.
stage integrated in v2.32 only; integrated in v2.32. Neighbouring stages 1390–1391 and 1393–1396
prose-cited only, not imported.

## Model

General layer: expenditure identity Y=C+I+G every period;
log-deviation production split with capital share α and
Solow residual. Restricted layer: `MacroFluctuation` —
persistence ρ, shock, shock variance, consumption
response, accelerator κ, Okun coefficient, natural
unemployment, discount factor β, hand-to-mouth share h,
capital share, productivity/capital/labour/output
deviations. Impulse ρ^t·shock; cumulative geometric sum;
multiplier 1/(1−ρ); stationary variance
shockVar/(1−ρ²); consumption/employment coefficient ×
impulse; investment κ×Δimpulse; unemployment = natural
− Okun×impulse; transitory response (1−β)·shock,
permanent = shock, aggregate = h·shock+(1−h)(1−β)shock.

## Results

- `fluctuation_accounting`: ΔY = ΔC+ΔI+ΔG exactly;
  contribution shares sum to 1 when ΔY≠0; unmoving
  component contributes 0; Y falls iff component changes
  sum negative; all components non-rising ⇒ Y non-rising.
- `production_decomposition`: output = productivity +
  α·capital + (1−α)·labour iff Solow residual =
  productivity deviation; shares sum to 1; residual +
  factor contributions = output; positive output with
  falling labour and non-rising capital (α<1) ⇒ residual
  above output itself.
- `impulse_response`: impulse t = ρ^t·shock, step by ρ;
  ρ∈(0,1), shock>0 ⇒ positive, strictly decaying;
  shock<0 ⇒ negative, strictly rising; |impulse|≤|shock|
  when |ρ|≤1; Δimpulse=(ρ−1)ρ^t·shock; ρ=0 ⇒ gone after
  one period.
- `cumulative_multiplier`: cumulative n periods =
  (1−ρ^n)/(1−ρ)·shock (ρ≠1), = n·shock (ρ=1);
  (1−ρ)·multiplier=1; multiplier >1 for ρ∈(0,1),
  strictly increasing in ρ below 1.
- `variance_amplification`: Var = shockVar + ρ²·Var
  (ρ²≠1); Var > shockVar iff ρ≠0 inside |ρ|<1 with
  positive shock variance; amplification 1/(1−ρ²) ≥1,
  >1 iff ρ≠0 there; ρ=0 ⇒ Var=shockVar.
- `consumption_investment_employment`: consumption and
  employment deviations = coefficient × impulse, signs
  by coefficient; investment = κ(ρ−1)ρ^t·shock, strictly
  negative after a positive decaying shock (κ>0) while
  output still above trend; unemployment below natural
  iff employment deviation positive.
- `consumption_smoothing`: transitory (1−β)shock <
  permanent shock for β∈(0,1), shock>0; aggregate
  response between the two for h∈[0,1], strictly
  increasing in h when smoothing gap positive; =full
  shock at h=1, =smoothing response at h=0.
- `aggregate_economic_fluctuations` (headline):
  accounting + decomposition + decay/multiplier +
  variance amplification + signed C/I/employment/
  unemployment responses + smoothing bounds, hypotheses
  discharged as parameters.

## NEGATIVE

- `unit_root_NEGATIVE`: ρ=1 ⇒ deviation = shock every
  period, cumulative = n·shock, no finite multiplier
  identity; ρ>1, shock>0 ⇒ strictly growing. Universal
  decay false; mean reversion is the ρ hypothesis.
- `jobless_output_NEGATIVE`: output deviation 2, labour
  −3, capital 0, α=1/3 ⇒ productivity/residual 4.
  Rising output ⇏ rising labour input, in the accounting
  itself.
- `no_smoothing_NEGATIVE`: h=1 ⇒ aggregate transitory
  response = full shock 8 > smoothing response 2;
  universal aggregate smoothing false. Witness
  investment −8, −4 while output deviation 8, 4:
  procyclical level, falling investment deviation.

## Witness (concrete)

ρ=1/2, shock 8, shock variance 3, consumption response
3/4, κ=2, Okun 1/4, natural unemployment 5, β=3/4,
h=1/2, α=1/3, productivity 2, capital 3, labour 3/2,
output 4. Headline hypotheses discharged in statement.
Impulse 8,4,2,1; cumulative 4 periods 15; multiplier 2;
stationary variance 4 > 3; consumption 6,3; investment
−8,−4; employment 2,1; unemployment 3,4 (< natural 5);
transitory 2 < aggregate 5 < permanent 8; residual 2,
decomposition 2+1+1=4. Unit-root variant: impulse at 5
still 8, cumulative 32, output 2/labour −3/residual 4,
aggregate response 8 vs transitory 2. 42 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Expenditure identity every period | ΔY decomposition, shares sum to 1 |
| Log deviations, capital share α | Residual identity, jobless-output condition |
| Persistence ρ, shock | Geometric decay, cumulative/long-run multiplier |
| Shock variance | Variance recursion and amplification |
| Consumption/Okun coefficients, accelerator κ | Signed C/I/employment/unemployment responses |
| β, hand-to-mouth share h | Smoothing bounds, no-smoothing boundary |
| Landed Solow/shock/labour legs | Cited legs whole |

## Built on / not claimed / honest gaps

Built on `SolowStep` (951), `ShockIncidence` (807),
`LabourAggregate` (1004), cited as proved there. Not
claimed / gaps: any coefficient for a real economy;
forecasts; unconditional procyclicality (NEGATIVEs);
welfare cost without utility; deriving ρ/responses from
optimisation; multiple demand-vs-supply shocks; nominal
rigidities behind Okun; financial amplification (1394);
cycle risk sharing (1393); stabilisation policy (1395);
endogenous productivity/participation; estimation from
data (1407–1411); no real business-cycle numbers.

CI risk: stage integrated, integrated in v2.32; integration
build + axiom harvest are first full compiler check with
landed imports. Local Mathlib-only stripped-copy check
(landed imports and `cited_fluctuation_legs_beside_headline` removed for
that check only) was not completed: shared-host CPU
contention from parallel stage compiles starved local
checks (a Mathlib-only test file timed out at 300s with
~17s CPU), so no compile verdict and no compile claim
for the module as written.
Main risks: `geom_sum_eq` form and `field_simp` in
cumulative formula; `pow_le_one₀`/`pow_lt_one₀` names;
`div_eq_one_iff_eq` in contribution shares;
`Finset.sum_range_succ`/`nsmul_eq_mul` in cumulative
witnesses; `nlinarith` hints in decomposition/smoothing;
cited restatements matching sources exactly (implicit
α/A/δ/s in `SolowStep`, implicit ownShare/R in
`own_no_default`, `MonotoneOn`/`Set.Ioi` form and
implicit wage in `LabourAggregate` legs); import weight
of `LabourAggregate` via `LabourAllTypes`.
Audit: 1025 lines, 30 declarations, 30 qualified
`#print axioms`, fields one per line, clean token audit
(no sorry/admit, no lambda, no tool mentions).

Fix note. `headline_witness` applies `aggregate_economic_fluctuations` at the witness macro economy. `headline_NEGATIVE` drops persistence below one. Status stays PARTIAL. OPEN: shocks from optimisation.
Composition OPEN: `cited_fluctuation_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

Backfill check (1390–1394 round): `headline_witness`
(applies `aggregate_economic_fluctuations` by name)
and `headline_NEGATIVE` (drops `persistence < 1`)
already present; no formal change this round. Label
remains PARTIAL, not upgraded. Audit count corrected
above. Not compiled in this round; no compile claim.
