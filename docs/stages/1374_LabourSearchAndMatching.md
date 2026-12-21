# Stage 1374: Labour search and matching

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 12:
unemployment, job matching, wage formation, bargaining and
labour mobility. The landed base clears labour
frictionlessly (`LabourEquilibrium.exists_unique_equilibrium`,
unique positive clearing labour, no unemployment), derives
hours at a given wage (`LabourChoice.optimal`), has the
abstract Nash bargaining solution
(`NashBargaining.nash_bargaining_solution`), and splits
income between wages and ownership
(`AutomationOwnership.income`). Grep of `formal/` for
labour/wage/matching/unemployment finds no landed matching
or unemployment module. This stage adds the friction:
matching function, separations, Nash wage, free entry,
destruction threshold, mobility band, ownership inside the
match. stage integrated in v2.32 only; integrated in v2.32, not compiled
locally (no local Lean toolchain/oleans), no compile claim.
Neighbouring Milestone 12 stages prose-cited only, not
imported.

## Model

`MatchingEconomy`: `matchingEfficiency` A, `separationRate`
s, worker `bargainingPower` β (surplus share),
`productivity` y, flow `outsideValue` b, flow `vacancyCost`
c, `discountRate` r, `mobilityCost` k, worker
`ownershipShare` of firm surplus. Labour force normalised
to 1. Tightness θ = V/U. Matching function
`matches = A·U·V/(U+V)` (constant returns, rational form
chosen for exact algebra; no empirical claim), giving
job-finding rate f(θ) = Aθ/(1+θ), vacancy-filling rate
q(θ) = A/(1+θ), f = θq.

## Results

- `matching_properties`: matches = U·f(θ) = V·q(θ), rates
  positive and below A, f rises and q falls with tightness.
- `congestion_externalities`: more unemployed at fixed V
  lowers each worker's finding rate A·V/(U+V); more
  vacancies at fixed U lowers each vacancy's filling rate
  A·U/(U+V). Private ≠ social return (wedge not computed).
- `steady_state_unemployment`: u = s/(s+f(θ)) ∈ (0,1),
  employment f/(s+f), exact flow balance s(1−u) = f·u;
  u falls with θ and A, rises with s.
- `beveridge_relation`: steady v = θu satisfies
  s(1−u) = A·u·v/(u+v); along the locus higher θ gives
  strictly lower u and strictly higher v — downward
  Beveridge locus derived from flow balance.
- `unemployment_dynamics`: u′ = u + s(1−u) − f·u contracts
  the gap to steady state by exactly 1−s−f per period;
  steady state is the unique fixed point.
- `nash_wage_formation`: w = β(y+cθ)+(1−β)b; worker
  surplus exactly β(y+cθ−b), firm surplus exactly
  (1−β)(y−b)−βcθ, sum y−b; wage rises with β, θ, y, b.
  Tightness is bargaining power by another route.
- `job_creation`: J = (y−w)/(r+s), vacancy value
  −c+qJ; posting profitable iff q(y−w) > c(r+s); free
  entry pins q = c(r+s)/(y−w) (as the product identity);
  firm surplus positive iff θ below ceiling
  (1−β)(y−b)/(βc).
- `job_destruction`: match of productivity y′ at wage w
  viable iff y′ ≥ w; wage-raising forces raise the
  survival bar; steady destruction flow = matching inflow.
- `labour_mobility`: move gain w₂−w₁−k; move iff gap
  exceeds k; inaction band |w₂−w₁| ≤ k with genuine wage
  gap and no movement either way.
- `ownership_inside_the_match`: worker-owner income
  w + σ(y−w) = (1−σ)w + σy; σ=1 gives whole product y
  regardless of bargain, σ=0 gives exactly the wage;
  larger σ raises income iff firm surplus positive;
  wage pass-through scaled by 1−σ.
- `cited_labour_legs_beside_headline`: `LabourEquilibrium.
  exists_unique_equilibrium` (with `LabourAggregate.Lsup`,
  `FactorPrices.wage` fully qualified), `LabourChoice.
  lstar_mem`/`optimal` (named implicits w/m/φ),
  `NashBargaining.nash_bargaining_solution`,
  `AutomationOwnership.income_total`/`assetless_income`,
  cited whole.

## NEGATIVE

- `matching_efficiency_NEGATIVE`: better matching does
  not eliminate unemployment — u > 0 for every finite A
  and θ when s > 0; doubling A lowers u, still > 0.
- `bargaining_power_NEGATIVE`: at fixed θ, higher β
  raises wage, lowers firm surplus one-for-one in the
  split, leaves u exactly unchanged. Redistribution, not
  match creation (tightness channel via free entry noted,
  sign against posting).
- `wage_floor_NEGATIVE`: floor above productivity ⇒
  every covered match has negative firm surplus, vacancy
  value negative at every θ with q > 0, aggregate surplus
  of would-be matches negative. Floor removes matches in
  that region; no ranking claimed for floors between
  bargained wage and productivity.

## Witness (concrete)

A=1/2, s=1/20, β=1/2, y=10, b=2, c=8/5, r=9/20, k=1,
σ=1/4, θ=1 — free entry holds exactly. f=q=1/4, u=1/6,
employment 5/6, v=1/6, matches=separations=1/24, wage
34/5, worker surplus 24/5, firm surplus 16/5, J=32/5,
vacancy value 0, worker-owner income 38/5, u′ from 1/2 is
2/5, doubled A (A=1) gives u=1/11 < 1/6 still positive,
β=3/4 gives wage 46/5, firm surplus 4/5, u unchanged 1/6,
floor 12 surplus −2, move 34/5→9 gains 6/5, move to 7
loses 4/5. Headline positivity hypotheses discharged in
the witness statement. `witness_concrete` exhibits all.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Matching form + efficiency A | f(θ), q(θ), tightness comparative statics |
| Separation rate s | Congestion externalities |
| Bargaining share β, y, b | Steady u, employment, exact flow balance |
| Vacancy/mobility costs c, k | Beveridge locus; geometric dynamics |
| Discount rate r, ownership share σ | Nash wage split; job-creation ceiling |
| Tightness θ as state; labour force = 1 | Destruction threshold; mobility band |
| Landed clearing/hours/Nash/incidence | Ownership identity; three NEGATIVEs |

## Built on / not claimed / honest gaps

Built on `LabourEquilibrium`, `LabourChoice`,
`NashBargaining`, `AutomationOwnership` (landed,
grep-verified in `formal/`), cited as proved there. Not
claimed / gaps: free-entry fixed point for equilibrium θ
solved (condition derived and witnessed, existence/
uniqueness not proved); search effort, directed search/
wage posting; heterogeneous productivity with endogenous
destruction distribution; on-the-job search/job ladders;
Hosios efficiency/planner problem; aggregate demand;
join to landed GE; optimal UI/minimum-wage/bargaining
policy; empirical calibration. Nash wage is the scalar
surplus-share form, not derived from the landed abstract
maximiser.

CI risk: stage integrated, integrated in v2.32; integration build
+ axiom harvest are first full compiler check. Main risks:
`div_lt_div_iff`/`div_pos_iff`/`div_neg_of_neg_of_pos`
names and argument order; structure-update projections in
`show`/`rfl` steps (bargaining-power and ownership
comparative statics, `steadyUnemployment` invariance by
`rfl`); `field_simp`+`ring` on matching-rate and Beveridge
identities; `nlinarith` cross-multiplied monotonicity
hints (Beveridge vacancies, congestion); cited-bundle
restatements matching sources exactly (especially
`exists_unique_equilibrium` with qualified `Lsup`/`wage`,
and `LabourChoice` section implicits); witness `norm_num`
over structure updates.

Fix note. New `matching_headline` joins matching, steady unemployment and Nash wage legs. `headline_witness` applies it. `headline_NEGATIVE` drops positive separation. Status stays PARTIAL. OPEN: tightness from free entry. Pair already present on re-check (2026-12-21 backfill): no formal change this round, note only. Corrected count: 4 NEGATIVE theorems in total (3 stage NEGATIVEs above plus `headline_NEGATIVE`); 35 declarations, each with a qualified `#print axioms`. Not compiled locally this round; no compile claim — CI verdict is the parent's to obtain. Label remains PARTIAL, not upgraded.
Composition OPEN: `cited_labour_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.
