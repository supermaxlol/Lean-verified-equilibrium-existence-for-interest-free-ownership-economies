# Stage 1385: Ownership-based financial intermediation

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 14
(1382–1386): funds, investment pools, protection
mechanisms, liquidity provision and enterprise resolution.
Landed base settles claims against a pool
(`FinancingClaims.par_trilemma`, `FinancingClaims.nav_total`,
`FinancingClaims.waterfall_sum`,
`FinancingClaims.loss_conservation`,
`FinancingClaims.reserved_par`), prices pooling risk under
common correlation (`Pooling.mean_floor`,
`Pooling.var_floor`, `Pooling.cov_sum_equi`), pays creditor
classes by priority or pro rata for the same total
(`PriorityWaterfall.total_priority`,
`PriorityWaterfall.same_total`), and derives the least
reserve honouring losses plus exits at NAV with the run
when short (`ReserveExit.honoured_iff`,
`ReserveExit.guarantee`, `ReserveExit.sharp`,
`ReserveExit.run_incentive`, `ReserveExit.full_run_fails`) —
all grep-verified in `formal/`, cited whole with named
arguments in `cited_intermediation_legs_beside_headline`. No landed stage
states the intermediary as one object; this stage builds
it. stage integrated in v2.32 only; integrated in v2.32. Neighbouring Milestone 14 stages prose-cited only,
not imported.

## Model

`OwnershipFund`: liquid reserve R, illiquid assets A at
book value, units U and holder units h, contribution C,
project count n, per-project variance v, correlation ρ,
common loss per project, protection buffer, redemption
demand, fire-sale price φ per book unit, management fee
plus operating cost, senior/junior/unit resolution claims,
fixed par claim F, low/high asset values, low probability
p. NAV per unit (R+A)/U; issuance and redemption at NAV;
pooled variance ρv+(1−ρ)v/n; liquidation capacity
R+φA; holder payoff (h/U)·assets; resolution tiers
min(senior, x), min(junior, max(x−senior,0)),
min(unit, max(x−senior−junior,0)).

## Results

- `nav_issuance_fairness`: issuing C at NAV leaves
  post-issue NAV unchanged, existing holders' aggregate
  value unchanged, new units worth exactly C.
- `below_nav_issuance_dilutes`: issuing below NAV issues
  strictly more units, post-issue NAV strictly falls,
  existing holders lose aggregate value.
- `redemption_at_nav_neutral`: redeeming u<U at NAV pays
  (u/U)·assets and leaves remaining NAV unchanged; exit
  at NAV moves no value.
- `diversification_arithmetic`: pooled variance
  ρv+(1−ρ)v/n, ≥ floor ρv, ≤ v, strictly < v for ρ<1,
  v>0, n>1, falling in n, = v/n at ρ=0, = v at ρ=1 or
  n=1. Restricted equicorrelated model only.
- `reserve_adequacy_threshold`: reserve covers loss +
  demand iff R ≥ loss+demand; surplus is the signed
  distance, threshold rises in both, below it shortfall
  > 0 and post-payment reserve negative. Sharp.
- `liquidity_provision_and_capacity`: coverage ≥ 1 iff
  demand ≤ R; demand in (R, R+φA] met by selling
  (demand−R)/φ book (≤ A) at haircut loss
  (1−φ)(demand−R)/φ; capacity ≤ book assets, strictly
  below for φ<1, A>0.
- `fees_and_costs`: costs cut net assets/NAV by exactly
  the cost share; holder bears h/U of costs; growth =
  costs is exactly break-even growth for NAV.
- `resolution_waterfall_exhaustion`: each tier in
  [0, claim], total = min(assets, total claims), tiers
  fill in order, junior/unit get nothing until senior
  covered, all full once assets reach total claims.
- `loss_allocation_order`: total loss =
  max(claims−assets, 0); senior loss ⇒ junior/unit paid
  0 and lose whole claims; junior loss ⇒ unit paid 0;
  between senior+junior and total claims, unit tier
  absorbs the whole loss, senior/junior whole.
- `state_contingent_payoff_vs_fixed`: holder payoff
  (h/U)·assets per state, holder+rest exhaust assets,
  expected payoff share of expected assets, spread share
  of asset spread; fixed claim min(F, assets), short
  below par, flat above.
- `ownership_based_financial_intermediation` (headline):
  NAV issuance/redemption neutrality, diversification
  below v above floor, reserve adequacy, capacity below
  book, fee drag, waterfall exhaustion (or negative
  low assets), par above assets unpayable.

## NEGATIVE

- `run_NEGATIVE`: early redeemer within reserve paid in
  full; later demand beyond remaining capacity
  (R−a)+φA paid strictly less, shortfall > 0 equal to
  a+b−capacity; both demands exceed liquidation
  capacity. Liquidity promise + illiquid assets ⇒
  first-mover advantage.
- `common_shock_NEGATIVE`: ρ=1 ⇒ pooled variance = v at
  every pool size; no pool size reaches a target below
  floor ρv; buffer below correlated loss n·(common loss)
  pays buffer, shortfall > 0; any fixed buffer is
  exceeded by a large enough pool's correlated loss.
- `par_and_liquidity_promise_NEGATIVE`: par F > assets
  cannot all be paid from the pool; demand > capacity
  cannot all be paid in cash; fixed claim below par
  pays assets, not par. Promises above resources are
  state-contingent anyway.

## Witness (concrete)

R=120, A=480, U=300, h=30, C=100, n=25, v=100, ρ=1/4,
common loss 8, buffer 90, demand 60, φ=1/2, fee 18 +
cost 12, senior 200, junior 150, unit claim 400, par
750, states 320/900, p=1/3. Assets 600, NAV 2, 50 new
units, post-issue 700/350 NAV 2; below-NAV price 1
issues 100 units, NAV 7/4; redeem 50 pays 100, remaining
500/250; pooled variance 28, floor 25, ρ=0 gives 4,
ρ=1 gives 100; threshold loss 40 + demand 60 = 100,
surplus 20, coverage 2, capacity 360, selling for
demand 300 needs 360 book, haircut 180; costs 30, net
assets 570, net NAV 19/10; holder 32/90, rest 288 at
low, expected assets 2120/3, expected payoff 212/3;
fixed 320/750; resolution at 320 pays 200/120/0,
losses 0/30/400; at 900 pays 200/150/400 = 750;
correlated loss 200 vs buffer 90; early 100 in full,
late capacity 260 vs demand 300, shortfall 40.
68 conjuncts, headline hypotheses discharged in
statement. `witness_concrete` exhibits all.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Reserve R, illiquid A, units U, holder h | NAV fairness, dilution, redemption neutrality |
| Contribution C, issue price | Post-issue NAV and holder values |
| n, variance v, correlation ρ | Diversification formula, floor, monotonicity |
| Common loss, protection buffer | Correlated-loss shortfall, buffer failure |
| Demand, fire-sale price φ | Coverage, capacity, book sale, haircut, run |
| Fee, operating cost | NAV drag, cost share, break-even growth |
| Senior/junior/unit claims, par F | Waterfall exhaustion, loss order, par failure |
| Asset states, probability p | State-contingent vs fixed payoff, expectation |
| Landed pool/pooling/priority/reserve legs | Headline package |

## Built on / not claimed / honest gaps

Built on `FinancingClaims`, `Pooling`,
`PriorityWaterfall`, `ReserveExit` (landed,
grep-verified), cited as proved there. Not claimed /
gaps: no fee, reserve, buffer or waterfall order claimed
optimal/fair/preferable (preferences, information,
alternatives unmodelled); NAV is book assets over units,
not a market price; φ and ρ primitives, not derived;
diversification is variance in the restricted model, not
ruin probability; project selection/screening/monitoring
inside the pool (1383–1384 territory), manager incentives
and fee competition (1386), redemption gates/swing
pricing/suspension, dynamic reserve replenishment, many
holders' strategic timing as equilibrium, protection-fund
contribution equilibrium, correlated states beyond
equicorrelation, join to landed GE; no real-fund numbers.

CI risk: stage integrated, integrated in v2.32; integration
build + axiom harvest are first full compiler check
against landed imports (no local oleans for them).
A Mathlib-only stripped-copy check (landed imports and
`cited_intermediation_legs_beside_headline` removed for that check only)
timed out at 280s in Mathlib loading with no verdict and
no errors emitted — no compile claim. Main risks: cited signatures
matching sources exactly (section implicits in `Pooling`,
Greek named arguments in `ReserveExit`), `norm_num` over
min/max in `witness_concrete`, `ring` over division in
payoff identities, conjunct-index projections in the
headline and loss-order proofs. Audit: 1123 lines, 59
declarations, 59 qualified `#print axioms`, fields one
per line, clean token audit (no sorry/admit, no lambda
variable or standalone fun, no tool mentions).

Fix note. `headline_witness` applies `ownership_based_financial_intermediation` at the witness fund. `headline_NEGATIVE` drops assets below the fixed claim. Status stays PARTIAL. OPEN: fund size and fees under competition.
Composition OPEN: `cited_intermediation_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

## Backfill audit (1385–1389 round)

Witness + NEGATIVE pair already present in formal, so no Lean
change and no separate `Witness1385` module: `headline_witness`
applies `ownership_based_financial_intermediation` by name at
`witnessFund`, discharging every headline hypothesis, and
`headline_NEGATIVE` drops the single named hypothesis
`hpar : totalAssets f < f.fixedClaim` on the same model
(`{ witnessFund with fixedClaim := 500 }`, assets 600), where
payment at total assets is no longer below the fixed claim.
`witness_concrete` has 68 conjuncts. Count checked against
formal: 1123 lines, 59 declarations, 59 qualified
`#print axioms` lines, names matching in order (stale audit
count 1072/57/57 corrected above). Label remains PARTIAL in
formal and note (fund size/fees under competition and the
cited-legs composition OPEN, as above); not upgraded. Not
compiled in this round — note-only alignment; CI is the
verdict.
