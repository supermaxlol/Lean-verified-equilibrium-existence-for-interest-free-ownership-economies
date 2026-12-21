# Stage 1383: Financial screening and monitoring

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 14
(1382–1386): how investors assess projects, managers,
productive assets and information quality. Landed base:
profit sharing does not select on risk among equal-mean
types (`Screening.ps_no_selection`), safe type exits first
under a fixed face (`Screening.safe_exits_first`), least
deterring audit rate is gain over penalty
(`EvidenceCost.least_audit`), short audit budget leaves
some claim under-checked (`OptimalAudit.budget_short`),
lender net receipts rise with payments and smaller
verification set (`CostlyVerification.lnet_mono`) — all
grep-verified in `formal/` with signatures checked, cited
whole with named arguments for section-implicit parameters
in `cited_screening_legs_beside_headline`. No landed stage states the
assessment technology as one object; this stage builds
it. stage integrated in v2.32 only; integrated in v2.32. Neighbouring Milestone 14 stages prose-cited
only, not imported. The 1301 audit-bound draft is not
imported or cited as landed.

## Model

`ScreeningProblem`: prior p (project good), good/bad net
values Vg/Vb if funded, symmetric signal precision q
(good passes w.p. q, bad passes w.p. 1−q), screening cost
k per applicant, diversion gain G, penalty F, diversion
loss L, quadratic monitoring-cost coefficient c (cost
c·a²/2 at intensity a). Derived objects are functions of
precision or intensity: pass/fail probabilities, posteriors,
pass/fail value contributions and conditional values,
acceptance threshold, screened gross/net, unscreened and
perfect-information values, gross/net value of information,
error probabilities, expected penalty, undetected loss,
monitoring gain, optimal monitoring, deterrence threshold.

## Results

- `posterior_bounds`: pass+fail probabilities = 1;
  posteriors in [0,1] for q∈[1/2,1], interior prior.
- `posterior_order`: fail posterior ≤ p ≤ pass posterior,
  both strict for q>1/2. Pass is good news, fail bad news.
- `posterior_monotonicity`: pass posterior rises, fail
  posterior falls in q — beliefs separate with precision.
- `pooling_and_separating`: q=1/2 pooling (posteriors = p,
  screened gross = unscreened); q=1 separating (posteriors
  1/0, screened gross = perfect-information value).
- `acceptance_threshold_rule`: threshold
  τ=(1−p)(−Vb)/(p·Vg+(1−p)(−Vb)) ∈[0,1]; pass group worth
  funding iff q≥τ (value contribution and conditional
  value forms), fail group iff q≤1−τ; q above both gives
  the separating accept-pass/reject-fail rule.
- `value_of_information_bounds`: 0 ≤ gross VOI ≤
  perfect − unscreened; screened gross between unscreened
  and perfect; screening pays iff k ≤ gross VOI, strictly
  if k < gross VOI; net VOI = gross VOI − k.
- `screened_value_monotone_in_precision`: screened gross
  value non-decreasing in q on [1/2,1] (Vg≥0≥Vb).
- `monitoring_deterrence`: expected penalty a·F rising in
  a; deterrence iff a ≥ G/F; undetected loss (1−a)L
  falling, L at a=0, 0 at a=1; gain 0 at a=0.
- `monitoring_optimum`: a\*=min(1, L/c) maximises gain on
  [0,1], beats no monitoring; interior a\*=L/c with
  L=c·a\* (marginal benefit = marginal cost) when L≤c,
  boundary a\*=1 when c≤L. Interior gap is exactly
  (c/2)(a−a\*)²; boundary gap (1−a)(L−c(1+a)/2).
- `financial_screening_and_monitoring` (headline):
  posterior order, threshold acceptance at supplied q,
  VOI bounds + worthwhile-screening iff, optimal
  monitoring, deterrence threshold, pooling/separating
  gross values.

## NEGATIVE

- `below_threshold_NEGATIVE`: q<τ ⇒ pass group value
  contribution and conditional value strictly negative —
  accepting on a pass loses in expectation.
- `screening_errors_NEGATIVE`: q<1 ⇒ good rejected and
  bad accepted with strictly positive probability, total
  error 1−q, pass posterior <1. Errors run both ways.
- `costly_screening_NEGATIVE`: positive cost for q=1/2
  signal strictly lowers net value; k above the
  perfect-information gain makes screening strictly worse
  than not screening at any supplied precision.
- `monitoring_limits_NEGATIVE`: a<1 ⇒ expected undetected
  loss >0; zero loss iff a=1, where cost c/2>0; G>F ⇒ no
  feasible a≤1 deters (penalty cap binds).
- `exclusion_NEGATIVE`: witness numbers — screening raises
  value 4→6 but funds only half the pool, rejecting good
  projects w.p. 1/8, where pooling funds everyone.
  Precision buys value with access (funded share, not a
  welfare claim).

## Witness (concrete)

p=1/2, Vg=20, Vb=−12, q=3/4, k=1, G=6, F=12, L=8, c=16.
Pass/fail probabilities 1/2 each, posteriors 3/4 and 1/4,
prior value 4, pass/fail contributions 6/−2, conditional
values 12/−4, threshold τ=3/8≤3/4, screened gross 6,
unscreened 4, perfect 10, gross VOI 2, net VOI 1,
screened net 5, each error probability 1/8, optimal
monitoring a\*=1/2 = deterrence threshold G/F, monitoring
gain 2 at a=1/2 and 0 at a=0 and a=1, undetected loss 4,
monitoring cost 2, expected penalty 6=G exactly,
screened gross 4 at q=1/2 and 10 at q=1. 39 conjuncts,
headline hypotheses discharged in statement.
`witness_concrete` exhibits all.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Prior p, values Vg, Vb | Posteriors, order, monotonicity |
| Symmetric precision q, cost k | Pooling/separating limits |
| Diversion gain G, penalty F | Acceptance threshold τ, region |
| Loss L, cost coefficient c | VOI bounds, worthwhile iff |
| Landed screening/audit legs | Optimal a\*, deterrence G/F |
|  | Five NEGATIVEs, headline |

## Built on / not claimed / honest gaps

Built on `Screening`, `EvidenceCost`, `OptimalAudit`,
`CostlyVerification` (landed, grep-verified), cited as
proved there. Not claimed / gaps: symmetric signal and
quadratic monitoring cost are supplied technologies, not
derived from a reporting game; no claim precision is
available at cost k in any real market; acceptance rule
maximises expected net value only (no risk aversion,
liquidity, distributional weight); exclusion measured as
funded share, not welfare. Open: many types, asymmetric/
continuous signals, endogenous precision and signal
production by managers/asset reporters, strategic
disclosure/manipulation, correlated portfolio screening,
dynamic monitoring/reputation, competition among screeners
and pricing of information, effort/moral hazard beyond
diversion (1384), intermediation (1385), join to landed
GE; no real-economy numbers.

CI risk: stage integrated, integrated in v2.32; no local oleans
for landed imports, so nothing here was compiled —
integration build + axiom harvest are the integrated library build
check, and no compile claim is made. Main risks:
`field_simp` steps in `pooling_and_separating`,
`acceptance_threshold_rule` (1−τ identity) and
`monitoring_optimum` (interior gap identity); `nlinarith`
cross-multiplications in posterior order/monotonicity;
`norm_num` over min/max/division in `witness_concrete`
and `exclusion_NEGATIVE`; cited restatements matching
sources exactly (annotated `fun ω : Ω`, `∃ i : ι, i ∈ s ∧`
and `∀ a' : ℝ` forms of the landed statements); import
weight of `CostlyVerification`/`OptimalAudit`.
Audit: 45 declarations, 45 qualified
`#print axioms` (name-matched; includes `headline_witness`,
`headline_NEGATIVE`), structure/witness fields
one per line, clean token audit (no sorry/admit, no
lambda variable, no tool mentions).

Fix note. `headline_witness` applies `financial_screening_and_monitoring` at the witness problem. `headline_NEGATIVE` drops precision at least one half. Status stays PARTIAL. OPEN: precision from screening technology choice.
Composition OPEN: `cited_screening_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

Backfill check (plain read, not compiled in this round): `headline_witness`/`headline_NEGATIVE` pair already present in formal; witness applies `financial_screening_and_monitoring` by name at `witnessScreening`, NEGATIVE drops the named hypothesis `1 / 2 ≤ precision` (precision `1 / 4`, same witness model). No formal edit needed. Label remains PARTIAL, not upgraded.
