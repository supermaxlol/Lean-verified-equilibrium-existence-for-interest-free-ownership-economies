# Stage 1415: Productive finance transition pilots

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 20
(1412–1416), Stage 1415: design practical pilots for
productive asset finance, shared ownership and institutional
settlement. Landed base: units at stated value recover amount
raised, waterfall pays smaller of pool and total claim, par
claims above assets leave a holder short, net-asset-value
payment pays exactly the assets, reserves covering par claims
make par payment feasible (`FinancingClaims.units_value`,
`waterfall_sum`, `par_trilemma`, `nav_total`, `reserved_par`,
1067); capital income in proportion to ownership, total
wealth at shares summing to one
(`OwnershipDistribution.capital_income_share`, `total_wealth`,
250); settled-total distribution returns the total, settlement
waterfall bound (`DynamicSettlement.distribution_total`,
`waterfall_total`, 1104) — grep-verified in `formal/`.
stage integrated in v2.32 only; integrated in v2.32, no repo edits or commits.
Neighbours 1410–1414, 1416 prose-cited only, not imported.
**No pilot in hand and none claimed; pilot feasibility,
participant welfare, legal enforceability, Shariah compliance
and settlement safety are not validated by Lean** — they need
independent real-world institutional, legal and operational
validation of an identified pilot. Parameters/outcomes are
supplied numbers for one stated pilot design.

## Model

One pilot design, stated numbers. Eligible/enrolled/completed/
dropped participants, minimum viable/target counts, asset cost
vs participant/sponsor/reserve contributions, units issued/
unit value, asset output/operating cost, distribution pool/
due/paid, settlement claims/settled, pilot budget/admin cost
per participant, baseline/pilot/comparison output, evaluation/
elapsed months, adverse events, subsidy. No recruitment,
financing, ownership, settlement or evaluation in this layer;
enrolment above minimum ≠ participants exist or consent;
output above baseline ≠ causal effect; contributions covering
cost ≠ finance can be raised.

## Results

- `enrolment_and_viability`: enrolment gap = eligible −
  enrolled, positive iff enrolled < eligible, zero iff equal;
  viability margin stated against target.
- `completion_and_dropout`: completion gap = enrolled −
  completed, sign/zero forms.
- `funding_and_contributions`: funding surplus = participant +
  sponsor + reserve − asset cost, ≥ 0 iff contributions cover
  asset.
- `units_and_unit_value`: issued value = units × unit value;
  gap vs asset cost; break-even unit value = cost/units
  (`mul_div_cancel₀`, `div_lt_iff₀`).
- `output_and_operating_cost`: net output = output − operating
  cost, sign/zero forms; cost per participant.
- `distribution_pool_and_payment`: distribution gap = due −
  paid, sign/zero forms; pool remainder form.
- `settlement_claims_and_budget`: unsettled = claims −
  settled; budget surplus = budget − enrolled × admin cost,
  ≥ 0 iff administration fits budget.
- `baseline_pilot_comparison`: gain = pilot − baseline;
  comparison gap; gain net of subsidy sign form.
- `evaluation_window_and_events`: elapsed/adverse ratios of
  evaluation months (`div_lt_one`); remaining-count form.
- `target_and_scale_gap`: target gap = target − enrolled,
  sign/zero forms.
- `subsidy_and_admin_burden`: subsidy net of operating cost,
  sign/zero forms; subsidy per participant.
- `pilot_criteria`: stated criteria iff enrolment/completion/
  funding/distribution/budget/viability differences ≥ 0;
  negative gap/surplus/margin rules criteria out.
- `joint_pilot_design`: viability/funding/distribution/budget/
  gain conditions ⇒ margin/gain positive, surpluses ≥ 0, gaps
  in stated forms.
- `scale_and_units_pilot`: common scaling leaves
  enrolled/eligible ratio unchanged (`mul_div_mul_left`);
  scaling pilot/baseline scales gain; per-unit × base returns
  amount.
- `productive_finance_transition_pilots` (headline): under
  stated conditions — viability margin + output gain positive,
  funding + budget surpluses ≥ 0, distribution gap ≥ 0,
  enrolment/completion/distribution gap forms.

## NEGATIVE

- `below_minimum_viable_NEGATIVE`: enrolled 40 vs minimum 50
  ⇒ margin −10; target 100 ⇒ shortfall 60. Stated design ≠
  viable pilot at low enrolment.
- `funding_shortfall_NEGATIVE`: 300+300+100 = 700 vs cost
  1000 ⇒ surplus −300; units 80 × value 5 = 400. Stated asset
  ≠ financed asset.
- `distribution_shortfall_NEGATIVE`: due 500, paid 350 ⇒ gap
  150; claims 40, settled 10 ⇒ 30 unsettled. Stated pool ≠
  payment of what is due.
- `subsidy_masked_gain_NEGATIVE`: pilot 900 vs baseline 700
  gains 200, subsidy 250 ⇒ net −50; comparison 950 ⇒ gap −50.
  Above baseline ≠ unsubsidised or comparison gain.

## Witness (concrete)

Eligible 120, enrolled 80, completed 64, dropped 16, minimum
50, target 100, asset cost 1000, contributions 400/400/200,
units 80, unit value 5, output 900, operating cost 300, pool
600, due 500, paid 450, claims 40, settled 36, budget 500,
admin/participant 2, baseline 700, pilot output 900,
comparison 750, evaluation 12, elapsed 9, adverse 3, subsidy
100. Enrolment gap 40, completion gap 16, viability margin
30, funding surplus 0, issued value 400, net output 600,
distribution gap 50, budget surplus 340, gain 200, gain net
of subsidy 100. 22 conjuncts. Note issued value 400 < asset
cost 1000 while contributions exactly cover cost: trade-off
stated, not hidden.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Eligible/enrolled/completed/dropped, minimum, target | Enrolment/completion gaps, viability margin |
| Asset cost, three contributions | Total contribution, funding surplus |
| Units issued, unit value | Issued value, unit-value gap |
| Asset output, operating cost | Net output, cost per participant |
| Pool, due, paid | Distribution gap, pool remainder |
| Claims, settled; budget, admin/participant | Unsettled, admin total, budget surplus |
| Baseline/pilot/comparison, subsidy | Gain, comparison gap, gain net of subsidy |
| Evaluation/elapsed months, adverse events | Months remaining form, event rate |

No pilot supplied or claimed; supplied = parameters and
outcomes a pilot design/evaluation would report for an
identified pilot.

## Built on / not claimed / honest gaps

Built on `FinancingClaims` (1067), `OwnershipDistribution`
(250), `DynamicSettlement` (1104), cited as proved there. Not
claimed / gaps: **pilot feasibility, participant welfare,
asset performance, shared-ownership effectiveness, settlement
safety, legal enforceability, Shariah compliance — none
validated here, none certifiable by Lean; independent
real-world institutional/legal/operational validation
required**; supplied numbers ≠ any real pilot/participant/
asset/sponsor; recruitment/consent/selection; legal (1413);
operational integrity (1414); constitutional comparison
(1412); matched comparison (1410); out-of-sample validation
(1411); release (1416); causal identification; scale-up; join
to landed GE; no real numbers.

CI risk: stage integrated, integrated in v2.32; no local compile verdict (landed imports have no
oleans in the local build; Mathlib-only stripped copy timed
out under CPU load with no errors emitted before the kill). Main risks: `DynamicSettlement.distribution_total`
implicit `{x}` with `GovernanceComparison.mix` qualification
and instance binders; `FinancingClaims.reserved_par`/
`waterfall_sum` list and sum forms; `OwnershipDistribution`
instance binders; `mul_div_cancel₀` argument order in
`units_and_unit_value`; tuple indices in joint/headline
projections (direct `by unfold …; linarith` proofs used
instead); import weight of `FinancingClaims`/
`DynamicSettlement`. Audit: 1047 lines, 34 declarations, 34
qualified `#print axioms` in declaration order, fields one
per line, clean token audit (no placeholder or lambda symbol, no
tool mentions).

## Headline witness fix

- `headline_witness`: the concrete witness record satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
- Changed: all four NEGATIVEs. Old arithmetic legs. New same pilot design forms. One named criterion fails in each. The matching conclusion leg fails.
Composition OPEN: `cited_pilot_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.
