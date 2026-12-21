# Stage 1412: Comparative constitutional economics

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 20
(1412–1416), Stage 1412, opening the institutional
implementation milestone: compare governance and
institutional designs under different ownership
distributions and incentive structures. Landed base:
neither mixed payout rule beats the other on both floor
and reward (`ConstitutionComparison.no_dominance`, 1094);
mixed rule pays out exactly total, respects floor,
separates holders by share gap
(`GovernanceComparison.mix_total`, `mix_floor`, `mix_gap`,
1088); majority holder forces concentration index above
1/4, index ≤ 1 for non-negative shares summing to one
(`CaptureConcentration.majority_floor`,
`herfindahl_le_one`, 1083); disjoint coalitions not both
decisive at quota ≥ 1/2, single-holder decisive condition,
complement weight bound (`VotingPower.quota_proper`,
`single_decisive_iff`, `complement_blocks`, 1081) —
grep-verified in `formal/`. stage integrated in v2.32 only; not
integrated. Neighbours 1410,
1411, 1413–1416 prose-cited only, not imported. **No
institution in hand and none claimed**; parameters and
outcomes are supplied numbers for two stated designs.

## Model

Two constitutions (concentrated / broad) at one common
population, payout, profit. Per constitution: floor
weight, broad/top shares, concentration index, amendment
+ decisive quotas, manager share, monitoring cost,
participation, output, investment, downside loss, claims.
Common assets/reserves. No estimation, no enactment, no
causal attribution of any gap to a design feature. Top
share above quota = arithmetic margin, not proof of real
control; higher amendment quota ≠ stability/legitimacy.

## Results

- `floor_and_prorata_tradeoff`: floor/holder = weight·
  payout/population; pool = (1−weight)·payout; parts sum
  to payout; higher weight ⇒ higher floor, lower pool
  (positive payout/population).
- `ownership_distribution_comparison`: broad share gap =
  broad − concentrated, sign/zero forms; top share
  reduction reverse; complements reverse gap.
- `concentration_comparison`: reduction = concentrated −
  broad index, sign form; index ratio < 1 iff broad <
  positive concentrated (`div_lt_one`).
- `quota_and_decisiveness`: top margin = top share −
  decisive quota, positive iff top exceeds quota; equal
  quotas ⇒ margin difference = top share reduction.
- `amendment_and_stability`: blocking threshold =
  1 − amendment quota; higher quota ⇒ lower threshold;
  threshold zero iff quota one.
- `participation_and_incentives`: participation/manager
  share gaps, sign forms; manager income gap = share gap
  · profit; monitoring cost reduction.
- `output_investment_comparison`: output/investment gaps,
  sign/zero forms; per-capita gap = output gap/population
  (`sub_div`).
- `downside_and_claims_cover`: loss/claims reductions;
  cover surplus = assets + reserves − claims per design,
  ≥ 0 iff claims within cover; surplus difference =
  claims reduction.
- `broad_income_distribution`: broad income = broad share
  · profit per design; gap = share gap · profit; top
  income likewise; zero share gap ⇒ equal broad income.
- `dominance_and_tradeoff_constitutions`: dominance on
  stated outcome criteria iff output/investment/broad
  share/participation gaps ≥ 0 and loss/claims/top/
  concentration reductions ≥ 0; higher output + lower
  pool ⇒ no dominance either direction on those two.
- `joint_constitutional_comparison`: higher broad floor
  weight + higher broad amendment quota + claims in
  cover ⇒ broad floor higher, pool + blocking threshold
  lower, surpluses ≥ 0, broad income gap form.
- `scale_and_units_constitutional`: payout scaling scales
  floor/pool; common output scaling leaves ratio
  unchanged (`mul_div_mul_left`); per-capita·population
  = output.
- `comparative_constitutional_economics` (headline):
  under floor/quota/cover conditions — broad floor
  higher, pool + blocking threshold lower, claims
  covered, output + broad income gap forms, surplus
  difference = claims reduction.

## NEGATIVE

- `single_holder_decisive_NEGATIVE`: same witness record,
  broad top share 3/5 vs decisive quota 1/2 ⇒ criterion
  fails, top share reduction 0, positive reduction leg fails.
- `amendment_quota_one_NEGATIVE`: same record, concentrated
  quota 1 ⇒ quota-order hypothesis fails, blocking threshold
  0, lower broad threshold leg fails.
- `floor_weight_one_NEGATIVE`: same record, concentrated
  floor weight 1 ⇒ weight-order hypothesis fails, pool 0,
  lower broad pool leg fails.
- `output_gain_broad_loss_NEGATIVE`: same record, broad
  broad share 1/5 ⇒ broad-share criterion fails, gap 0,
  positive gap leg fails.

## Witness (concrete)

Population 50, payout 1000, profit 300. Concentrated:
floor weight 1/5, broad 1/5, top 3/5, concentration 2/5,
amendment quota 3/5, decisive quota 1/2, manager 1/10,
monitoring 20, participation 2/5, output 950, investment
200, loss 120, claims 900. Broad: floor weight 3/5,
broad 3/5, top 1/5, concentration 1/5, amendment 3/4,
decisive 1/2, manager 3/10, monitoring 10, participation
4/5, output 1000, investment 250, loss 60, claims 750.
Assets 800, reserves 100; surpluses 0, 150. Floors 4, 12;
pools 800, 400. Broad incomes 60, 180, gap 120. Output
gap 50, investment gap 50, loss reduction 60, claims
reduction 150. Blocking thresholds 2/5, 1/4. Top margins
1/10, −3/10. 22 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Population, payout, profit | Floors, pools, per-capita values |
| Floor weights | Floor/pool trade-off |
| Broad/top shares, concentration | Share gaps, index reduction/ratio |
| Amendment/decisive quotas | Blocking thresholds, top margins |
| Manager shares, monitoring costs | Manager incomes, cost reduction |
| Participation | Participation gap |
| Outputs, investments, losses | Gaps, loss reduction |
| Claims; assets, reserves | Cover surpluses, claims reduction |

No institution supplied or claimed; supplied = parameters
and outcomes a constitutional comparison would report.

## Built on / not claimed / honest gaps

Built on `ConstitutionComparison` (1094),
`GovernanceComparison` (1088), `CaptureConcentration`
(1083), `VotingPower` (1081), cited as proved there. Not
claimed / gaps: no institution in hand; supplied numbers
≠ parameters/outcomes of any real constitution, firm,
cooperative or state; positive gap ≠ design performs
better; dominance on stated criteria ≠ welfare,
legitimacy or Shariah-compliance ranking; top margin
above quota ≠ proof of real control (nor below, of its
absence); higher amendment quota ≠ stability/protection;
legal enforceability (1413); operational integrity
(1414); pilots (1415); release (1416); matched comparison
(1410); out-of-sample validation (1411); endogenous
ownership formation; strategic voting/coalitions/
amendment dynamics; causal attribution; join to landed
GE; no real numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain claim — first full check is integration build +
axiom harvest. Main risks: `GovernanceComparison.mix`
citations with implicit `{ι}`/`[Fintype ι]`/`[Nonempty ι]`
and `@`-explicit instances; `CaptureConcentration`
citations with implicit `{s}`/`{k}`; `VotingPower`
citations with `[DecidableEq ι]` present for
`quota_proper`/`complement_blocks` but omitted in the
landed `single_decisive_iff`, all transcribed with
`@`-explicit instances; `div_lt_div_of_pos_right`/
`div_lt_one`/`sub_div`/`mul_div_mul_left` forms; `ring`
on floor scaling with division; tuple indices in
joint/headline projections; import weight of
`ConstitutionComparison`/`VotingPower`. Audit: 1061 lines,
33 declarations, 33 qualified `#print axioms` in
declaration order, fields one per line, clean token audit
(no sorry/admit, no lambda, no tool mentions).

## Headline witness fix

- `headline_witness`: the concrete witness record satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
- Changed: all four NEGATIVEs. Old arithmetic legs. New same record forms. One named criterion fails in each. The matching conclusion leg fails.
- Not compiled in this round: no local compile verdict; CI is the verdict.
Composition OPEN: `cited_constitutional_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.
