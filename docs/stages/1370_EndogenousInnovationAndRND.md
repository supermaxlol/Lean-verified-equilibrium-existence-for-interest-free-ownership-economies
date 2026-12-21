# Stage 1370: Endogenous innovation and R&D

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 11 (general
production theory): innovation, research investment,
technological adoption and productivity growth. The landed
base supplies technology growth as an exogenous factor
(`BalancedGrowthPath.tech` at a given rate `g`), automation
incidence, obsolescence capital loss, and network technology
shocks; no landed stage derives the innovation rate from
research incentives (grep of `formal/` for innovation/R&D
finds no landed file). This stage derives it in a scalar
quality-ladder economy. stage integrated in v2.32 only; integrated in v2.32,
not compiled locally.

## Model

`InnovationEconomy`: current `productivity`, quality `step`
per successful innovation, `arrival` rate per unit of
research intensity (success probability `arrival * x`, the
linear-hazard region stated as a hypothesis where used),
`spillover` fraction of the gain leaked to rivals and not
privately appropriable, quadratic research-cost curvature
`researchCost`, fixed `adoptionCost`, `displacement` fraction
of incumbent value destroyed, `wageShare` of revenue. Prices
normalised so a unit of productivity gain is a unit of
revenue.

## Results

- `research_optimum`: research investment derived from
  returns. Private marginal gain
  `(1 - spillover) * arrival * (step - 1) * productivity`;
  optimal intensity `privateMarginalGain / researchCost`,
  exact quadratic profit gap, maximised profit
  `privateMarginalGain ^ 2 / (2 * researchCost)`, positive
  research optimal iff private marginal gain positive.
- `private_underinvestment`: with spillover in `(0, 1)`,
  privately optimal research is exactly the fraction
  `1 - spillover` of the socially optimal intensity, hence
  strictly below it — the underinvestment wedge, quantified.
- `adoption_threshold_iff`: adoption weakly profitable iff
  `step ≥ 1 + adoptionCost / productivity`; threshold rises
  with adoption cost. Invention and adoption are separate
  margins.
- `spillover_gap`: rival absorbing the spillover stands
  between old productivity and the innovator's; innovator's
  lead exactly `(1 - spillover) * (step - 1) * productivity`;
  full spillover erases the lead.
- `creative_destruction_displacement`: incumbent value `V`
  displaced to `(1 - displacement) * V`, exactly
  `displacement * V` destroyed, zero at full displacement.
- `growth_accounting`: expected next productivity
  `= productivity * (1 + growthRate)`,
  `growthRate = (arrival * x) * (step - 1)` (extensive ×
  intensive margin), nonnegative, zero iff research or
  arrival is zero given a genuine step.
- `balanced_innovation_rate`: under the stated scaling
  hypothesis `researchCost = κ * productivity`, optimal
  research `(1 - spillover) * arrival * (step - 1) / κ` and
  balanced innovation rate
  `(1 - spillover) * (arrival * (step - 1)) ^ 2 / κ` are
  independent of the productivity level; the path is the
  landed `BalancedGrowthPath.tech` path at the derived rate.
  Without scaling, no constant rate is claimed.
- `innovation_incidence`: revenue `R → step * R` raises
  household income by wage channel
  `wageShare * wsh h * ((step - 1) * R)` plus ownership
  channel `(1 - wageShare) * θ h * ((step - 1) * R)` (landed
  `AutomationOwnership.income`); wage-only households get
  only the first.
- `cited_technology_legs`: `BalancedGrowthPath.tech_succ /
  tech_pos / tech_zero`, `AutomationOwnership.income_total /
  assetless_income / income_tendsto`,
  `HardwareObsolescenceShocks.capital_loss / loss_pos /
  negative_running_value_at_zero_scrap`,
  `ComputeNetworkShockPropagation.technology_shock_transmission`,
  cited whole with named arguments.

## NEGATIVE

- `duplication_NEGATIVE`: more R&D spending need not raise
  aggregate productivity. Under perfect duplication (two
  programmes, same idea, aggregate arrival driven by
  `max x₁ x₂`), doubling spending from one programme at `x`
  to two at `x` leaves the aggregate gain exactly unchanged
  and strictly lowers net aggregate return.
- `owners_capture_all_gain_NEGATIVE`: innovation gains can
  bypass wages entirely. Wage share falling
  `wageShare → wageShare / step` as revenue rises
  `R → step * R` leaves the wage bill exactly flat; owners
  capture the full positive gain `(step - 1) * R`.

## Witness (concrete)

Productivity 2, step 3/2, arrival 1/4, spillover 1/2,
research-cost curvature 1/2 (κ = 1/4 under scaling), adoption
cost 1/2, displacement 1/3, wage share 1/2. Social marginal
gain 1/4, private 1/8, optimal research 1/4 vs social optimum
1/2, maximised profit 1/64, adoption gain 1/2 clearing
threshold step 5/4, growth rate 1/32, expected next
productivity 33/16, innovator 3 vs rival 5/2, incumbent value
6 displaced to 4, duplicated research gaining the same 1/16
while netting 1/32 vs 3/64 unduplicated, path reaching 33/16
after one period, revenue 8 → 12 with wage bill flat at 4 and
owners gaining the full 4. `witness_concrete` exhibits all of
it.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Quality step, arrival rate | Optimal research intensity and its value |
| Spillover and displacement fractions | Private/social underinvestment wedge |
| Research-cost curvature, adoption cost | Adoption threshold in the step |
| Wage share | Innovator's lead over spillover-fed rivals |
| Linear arrival hazard, quadratic cost | Displaced incumbent value |
| Perfect duplication (NEGATIVE) | Growth-accounting identity |
| Cost scaling `researchCost = κ * productivity` (balanced rate) | Balanced innovation rate under scaling |
| Landed tech path, incidence split, obsolescence and network-shock statements | Incidence decomposition; both NEGATIVEs |

## Built on / not claimed

Built on `BalancedGrowthPath`, `AutomationOwnership`,
`HardwareObsolescenceShocks`,
`ComputeNetworkShockPropagation` (all landed, grep-verified
in `formal/`), cited as proved there. Not claimed: innovation
inside Stage 1371's general production equilibrium; research
labour drawn from production labour (no resource constraint
coupling `x` to output); patent/licensing design endogenising
spillover; chosen step size or multi-step ladders; optimal
subsidy correcting the wedge (measured, not corrected);
welfare ranking beyond the stated net-return comparison; that
wage shares do fall as in the NEGATIVE (only that innovation
alone does not prevent it); any empirical number.

CI risk: stage is integrated, integrated in v2.32; no local
oleans, so the integration build and axiom harvest are the
first full compiler check. Main risks: the cited-bundle
restatements in `cited_technology_legs` matching their
sources exactly (especially
`technology_shock_transmission` and the `nhds` restatement of
`income_tendsto`), `field_simp`/`ring` closing the
optimal-research and balanced-rate identities,
`div_le_div_right` in `adoption_threshold_iff`, and the
witness `norm_num` computations over the unfolded
definitions.

Fix note. `headline_witness` applies `research_optimum` and `private_underinvestment` at the witness economy. `headline_NEGATIVE` drops positive research cost. Status stays PARTIAL. OPEN: research labour under a resource constraint. Pair already present on re-check (2026-12-21 backfill): no formal change this round, note only. Corrected count: 3 NEGATIVE theorems in total (2 stage NEGATIVEs above plus `headline_NEGATIVE`); 30 declarations, each with a qualified `#print axioms`. Not compiled locally this round; no compile claim — CI verdict is the parent's to obtain. Label remains PARTIAL, not upgraded.
