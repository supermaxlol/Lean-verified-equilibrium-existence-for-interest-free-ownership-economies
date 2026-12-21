# Stage 1373: Endogenous human capital

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 12
(1372–1376): education, skills, training, productivity and
human-capital investment. The landed base derives labour
supply/hours at a wage, pays output out as capital income
plus wages (`LabourCapitalCRS.exhaust`,
`WageGrant.euler_exhaust`), depreciates physical capital,
and splits revenue between wages and ownership
(`AutomationOwnership.income`); grep of `formal/` for human
capital / education / skill finds no landed stage deriving
the skill stock (only a passing mention in
`WorkerSavingPartialDepreciation`). Labour arrives with its
productivity supplied. This stage derives skill
accumulation, the investment that builds it, and who
receives its returns, in a scalar economy. Stage 1372
(lifecycle household economy) is drafted in parallel and
prose-cited only, not imported. stage integrated in v2.32 only; not
integrated, not compiled locally (no Lean toolchain or
oleans available in this workspace).

## Model

`HumanCapitalEconomy`: current `skill` stock, `learningRate`
converting education time and the existing stock into new
skill, `depreciation` (obsolescence) rate, `wagePerSkill`
price per effective unit, `discount` factor,
`learningEfficiency` converting investment spending into
skill, quadratic `investmentCost` curvature, `capture`
fraction of the return appropriated by others (employer
capture of firm-specific skills, credential rents,
non-portability), `fixedTrainingCost`, `wageShare` of
revenue. Accumulation:
`nextSkill = (1 - depreciation + learningRate * ed) * skill`
at education time share `ed`; investment spending `i` buys
`learningEfficiency * i` units of next-period skill at unit
price plus quadratic cost.

## Results

- `accumulation_law`: next skill = skill +
  `(learningRate * ed - depreciation) * skill`; zero
  education time decays the stock by exactly the
  depreciation fraction; monotone in education time.
- `maintenance_threshold_iff`: skill does not fall iff
  education time clears `depreciation / learningRate`,
  exactly maintained at the threshold, strictly rising
  above it; threshold positive whenever depreciation is.
  Standing still costs education time.
- `skill_path`: constant education time gives the landed
  `BalancedGrowthPath.tech` path at the derived rate
  `learningRate * ed - depreciation`; constant at
  maintenance time, growing every period above it, positive
  while the growth factor is.
- `wage_productivity_link`: earnings = `wagePerSkill *
  skill`; premium = wage per skill × skill gap; earnings
  ratio = skill ratio; doubling skill doubles earnings;
  next earnings = growth factor × current earnings;
  earnings while training fall short by exactly the
  education-time share (foregone earnings priced).
- `investment_optimum`: investment derived from returns.
  Private net marginal return
  `(1 - capture) * discount * wagePerSkill *
  learningEfficiency - 1`; optimal investment = net return
  / `investmentCost`, exact quadratic profit gap, maximised
  profit `privateNetReturn ^ 2 / (2 * investmentCost)`,
  positive investment optimal iff the captured-adjusted
  return clears the unit price.
- `capture_wedge`: capture in `(0, 1)` puts privately
  optimal investment below the social optimum by exactly
  `capture * socialGrossReturn / investmentCost`.
- `credit_constraint`: investment capped at current
  resources `m` (human capital cannot be pledged); below
  the unconstrained optimum the constrained optimum is the
  cap, every feasible level does weakly worse, and the
  profit loss is exactly `investmentCost / 2 *
  (optimalInvestment - m) ^ 2`, strictly positive when the
  cap binds, zero when it does not.
- `training_threshold_iff`: a programme raising skill by
  `Δ` at fixed cost is weakly worthwhile iff `Δ ≥
  fixedTrainingCost / (discount * wagePerSkill)`; threshold
  rises with the fixed cost.
- `obsolescence_and_recovery`: destroying fraction `φ` of
  skill leaves `(1 - φ) * skill`, destroys `φ * skill`,
  cuts earnings by the same fraction; recovery investment
  `φ * skill / learningEfficiency` restores the stock, any
  less leaves it strictly below pre-shock; full
  obsolescence leaves zero.
- `payback_horizon`: return `annual` per period against
  upfront `cost` pays back iff the remaining horizon clears
  `cost / annual`; strictly short below it. Scalar form of
  the lifecycle margin (1372 treats it in full).
- `return_incidence`: skill-driven revenue gain `ΔR` raises
  household income by wage channel `wageShare * wsh h * ΔR`
  plus ownership channel `(1 - wageShare) * θ h * ΔR`
  (landed `AutomationOwnership.income`); wage-only
  households get only the first.
- `cited_human_capital_legs_beside_headline`: `BalancedGrowthPath.tech_succ
  / tech_pos / tech_zero`, `AutomationOwnership.income_total
  / assetless_income / income_tendsto`,
  `LabourCapitalCRS.scale / exhaust` (skill as effective
  labour; output paid out as capital income plus wages),
  `WageGrant.euler_exhaust / wage_pos`, cited whole with
  qualified names (`ModifiedGoldenRule.mpk`,
  `WageGrant.wage`).

## NEGATIVE

- `depreciation_outruns_NEGATIVE`: positive education does
  not imply rising skill. Below maintenance time, education
  time is strictly positive while skill and earnings
  strictly fall. Investment below the replacement rate is
  decline at a slower speed, not growth.
- `capture_NEGATIVE`: at full capture the private net
  return is exactly `-1`, the private optimum is strictly
  negative, and every positive investment loses money —
  while the social net return and socially optimal
  investment are strictly positive. Skill only others are
  paid for is skill nobody builds.
- `ownership_unchanged_NEGATIVE`: human-capital investment
  does not raise ownership. Ownership share zero stays
  zero, ownership income is zero before and after a
  skill-driven revenue gain, the whole gain is the wage
  channel, strictly less than the revenue gain when that
  channel captures only part of it. Becoming more
  productive is not becoming an owner.

## Witness (concrete)

Skill 4, learning rate 1/2, depreciation 1/10, wage per
skill 3, discount 4/5, learning efficiency 1/2,
investment-cost curvature 2, capture 1/10, fixed training
cost 6/5, wage share 3/5. Maintenance time 1/5; education
time 3/10 grows skill 4 → 21/5, earnings 12 → 63/5,
earnings while training 42/5, path at 441/100 after two
periods and constant 4 at maintenance time; education time
1/10 lets skill fall to 19/5; premium over skill 2 is 6 at
ratio 2; social gross return 6/5 vs private 27/25, optimal
investment 1/25 vs social optimum 1/10, maximised profit
1/625; credit cap 1/50 binds with profit 3/2500, exactly
1/2500 below optimum; training threshold gain 1/2, unit
gain worth 6/5 net; quarter of skill obsoleted: skill 3,
earnings 9, recovery investment 2 restoring 4; cost 3 at
annual 3/2 pays back exactly at horizon 2, short at 1; full
capture: private net return -1, private optimum -1/2,
social optimum 1/10, investing 1/10 loses 11/100.
`witness_concrete` exhibits all of it (34 conjuncts;
arithmetic checked independently of the Lean).

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Learning rate, depreciation rate | Maintenance threshold; skill path and growth rate |
| Wage per skill, discount factor | Wage/productivity link, premium, foregone earnings |
| Learning efficiency, investment-cost curvature | Optimal investment and profitability threshold |
| Capture fraction | Capture wedge vs social optimum |
| Credit cap `m` (constraint result) | Constrained optimum and exact cap loss |
| Fixed training cost | Training threshold in the skill gain |
| Obsolescence fraction `φ` | Obsolescence loss and recovery price |
| Wage share | Incidence decomposition; all three NEGATIVEs |
| Linear accumulation law, quadratic cost | Payback horizon threshold |
| Landed tech path, incidence split, CRS exhaustion, wage exhaustion | — (cited as proved there) |

## Built on / not claimed

Built on `BalancedGrowthPath`, `AutomationOwnership`,
`LabourCapitalCRS`, `WageGrant` (all landed, grep-verified
signatures in `formal/`), cited as proved there. Not
claimed: skill inside the general production equilibrium
(wage per skill supplied, not cleared against effective
labour supply); the Stage 1372 lifecycle join (age-varying
horizons, retirement, education financed from lifecycle
saving — `payback_horizon` is only its scalar shadow);
heterogeneous ability and sorting into education;
signalling vs productivity in credential returns; general
vs firm-specific skill with endogenous portability deriving
the capture fraction; optimal subsidy correcting the wedge
or the credit cap (measured, not corrected); that capture
is full or education below maintenance in any real economy;
any empirical number.

CI risk: stage is integrated, integrated in v2.32; no local
toolchain/oleans, so the integration build and axiom
harvest are the first full compiler check. Main risks: the
cited-bundle restatements in `cited_human_capital_legs_beside_headline`
matching sources exactly (especially
`LabourCapitalCRS.exhaust` with `ModifiedGoldenRule.mpk` /
`WageGrant.wage` qualification, and the `nhds` restatement
of `income_tendsto`, mirroring Stage 1370's draft);
`field_simp`/`ring` closing the optimum, wedge and recovery
identities; `div_le_iff₀`/`div_lt_iff₀`/`lt_div_iff₀`
argument-order in the threshold proofs; `simp` closing the
maintenance-path constancy after unfolding
`BalancedGrowthPath.tech`; `norm_num` evaluating
`min (1/25) (1/50)` in the witness; `nlinarith` hints in
`credit_constraint` and `ownership_unchanged_NEGATIVE`.

Fix note. New `human_capital_headline` joins investment, capture, skill path and wage legs. `headline_witness` applies it. `headline_NEGATIVE` drops positive capture. Status stays PARTIAL. OPEN: education time against production labour. Pair already present on re-check (2026-12-21 backfill): no formal change this round, note only. Corrected count: 4 NEGATIVE theorems in total (3 stage NEGATIVEs above plus `headline_NEGATIVE`); 42 declarations, each with a qualified `#print axioms`. Not compiled locally this round; no compile claim — CI verdict is the parent's to obtain. Label remains PARTIAL, not upgraded.
Composition OPEN: `cited_human_capital_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.
