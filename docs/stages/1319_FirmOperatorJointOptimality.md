# Stage 1319: Firm-operator joint optimality

**Module:** `formal/FirmOperatorJointOptimality.lean`
**Status: PARTIAL**

## Objective

Milestone 1 of the closure programme: derive production, input
demand, operator dispatch, capacity and replacement choices jointly
in one tuple, instead of one subsystem at a time. The base had each
leg separately — Stage 1169 firm derived demand, Stage 1136 joint
input choice, Stage 1153 heterogeneous unit costs, Stage 1154
merit-order dispatch, Stage 1161 capacity Nash, Stage 1239 supply
and dispatch correspondences, Stage 1250 supply attainability as
the exact supply interval, Stage 1150 replacement requirement,
Stage 1173 funding — but no one choice tuple satisfying all legs at
the same compute quantity, dispatch, capacity profile and
replacement quantity. Heterogeneous requirements
`req : J → ι → ℝ` with common input prices `q : ι → ℝ` are carried
throughout, closing the heterogeneous-requirement gap the closure
map names for this stage.

`Environment` collects the supplied data (production parameters,
fixed factors, compute price, requirements, input prices, shared
input supplies, capacity-game spending and charges, capacity price,
funding sources, dated stock/investment/depreciation paths).
`Choice` is the tuple: output, compute, dispatch, input demand,
capacity, replacement — each field own line, own type.
`JointOptimal` conjoins the original legs with the original
definitions: Stage 1167 output at the chosen compute, Stage 1169
profit maximality, Stage 1239 supply best response aggregating to
the chosen compute within shared inputs, frontier input demand
`req j k * dispatch j`, Stage 1161 capacity Nash at the profile the
dispatch is bounded by, Stage 1150 replacement equal to the
requirement and to the investment path, Stage 1173 funding of goods
investment plus the replacement bill. Nothing is restated.

## What is proved

- `compute_eq_cstar`: the compute leg is pinned — any jointly
  optimal tuple chooses exactly Stage 1169 `Cstar`, by strict profit
  maximality against the tuple's own maximality, non-negativity of
  compute read off the dispatch bounds.
- `joint_pinned`: the joint derivation from one tuple. Compute is
  `Cstar`; output is Stage 1167 output at `Cstar`; expenditure is
  the compute share `p * compute = γ * output` (Stage 1169
  `demand_derived`); marginal product equals price
  (`marginal_at_cstar`); dispatch is a feasible merit-order dispatch
  (Stages 1154/1239) and a Stage 1239 dispatch best response at unit
  costs (`dispatchBR_identification`); input demand is the unique
  cost-minimal frontier plan for each operator's dispatch at
  positive input prices (Stages 1136 `cost_bound`, 1153
  `frontier_unique`); capacity satisfies the Stage 1161
  corner-or-marginal-revenue dichotomy per operator
  (`best_response_iff`); replacement equals the Stage 1150
  requirement and the compute stock is preserved across the date
  (`trichotomy`); the funding identity bounds goods investment plus
  the replacement bill by saving plus retained cash (Stage 1173).
- `joint_exists_of_attainable`: construction. A capacity Nash
  profile, a supply best response there aggregating to `Cstar`
  within shared inputs, investment meeting the replacement
  requirement and the funding identity at the replacement bill
  assemble into one jointly optimal tuple with identified
  components.
- `joint_exists_of_interval`: the dispatch leg derived through
  Stage 1250 `heterogeneous_interval_exact` — `Cstar` in the exact
  heterogeneous supply interval at a Nash profile gives an
  attaining supply best response. Shared-input feasibility of every
  such response remains a hypothesis; Stage 1250's merit-order
  infeasibility example is exactly the obstruction.
- `witness_joint`: non-vacuity witness (below).

15 audited declarations, each with `#print axioms` under fully
qualified names.

## Witness

`witnessEnv` / `witness_joint`: two operators, one input,
heterogeneous requirements `1` and `2` at unit input price, compute
price `1` — a tie for the cheap operator, shutdown for the dear one.
`γ = 1 / 2`, `K = L = 4` give derived demand `1` and output `2`
(`witness_cstar`). Dispatch is concentrated on the cheap operator,
shared input supply `1` binds exactly, input demand `1` and `0`.
Capacity `2` per operator is the Stage 1161 symmetric Nash profile
at spending `8`, unit charges `1 / 2 + 1 / 2` (`witness_nash`, via
`symmetric_nash_exists`), total capacity `4`. Replacement `1` holds
a stock of `4` against total depreciation rate
`1 / 8 + 1 / 16 + 1 / 16 = 1 / 4`; funded with goods investment `2`,
replacement bill `3 * 1`, saving `4`, retained cash `1`. Every leg
non-degenerate, all hypotheses discharged through the construction
theorem.

## NEGATIVE

- `capacity_inadequacy_no_joint`: total capacity below derived
  demand `Cstar` admits no jointly optimal tuple at that profile —
  firm optimality pins compute at `Cstar`, dispatch bounds aggregate
  to at most total capacity. Joint-tuple form of Stage 1250 capacity
  adequacy; price or demand-side adjustment is not optional.
- `joint_not_pinned_at_tie`: at a cost tie (`tieEnv`, both unit
  costs equal to price) two jointly optimal tuples agree on compute,
  capacity and replacement and differ in dispatch — the whole unit
  of derived demand can sit on either operator, input demand with
  it. Dispatch and the input split are set-valued at ties (Stage
  1239); joint optimality manufactures no selection.

## Supplied vs derived

Supplied: compute price and input prices (price formation is Stage
1320); fixed factors `K`, `L` and factor prices; the capacity Nash
profile in the construction (Stage 1161 symmetric profile or a
supplied asymmetric one — asymmetric existence not claimed);
shared-input feasibility of the attaining dispatch; stock,
investment and depreciation paths; funding sources; production
parameters and requirements.

Derived: the joint tuple itself and every leg read off it at the
same quantities — compute as `Cstar`, output, expenditure share,
marginal-product pricing, feasible merit-order dispatch as a
dispatch best response, unique frontier input demand, capacity
dichotomy, stock-preserving replacement, funding bound — plus
construction from attainability and from the supply interval, and
the two NEGATIVE boundaries.

## Built on / imports

Imports `OperatorSupplyAttainability`, `FirmComputeInvestmentFunding`,
`JointComputeFactorChoice`, `ComputeAugmentedProduction`. Composes
Stage 1169 (`Cstar`, `profit`, `profit_max`, `demand_derived`,
`marginal_at_cstar`, `cstar_pos`), Stage 1167 (`Y`, `rC`), Stage
1136 (`Feasible`, `unitCost`, `cost_bound`), Stage 1153
(`unitCostOp`, `FeasibleOp`, `frontier_unique`), Stage 1154
(`FeasibleDispatch`, `MeritOrder`), Stage 1161 (`InvestNash`,
`best_response_iff`, `symmetric_nash_exists`), Stage 1239
(`supplyBR`, `dispatchBR`, `supplyBR_characterisation`,
`dispatchBR_identification`), Stage 1250 (`supplyInterval`,
`heterogeneous_interval_exact`), Stage 1150 (`required`,
`trichotomy`), Stage 1173 (`Funding`) — signatures checked against
source, named arguments supplied where section-implicit parameters
apply. Stage 1317's canonical state is not imported; binding this
tuple to that state is the Stage 1321 assembly.

## Limits / open items

- No equilibrium existence for the whole economy; no price clearing
  (Stage 1320); no household binding (Stage 1318); no canonical-state
  binding (Stage 1321).
- Uniqueness of the joint tuple is false at ties (NEGATIVE above);
  capacity profile uniqueness and entry/exit stability not claimed.
- Shared-input feasibility of the attaining dispatch is supplied,
  not derived — the Stage 1250 obstruction stands.
- Not compiled in this backfill round; any CI verdict,
  manifest, lakefile and axiom-log entries are the parent's to
  record.

**Status: PARTIAL.**

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `joint_pinned_witness` applies `joint_pinned` at the
two operator witness tuple (compute `= Cstar`, expenditure
share); output `2` is in `witness_joint`.

NEGATIVE. `joint_not_pinned_at_tie` gives two joint tuples at tied costs.

OPEN remainder. Attainability of capacity remains a hypothesis of the existence forms.

## Backfill audit (routine, note only)

Witness/NEGATIVE pair already present, so no formal addition.
Headline applied by name: `joint_pinned`, in
`joint_pinned_witness` at `witnessEnv`. NEGATIVE:
`joint_not_pinned_at_tie` — dropping strict cost separation
(the tied-cost `tieEnv`), dispatch is not pinned;
`capacity_inadequacy_no_joint` is the second boundary. Count
corrected above: 15 declarations, each with a qualified
`#print axioms` (the earlier count of 14 predated
`joint_pinned_witness`). Header/note flag: the formal header's
Results list names `witness_joint` but not the later
`joint_pinned_witness`, and its Status paragraph still carries
an integrated/CI-compiles claim; this note does not repeat
that claim and no compilation was run in this round. Label
remains PARTIAL in both header and note; no upgrade.
