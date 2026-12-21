# Stage 1369: Input substitution and complementarity

**Status: PARTIAL.** Milestone 11 (general production theory),
roadmap `ROADMAP_1367_1416.md`: general relationships between
labour, capital, energy, compute and intermediate goods.
stage integrated in v2.32 only; integrated in v2.32, not compiled. Stages 1367
and 1368 are stages integrated in v2.32 and are not imported; citations
are landed stages only.

## Model

A `FactorSystem` over a general input index `ι` (labour,
capital, energy, compute, intermediates are values of `ι`;
`fiveInputSystem` exhibits them at `Fin 5`): CES weights,
elasticity of substitution `sigmaSub`, fixed cost budget,
Leontief unit requirements and stocks. Factor demand is the
landed Stage 870 CES demand formula read as conditional factor
demand at fixed cost budget — supplied, not derived from CES
cost minimisation. Notation kept distinct: `sigmaSub` is the
elasticity, `gammaCompute` is the compute exponent in the
landed Cobb-Douglas output function, and `1 - sigmaSub` is the
denominator exponent whose sign is the regime distinction.

## Results

- `regime_trichotomy`: complement (`sigmaSub < 1`), unit
  (`= 1`), or substitute (`> 1`), exactly one.
- Denominator sign: one price rises, others fixed — CES
  denominator rises in the complement regime, falls in the
  substitute regime, unchanged at unit elasticity.
- `cross_demand_response` (headline): demand for input `k`
  when input `j`'s price rises falls strictly (complements),
  is unchanged (unit), rises strictly (substitutes), for every
  input pair.
- `cross_share_response`, `share_eq_expenditure`: expenditure
  share has the same regime sign; spending is budget times
  share. Cheaper complementary input raises the other's share;
  cheaper substitute lowers it.
- `own_demand_falls_of_le_one`: own-price demand fall in the
  complement and unit regimes (substitute regime open, below).
- `compute_labour_threshold`: cheaper compute raises labour
  demand exactly in the complement regime, leaves it unchanged
  at unit elasticity, lowers it in the substitute regime.
- Increasing differences (discrete supermodularity / Edgeworth
  complementarity): marginal gain rises with the other input;
  product and Leontief minimum both have it.
- `leontief_cap_of_feasible`, `essential_input_caps_output`:
  output capped by every stock/requirement ratio; a missing
  essential input caps output at zero at every price and
  elasticity.
- `cited_landed_legs`: Stage 870 gross substitutes at
  elasticity at least one and failure below one; Stage 1170
  wage level rising as compute gets cheap, constant wage
  share, no substitution past a missing input, bottleneck
  output cap; Stage 815 caps by hardware/energy/compute/
  network/demand.

## NEGATIVE

- `cheaper_compute_need_not_raise_labour_NEGATIVE`: identical
  compute price fall `1 → 1/2`, labour price fixed: labour
  demand falls `1/2 → 1/3` at `sigmaSub = 2` (exact), unchanged
  at `sigmaSub = 1`, rises at `sigmaSub = 1/2`. The sign is not
  pinned without the elasticity regime.
- `supermodularity_does_not_pin_gross_sign_NEGATIVE`: product
  aggregator has increasing differences while the CES gross
  cross response is positive at `sigmaSub = 2` and negative at
  `sigmaSub = 1/2`. Edgeworth and gross complementarity are
  different notions.

## Witness

`witness_bool`: labour/compute, unit weights and budget.
`sigmaSub = 2`, compute price `1 → 2`: labour demand and share
`1/2 → 2/3`; unit elasticity labour demand stays `1/2`;
bottleneck caps feasible output at `3` (compute `6/2`, before
labour `4/1`), output `3` feasible. `five_input_caps`:
requirements `1,2,1,2,1`, stocks `10,8,6,6,9`, caps
`10,4,6,3,9`, compute binds, output `3` feasible.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Input index, weights, elasticity `sigmaSub` | Regime trichotomy |
| Cost budget (fixed; no scale effect) | Denominator sign by regime |
| CES conditional-demand formula (Stage 870 form) | Cross-demand and cross-share signs |
| Unit requirements and stocks | Own-demand fall for `sigmaSub ≤ 1` |
| Prices; which input is labour/compute | Compute-labour threshold |
| Two-input aggregator for increasing differences | Product/min increasing differences |
| Landed Stage 815/870/1170 statements | Bottleneck and essential-input caps; both NEGATIVEs |

## Built on / not claimed

Built on Stage 1170 (`ComputeFactorSubstitution`), Stage 870
(`CESGrossSubstitutesBoundary`), Stage 815
(`EnergyAllocation`), and through 1170 Stages 1167/1169/1136 —
all grep-verified in `lean-work/formal/`, cited with named
arguments. Not claimed: derivation of the demand formula from
CES cost minimisation; own-price response in the substitute
regime; nested CES with pair-specific elasticities; endogenous
budget/output scale (all responses are substitution effects at
fixed budget); equilibrium input-price formation; any real
elasticity regime, wage, employment or welfare conclusion.

## CI risks

stage is integrated, integrated in v2.32; no local oleans, so the
integration build and axiom harvest are the first full compiler
check. Main risks: `cited_landed_legs` restatements matching
landed signatures exactly (named arguments used throughout);
`norm_num` computations in the Bool witness and NEGATIVE
(`Fintype.sum_bool`, rpow at exponent `-1`, structure
projection reduction under `simp [boolSystem]`); `![...]`
evaluation at `Fin 5` indices in `five_input_caps`;
`split_ifs`/`linarith` in `min_increasingDifferences`;
defeq steps where `feasibleOutput` is passed as Stage 1136
`Feasible` and where `factorDemand` is rewritten to denominator
form by `rfl`. Import weight: `CESGrossSubstitutesBoundary`
pulls the integrated-economy chain.

Fix note. `headline_witness` applies `cross_demand_response`, `cross_share_response` and the bottleneck cap at the two input system. `headline_NEGATIVE` drops the substitute regime. Status stays PARTIAL. OPEN: cost minimisation deriving CES demand.

## Backfill audit (1365–1369 round)

Witness + NEGATIVE pair already present in formal, so no Lean
change: `headline_witness` applies `cross_demand_response` and
`cross_share_response` by name at `boolSystem 2`, and
`headline_NEGATIVE` drops the single named substitute-regime
hypothesis `1 < sigmaSub` in the same `boolSystem` model (at
`sigmaSub = 1 / 2` the conclusion reverses). No separate
`Witness1369` module. Count checked against formal: 30
declarations, 30 qualified `#print axioms` lines. Label
remains PARTIAL (CES demand derivation from cost minimisation
OPEN); not upgraded. Not compiled in this round — note-only
alignment; CI is the verdict.
