# Stage 1367: General production technology

**Status: PARTIAL.** Milestone 11 (general production theory),
first stage. stage integrated in v2.32 only: integrated in v2.32, no repo
edits. The landed programme's production side is Cobb--Douglas
(Stage 1005 two-factor, Stage 1167 three-factor with compute);
this stage states the general technology axioms that form is an
instance of, derives what the axioms alone imply, and marks
which Cobb--Douglas conclusions do not follow from the axioms.
Drafts 1317--1366 are not imported or cited; landed modules
only.

## Model

`Technology I` over a finite input set `I`: output map,
returns-to-scale `degree`, and five axiom fields --
`output_zero` (no output from no input), `output_nonneg`,
`monotone` (free disposal), `concave`, `homogeneous`
(`output (c • x) = c ^ degree * output x` for `c > 0`,
pointwise). `Essential T i` and `Feasible T q x` are separate
predicates, not axioms. Marginal products enter as a supplied
schedule `m` with supplied regularity at the bundle in
question: ray derivative `∑ i, m i * x i` for Euler, the
supergradient inequality for cost/profit characterisation.
Regularity is not derived from concavity (the Leontief kink is
the standing reminder).

## Results

- `output_combo_ge_min`: concavity implies quasiconcavity.
- `feasible_combo_and_disposal`: input requirement sets are
  convex; feasibility survives free disposal.
- `ray_returns_bounds`: concavity + `output 0 = 0` alone bound
  returns along rays -- scaling down by `c ≤ 1` loses at most
  proportion `c`, scaling up by `c ≥ 1` gains at most
  proportion `c`. Average product along a ray is nonincreasing.
- `degree_le_one_of_pos_output`: positive output somewhere
  forces `degree ≤ 1`. Increasing returns are excluded by
  concavity, not assumed away.
- `euler_general` (headline): ray-derivative regularity +
  homogeneity of degree `r` give `∑ i, m i * x i = r * output x`,
  by differentiating `c ↦ c ^ r * output x` at `c = 1`. No
  functional form assumed.
- `euler_residual_and_exhaustion`: residual is exactly
  `(1 - r) * output x`; CRS exhausts, DRS at positive output
  leaves a strictly positive residual marginal-product payments
  do not distribute. Recipient of the residual is an ownership
  question, not decided here.
- `cost_min_of_supergradient` / `profit_max_of_supergradient`:
  prices proportional to marginal products + supergradient
  inequality give cost minimisation for the produced target
  and profit maximisation over all nonnegative bundles.
  `cost_eq_lam_degree_output`: total cost `= lam * r * output x`.
- `cost_scaling_crs`: under CRS, cost minimisation and cost
  scale linearly in the output target.
- `cesOutput_homogeneous_and_nonneg`: CES aggregate
  `(∑ i, a i * (x i) ^ ρ) ^ (1 / ρ)` is nonnegative and
  homogeneous of degree one for all `ρ ≠ 0`. CES concavity for
  `ρ ≤ 1` is **not** proved or claimed; CES is not exhibited as
  a `Technology` instance, and the `ρ → 0` Cobb--Douglas limit
  is not touched.
- Concrete instances: `weightedLinear` (CRS), `leontiefTechnology`
  (CRS, both inputs essential), `sqrtTechnology` (degree `1/2`).
- `essentiality_not_decided_by_axioms`: linear technology has
  non-essential input 0, Leontief has both essential; both
  satisfy every axiom.
- `cobb_douglas_cited`, `compute_augmented_cited`: landed
  Stage 1005 / 1167 results cited whole (Euler, positive factor
  prices, marginal products as partial derivatives, factor-price
  scale invariance; three-factor shares, recovery at `γ = 0`,
  compute essentiality at `C = 0`).
- `cobb_douglas_shares_constant`: wage bill `= (1 - α) * output`,
  rent bill `= α * output` at every positive bundle, derived
  from the landed definitions. Constant shares are a property
  of the functional form.

## NEGATIVE

Two, both genuine:

- `factor_shares_not_pinned_NEGATIVE`: `2 * x 0 + x 1` and
  `x 0 + 2 * x 1` both satisfy every axiom at CRS, both produce
  `3` at `(1, 1)` with genuine ray-derivative marginal products,
  yet input 0's share is `2 / 3` under one and `1 / 3` under
  the other. Concavity + monotonicity + CRS do not pin factor
  shares; division of output needs functional form, prices, or
  an institutional rule.
- `increasing_returns_NEGATIVE`: `x ↦ x ^ 2` is homogeneous of
  degree 2 and monotone on nonnegative inputs but not concave;
  marginal-product payment at `x = 1` is `2 > 1 = output`
  (exhaustion fails in the deficit direction) and profit at
  prices `(1, 1)` is unbounded above, so no price-taking profit
  maximum exists. Dropping concavity breaks both exhaustion
  and price-taking existence.

## Witness

`witness_sqrt`: `sqrtTechnology` at input `(4, 9)` produces
`5`, degree `1 / 2`, feasible for target `5`; marginal products
`(1 / 4, 1 / 6)` pay `5 / 2 = (1 / 2) * 5`, residual `5 / 2`
(via `euler_general` itself). Ray derivative and supergradient
inequality are discharged at this bundle (componentwise
`(sqrt (y i) - sqrt (x i)) ^ 2 ≥ 0` bounds), so cost
minimisation at prices `(3, 2) = 12` × marginal products (cost
`30`, minimal among bundles producing at least `5`) and profit
maximisation at output price `12` (maximal profit `30`) hold
with verified hypotheses.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Output map, degree, five axiom fields of `Technology` | Quasiconcavity; convexity of input requirement sets; free disposal |
| Marginal schedule `m` + ray-derivative regularity at `x` | General Euler identity; residual `(1 - r) * output`; CRS exhaustion, DRS positive residual |
| Supergradient inequality at `x`; prices `w`, multiplier `lam`, output price `p` | Cost minimisation; profit maximisation; cost `= lam * r * output` |
| CRS (`degree = 1`) + a cost minimiser for target `q` | Scaled minimiser for `c * q`, cost scales by `c` |
| CES weights `a ≥ 0`, exponent `ρ ≠ 0` | CES nonnegativity and degree-one homogeneity |
| Landed Cobb--Douglas definitions/results (1005, 1167) | Constant factor shares `(1 - α, α)`; cited Euler/prices/essentiality |
| none | Degree bound `degree ≤ 1` from concavity + positive output; ray returns bounds |
| none | Both NEGATIVEs; essentiality undecided by axioms |

## Built on / not claimed

Built on Stage 1005 (`FactorPrices`: `output`, `wage`, `rent`,
`euler`, `prices_pos`, `hasDerivAt_L`, `hasDerivAt_K`,
`homogeneous`) and Stage 1167 (`ComputeAugmentedProduction`:
`Y`, `rentC`, `wageC`, `rC`, `factor_shares`,
`euler_augmented`, `recovers_factor_prices`,
`no_compute_no_output`) -- names and signatures grep-verified
against `lean-work/formal/`; all arguments explicit there, cited
with named arguments. Not claimed: CES or Cobb--Douglas
concavity (neither exhibited as a `Technology` instance),
existence of marginal products/supergradients from concavity,
uniqueness of cost minimisers (no strict concavity), any
equilibrium (Stage 1371), any real technology's concavity or
homogeneity, and any allocation of the DRS residual between
owners.

## CI risks

Not compiled: no local oleans, stage is integrated; the
integration build and axiom harvest are the first full compiler
check. 1,126 lines, 28 declarations, 28 qualified
`#print axioms` lines. Main risks, in order:

1. Mathlib names used from memory: `Real.strictConcaveOn_sqrt`,
   `Real.hasDerivAt_sqrt` (derivative form absorbed by
   `congr_deriv` + `norm_num`), `Real.sqrt_eq_rpow`,
   `Real.rpow_lt_rpow_of_exponent_lt`, `Ioi_mem_nhds`,
   `le_div_iff₀`, `Finset.sum_div`, `HasDerivAt.congr_of_eventuallyEq`
   argument order.
2. Definitional unfolding of structure projections in `show`
   steps (concrete technologies, witness output/supergradient/
   ray function) and `simp [weightedLinear]` evaluating the
   essentiality counterexample and the share-NEGATIVE outputs.
3. `simpa` closing the Euler derivative normalisation
   (`degree * 1 ^ (degree - 1) * output`) and the ray-bound
   combination with the zero bundle.
4. `fin_cases` + `simp`/`norm_num` witness arithmetic on
   `Fin 2` if-then-else bundles.

## Priority 1 and 3 audit

`witness_sqrt` already applies the Euler, cost and profit results at the square root technology. The existing NEGATIVE results use the same technology axioms. No Lean change was needed.

## Backfill audit (1365–1369 round)

Witness + NEGATIVE pair already present in formal, so no Lean
change: `witness_sqrt` applies `euler_general`,
`cost_min_of_supergradient` and `profit_max_of_supergradient`
by name at `sqrtTechnology`/`witnessInput` with hypotheses
discharged, and `increasing_returns_NEGATIVE` drops the named
concavity axiom in the same technology-axiom model (with
`factor_shares_not_pinned_NEGATIVE` beside it). No separate
`Witness1367` module. Count checked against formal: 28
declarations, 28 qualified `#print axioms` lines. Label
remains PARTIAL; not upgraded. Not compiled in this round,
note-only alignment; CI is the verdict.
