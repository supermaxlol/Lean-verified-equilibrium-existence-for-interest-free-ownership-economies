# Stage 1417 — AIProductiveCapital

# Autonomous productive capital (Stage 1417)

Roadmap 1417--1466, Milestone 21 (1417--1421), Stage 1417: formalise
robots, compute and autonomous production systems as productive capital.
This stage opens the post-wage branch. Its question is narrow: what is
the stock, how do its components aggregate, and when is the aggregate
productive? Distribution of the resulting output is not this stage's
question and is not answered here.

The restricted layer is a three-component stock -- robots, dispatched
compute and trained models -- aggregated linearly at supplied service
weights into effective autonomous capital, with output proportional to
that aggregate at supplied productivity. Linear aggregation is a
modelling choice with a stated consequence: no single component is
essential, in contrast to the Cobb--Douglas essentiality of compute in
Stage 1167 (`ComputeAugmentedProduction.no_compute_no_output`). Whether
real robot, compute and model services substitute linearly is an
empirical question this layer does not settle; what it fixes is the
accounting that any later substitution technology must respect --
non-negativity, monotonicity, homogeneity and the zero-stock boundary.

**Results.**

* `effective_nonneg`, `output_nonneg`: non-negative stocks at
  non-negative weights give non-negative effective capital and output.
* `effective_pos_of_compute`: one positive component at a positive
  weight already makes effective capital positive; no component needs
  the others to be present.
* `output_pos`: positive productivity and positive effective capital
  give positive output.
* `output_mono_robots`: output is monotone in the robot stock, other
  components fixed; likewise for compute (`output_mono_compute`).
* `effective_smul`, `output_smul`: scaling every component by `c`
  scales effective capital and output by `c` (constant returns in the
  autonomous stock at fixed productivity).
* `value_split`: the service value of the stock splits exactly into
  robot, compute and model parts; nothing is double counted.
* `zero_stock_no_output` (NEGATIVE): with every component at zero,
  output is zero at any productivity. Autonomous capital is not a
  free input that produces from nothing.
* `one_component_zero_still_positive` (NEGATIVE, against essentiality):
  robots at zero with compute positive still gives positive output, so
  a claim that each component is individually indispensable is false
  in this aggregation.
* `bridge_compute_augmented`: positive effective capital, labour and
  compute give positive Stage 1167 output with the autonomous stock in
  the goods-capital role.
* `witness_nonvacuous`: stated numbers at which output is `18`, so the
  hypotheses are jointly satisfiable with positive output.

**Built on.** Stage 1167 (`ComputeAugmentedProduction.Y`,
`output_pos`, `no_compute_no_output` -- compute as a productive input,
and the essentiality boundary this aggregation deliberately relaxes).

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| robot, compute and model stocks | effective autonomous capital |
| service weights for the three components | output and its sign |
| productivity | monotonicity, homogeneity, value split |
| the linear aggregation form | zero-stock and non-essentiality boundaries |

**Status: PARTIAL.** The stock, its aggregation and the sign,
monotonicity and scaling properties are proved as stated. How the
stock is accumulated, maintained, financed and owned, and whether
linear aggregation fits any real technology, are later stages
(1422--1426) and empirical work, not claimed here.

**Not claimed.** Any equilibrium, any ownership or income claim, any
number about a real economy.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`GeneralProductionTechnology.essentiality_not_decided_by_axioms`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
