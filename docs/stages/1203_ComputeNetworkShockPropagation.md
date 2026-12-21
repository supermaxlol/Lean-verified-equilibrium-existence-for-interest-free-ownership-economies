# Stage 1203: ComputeNetworkShockPropagation

**Status: PARTIAL.** Finite network, fixed coefficients, productivity
assumed. No substitution, no endogenous network formation, no cyclic
claims clearing beyond the Leontief form.

## What this stage does

Compute operators buy compute services from each other, so a shock at
some nodes propagates. Nodes `J` sit on the input–output network of
Stages 1070/1078/1081 (`A g j` = service `g` per unit gross output at
`j`, gross output serves final demand when `x = A x + c`), with the
stochastic shortfall language of Stage 1191 and the solvency
quantifiers of Stage 1192.

## Results

- `propagation_multiplier`: a non-negative final-demand shock `Δf`
  raises gross output at every node by at least the direct shock;
  total response ≥ total direct shock, equality iff the induced input
  requirement `A (x' - x)` vanishes node by node; `A = 0` recovers the
  shock itself. Also `∑ j, Δf j ≤ nodeShortfall x' x`.
- `demand_drop_bounded_compute`: demand drop `c' ≤ c` served with
  `0 ≤ x' ≤ x` node by node (Stage 1078 `demand_drop_bounded`
  instantiated); total loss bounded by baseline total output.
- `propagation_bound_margin`: column sums of `A` at most `ρ < 1`
  give `(1 - ρ) * total output loss ≤ total demand drop`: multiplier
  at most `1 / (1 - ρ)`, tightening with the productivity margin.
- `technology_shock_transmission`: a unit-cost increase (`w * l`
  rising node by node, the form a Stage 1188 technology state takes)
  raises the ownership price at every node under Stage 1081's scaled
  productivity hypothesis; final-demand value increase = owners'
  residual increase + unit-cost increase on gross output (Stage 1081
  `income_identity` at both prices). Incidence lands downstream.
- `ownership_vs_debt_links`: ownership links transmit proportional
  loss to every downstream node without cut-off and never pay more
  than was earned upstream (Stage 1076 `own_reaches`, `own_total_le`);
  a debt link cuts off at the first shortfall (`debt_cut_off`).
  Continuous propagation under equity, discontinuous under fixed
  claims.
- `network_shortfall_mass`: expected system shortfall (Stage 1191
  `shortfallMass`) is monotone in capacity loss `ℓ`; loss in binding
  states passes through in full (exactly `∑ s, μ s * ℓ s`), loss
  absorbed by slack does not register. Common-mode loss dominates
  slack-absorbed loss of equal size.
- `network_amplification` (NEGATIVE): for every bound, a productive
  single-node network (`r < 1`) whose unit final demand needs gross
  output above the bound; at `r = 1` no non-negative gross output
  serves unit demand (Stage 1078 `unproductive_fails`).
  Diversification across nodes does not bound system loss near the
  productivity boundary.
- `local_viability_not_system_viability` (NEGATIVE): every node
  law-solvent (Stage 1192 `LawSolvent`) does not imply zero expected
  system shortfall. Input to Stage 1204: system viability is not the
  conjunction of project viabilities.

Definitions: `Serves` (Leontief serving relation), `nodeShortfall`
(total unmet gross requirement against node capacities). 12
declarations, each with `#print axioms`.

## Built on

Stage 1070 `ProductiveNetwork` (`network_output`, `fixed_nonpos`,
`mulVec_sub`); Stage 1078 `NetworkResilience`
(`output_mono_demand`, `demand_drop_bounded`, `unproductive_fails`);
Stage 1081 `IntegratedNetwork` (`income_identity`); Stage 1076
`SupplyChainRisk` (`own_reaches`, `own_total_le`, `debt_cut_off`);
Stage 1191 `StochasticComputeDispatch` (`shortfallMass`); Stage 1192
`StochasticComputeSolvency` (`LawSolvent`). All section-implicit
citations supply named arguments.

## Supplied vs derived

Supplied: network matrix `A` and its productivity (plus scaled
transpose productivity for prices), demand shock, unit-cost increase,
capacity loss by state, law `μ`, link types. Derived: multiplier and
equality case, margin bound, price transmission with incidence
identity, equity/debt contrast, shortfall pass-through, both
NEGATIVE boundaries.

## Corrections to the design

- Stages 1201 (loss incidence) and 1202 (common-mode failures) are
  not in `formal/` (1201/1202 integrated-only at integrateding time), so they
  are not cited. Incidence is stated through the price/residual
  channels of Stage 1081, and common-mode loss through binding-state
  capacity loss in `network_shortfall_mass`; both slot in later
  without restatement.
- The design's placeholder `shockOutput` definition is replaced by
  the `Serves` relation plus existence from Stage 1070
  `network_output`, matching how the base network stages state
  results (no choice-based output function).
- `technology_shock_transmission` is proved as price monotonicity
  under the scaled-productivity hypothesis Stage 1081 already
  requires for ownership prices, rather than via
  `value_added_identity` alone, which does not sign the price change.

## Not claimed

That local solvency plus a reserve bounds system shortfall (Stage
1204). That ownership links make the system viable: only that they
do not cut off. Joint shock laws across nodes beyond the
binding/slack distinction. Any number about a real network.

Manifest, lakefile and axiom-log entries follow CI confirmation.

## Backfill audit

Witness: `propagation_multiplier_witness` applies
`propagation_multiplier` by name at the single-node network
`J = Unit`, `A = 1 / 2`, `f = 0`, `x = 0`, unit shock `Δf = 1` served
by `x' = 2`: output rises by `2 ≥ 1`, in total and in `nodeShortfall`
against baseline. NEGATIVE: `propagation_multiplier_NEGATIVE` drops
the single named hypothesis `hΔ` (non-negative shock) in the same
model (`hA`, `hP`, `hx` retained); shock `Δf = -1` served by
`x' = -2` makes the conclusion `-1 ≤ -2` fail. Both carry qualified
`#print axioms`. Label: PARTIAL, retained, not upgraded. Not compiled
in this backfill round; no CI verdict in evidence.
