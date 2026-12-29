# Curvature below log on finite trees

Module: `formal/CoreBelowLog.lean`. Label: **PROVED** (finite trees, all households working). Author: Shehzad Ahmed.

Above log curvature (`σ > 1`), the core proves existence by flattening utility below a small consumption floor and using the upper bound `1 / (σ - 1)` together with unbounded loss near zero. Every one of those three properties reverses when curvature lies between zero and one (`0 < σ < 1`): utility is bounded below at zero by `-1 / (1 - σ)` and unbounded above as consumption grows.

This module replaces flattening with the natural lower bound of CRRA utility below log and proves finite-tree vote equilibria with uniform capital and consumption bands when every household works.

## Main results

- `u_zero`, `floor_le`, `continuousOn_Ici`, `strictMonoOn`: for `0 < σ < 1`, `crraUtility σ` takes the finite value `-1 / (1 - σ)` at zero and is continuous and strictly increasing on all `x ≥ 0`.
- `not_tendsto_atBot`, `flatBelow_no_upper_bound`: utility neither diverges to `-∞` at zero nor admits a finite upper bound after flattening, showing why the `σ > 1` clamp route cannot be reused verbatim.
- `vote_equilibrium_on_treeA`, `node_boundsA`: every finite shock tree admits a vote equilibrium with supergradient slopes and explicit positive consumption floors for working households.
- `bands_sigA`, `bandsA_of_voteBaseA`: one uniform band of capital and compute capacity serves all finite trees within the levy and closure limits when `0 < σ_j < 1` and `0 < ℓ_j` for every household `j`.
- `witness_yearly_half`: the yearly two-household economy with `σ = 1 / 2` for both households satisfies `BandsA` by direct application of `bands_sigA`.
- `nonworker_floor_zero_NEGATIVE`: when a household has zero labour (`ℓ_j = 0`), the worker-income consumption floor collapses to zero.

## Scope boundaries

- The infinite horizon on top of `BandsA` is closed in `CoreBelowLogForever.lean`.
- Households that never work (`ℓ_j = 0`) and mixed profiles straddling `σ = 1` remain open in this route.
