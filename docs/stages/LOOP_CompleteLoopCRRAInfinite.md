# CRRA owners in equilibrium forever on the production core

Module: `CompleteLoopCRRAInfinite.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

The limit of the finite-horizon equilibria of `CompleteLoopCRRAProduction`. Capital paths lie in
`[m, M]`; the base's diagonal subsequence (`StochasticCRRAInfinite.diagonal_subsequence`) gives
convergence at every date. Each owner's value coefficient is a sum of products of discount
factors, bounded by a geometric series (`CompleteLoopCRRADated.prodRho_le`), so it converges by
Tannery's theorem (Mathlib `tendsto_tsum_of_dominated_convergence`). Saving fractions, shares and
the capital law pass to the limit.

| Result | Content |
| --- | --- |
| `zR_eq_sum` | A finite-horizon coefficient is a finite sum of products of discount factors. |
| `tendsto_z`, `tendsto_sF`, `tendsto_xF` | Coefficients, saving fractions and shares converge along the subsequence. |
| `limit_is_equilibrium` | Any date-wise limit of finite-horizon equilibria with horizons going to infinity is an infinite-horizon equilibrium. |
| `crra_infinite_equilibrium` | Existence: capital in `[m, M]` from `K0`; capital law with every owner saving the infinite-horizon CRRA optimum `sOpt` (`dated_crra_bellman` at every date); shares positive, summing to one; compute market clears at every date. |
| `crra_slack`, `crra_slack_witness` | With demand at unit cost fitting capacity at the band's top, the compute market clears at unit cost with the quantity output uses, at every date. Witness: capacity 64. Without it the clearing price can exceed unit cost while output still uses unit-cost compute; output at rationed compute is built in `CompleteLoopRationed.rationed_equilibrium`. |
| `crra_infinite_witness` | `witY`, `σ = 2`, band `[1/64, 512]`, `k = 1/2`. |
| `crra_infinite_fails_without_bot_NEGATIVE` | Patience `1/16`, band `[64, 512]`: every other condition holds, the lower band fails, and no infinite-horizon equilibrium stays in the band (date-one capital at most 32). |

Conditions (`IHyp`): those of `CompleteLoopCRRAProduction` plus a uniform bound
`β_i R^{1-σ_i} ≤ k < 1` over the band's returns.

## Assumptions

### `crra_infinite_equilibrium`

#### Primitives

- Equality of J indices can be decided [DecidableEq J].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Owner curvature is given for each owner [σ].
- Lower capital edge, upper capital edge, lower saving factor bound and uniform discount bound are real numbers [m M ρlo k].

#### Bundle, see its fields below

- The infinite horizon resource, band and uniform discount conditions hold [H].

### `crra_slack`

#### Primitives

- Equality of J indices can be decided [DecidableEq J].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Owner curvature is given for each owner [σ].
- Lower capital edge, upper capital edge, lower saving factor bound and uniform discount bound are real numbers [m M ρlo k].
- The date is a natural number [t].

#### Conditions on size

- Compute demand at unit cost at the band top fits total capacity [hD].

#### The object the theorem is about

- The capital path being tested is given at every date [L].

- The capital path is an infinite horizon equilibrium path [hL].

#### Bundle, see its fields below

- The infinite horizon resource, band and uniform discount conditions hold [H].

### Bundled fields

#### `DemandAtBand`

##### Conditions on size

- Compute demand at unit cost at the band top fits total capacity. This is the whole definition, not a field [DemandAtBand P M].

#### `IHyp`

##### Conditions on size

- Lower band condition holds, expanded under Bot [IHyp.bot].
- Uniform discount bound is below one [IHyp.k_lt_one].
- Every discounted return factor in band is at most uniform bound [IHyp.hk].

##### Bundle, see its fields below

- Finite horizon conditions hold, expanded under CBase [IHyp.base].

#### `CBase`

##### Primitives

- Regular primitives hold, expanded under Regular [CBase.reg].
- Every owner curvature is positive [CBase.σ_pos].
- No owner curvature equals one [CBase.σ_ne_one].

##### Conditions on size

- Capital and compute shares sum below one, leaving a positive wage share [CBase.αγ].
- Lower capital edge is positive [CBase.m_pos].
- Lower edge is at most starting capital [CBase.m_le].
- Starting capital is at most upper edge [CBase.le_M].
- Resources at upper edge do not exceed upper edge [CBase.top].
- Lower saving factor bound is positive [CBase.ρlo_pos].
- Every discounted return factor in the band is below one [CBase.hk].
- Every saving factor in the band is at least the lower bound [CBase.hρ].

#### `Bot`

##### Conditions on size

- Least saving from production resources at lower edge stays above lower edge [Bot].

#### `Regular`

##### Primitives

- Every patience is positive [Regular.β_pos].
- Productivity is positive [Regular.A_pos].
- Capital share is positive [Regular.α_pos].
- Capital share is below one [Regular.α_lt_one].
- Depreciation is at most one [Regular.δ_le_one].
- Starting capital is positive [Regular.K0_pos].
- Starting ownership shares are positive [Regular.x0_pos].
- Starting ownership shares sum to one [Regular.x0_sum].
- Labour supply is positive [Regular.Lbar_pos].
- Compute share is positive [Regular.γ_pos].
- Compute share is below one [Regular.γ_lt_one].
- Unit compute cost is positive [Regular.unitCost_pos].
- Compute capacities are nonnegative [Regular.cap_nonneg].

##### Conditions on size

- Total compute capacity is positive [Regular.cap_pos].
