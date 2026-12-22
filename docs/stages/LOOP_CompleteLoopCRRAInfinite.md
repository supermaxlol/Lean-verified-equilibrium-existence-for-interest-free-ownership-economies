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

- The index set has the stated finite or nonempty structure [[DecidableEq J]].
- The economy primitives are given [P].
- The value `σ` is given [σ].
- The value `m M ρlo k` is given [m M ρlo k].

#### group unsure

- The infinite horizon resource, band and uniform discount conditions hold [H].

### `crra_slack`

#### Primitives

- The index set has the stated finite or nonempty structure [[DecidableEq J]].
- The economy primitives are given [P].
- The value `σ` is given [σ].
- The value `m M ρlo k` is given [m M ρlo k].
- The value `L` is given [L].
- The value `t` is given [t].

#### Conditions on size

- Compute demand at unit cost fits capacity at the band top [hD].

#### Supplied, not derived

- The supplied capital path is an infinite horizon equilibrium [hL].

#### group unsure

- The infinite horizon resource, band and uniform discount conditions hold [H].

### Bundled fields

#### `DemandAtBand`

##### Conditions on size

- Compute demand at unit cost at the band top fits total capacity [DemandAtBand.demand_fits].

#### `IHyp`

##### Conditions on size

- Lower band condition holds, expanded under Bot [IHyp.bot].
- Uniform discount bound is below one [IHyp.k_lt_one].
- Every discounted return factor in band is at most uniform bound [IHyp.hk].

##### group unsure

- Finite horizon conditions hold, expanded under CBase [IHyp.base].
