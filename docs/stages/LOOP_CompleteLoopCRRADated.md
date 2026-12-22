# CRRA owners facing a changing return

Module: `CompleteLoopCRRADated.lean`. Label: **PROVED** for the owner's problem on any return
path with `β R_{t+1}^{1-σ} ≤ k < 1`. The general equilibrium with CRRA owners on the production
core is in `CompleteLoopCRRAProduction`. Author: Shehzad Ahmed.

Reuses Stage 768 (`CRRAValueIteration.T_hom`, `attain`, `obj_hom`) one date at a time, and Stage
1178's `savingShare` for the constant-return comparison.

| Result | Content |
| --- | --- |
| `z_rec`, `z_bounds` | Value coefficients `z_t = ∑_n ∏_{j<n} ρ_{t+j}` solve `z_t = 1 + ρ_t z_{t+1}` and lie in `[1, 1/(1-k^{1/σ})]`. |
| `dated_crra_bellman` | At every date and wealth, `A_t W^{1-σ}/(1-σ)` (with `A_t = z_t^σ`) is the greatest one-step value given `A_{t+1}`, attained at `sOpt t = ρ_t z_{t+1}/z_t`. |
| `step_bellman` | One date of the problem for any return and continuation `z₁^σ`: value `(1+ρz₁)^σ`, saving fraction `ρz₁/(1+ρz₁)`. Reused by the finite-horizon equilibrium. |
| `sOpt_const` | At a constant return the dated rule is Stage 1178's `savingShare`. |
| `constant_rule_fails_NEGATIVE` | `σ = 2`, `β = 1/4`, return 4 then 1: optimal fraction `1/3`, constant-return rule `1/4`, strictly lower value. |

## Assumptions

### `dated_crra_bellman`

#### Primitives

- The value `t` is given [t].
- The value `W` is given [W].
- The condition `0 < W` holds [hW].

#### group unsure

- The return path discount conditions hold [H].

### `step_bellman`

#### Primitives

- The condition `0 < σ` holds [hσ].
- The condition `σ ≠ 1` holds [hσ1].
- The condition `0 < β` holds [hβ].
- The condition `0 < R` holds [hR].
- The value `W` is given [W].
- The condition `0 < W` holds [hW].

#### Conditions on size

- The condition `β * R ^ (1 - σ) < 1` holds [hk].

#### Supplied, not derived

- The value `σ β R z1` is given [σ β R z1].
- The condition `0 < z1` holds [hz1].

### Bundled fields

#### `PathHyp`

##### Primitives

- Curvature is positive [PathHyp.σ_pos].
- Curvature is not one [PathHyp.σ_ne_one].
- Patience is positive [PathHyp.β_pos].

##### Conditions on size

- Uniform discount bound is below one [PathHyp.k_lt_one].
- Every discounted return factor is at most the bound [PathHyp.bound].

##### Supplied, not derived

- Every return is positive [PathHyp.R_pos].
