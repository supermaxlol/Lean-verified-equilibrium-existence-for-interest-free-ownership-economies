# Stage 508: CrraCycle

Status: PROVED

File: [`formal/CrraCycle.lean`](../../formal/CrraCycle.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 11 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

The recurring cycle without log utility over risk.

Household `h` has relative risk aversion `1 + δ_h` over next period's wealth, `δ_h > 0`, and values consumption now
and wealth later by `log c + γ logU`, where `logU` is the log certainty equivalent of stage 504.
Risk aversion therefore differs across households and from one, while the elasticity of
substitution between now and later is one.

(i) `joint_optimal`, `joint_unique`: consuming `y/(1+γ)` and holding the Kuhn–Tucker portfolio of size `γ y/(1+γ)`
    is the best affordable plan; consumption and state wealth of a best plan are unique.
(ii) `cstep_exists`, `cstep_pos`, `cstep_unique`: the cycle of stage 491 with these portfolios has exactly one
     next state, with positive savings.
(iii) `cpath_exists_unique`: exactly one path for each sequence of realised states.
(iv) `caccounts`, `ctotal_step`: the resource accounts and the one-period bound on total savings.

Limits: the elasticity of substitution between consumption and wealth is one, which is what makes the
saving rate constant; with a different elasticity it would depend on prices and is not treated. Later
transfers are not foreseen. `path_of` is the general path construction.

## Witness/NEGATIVE backfill
- `cstep_exists_witness`: concrete `crraWitnessEconomy` (one state/project/household, `θ = K = ![1]`, `c = ![0]`, payoff `![![2]]`, beliefs `![1]`, saving rate `1/2`, pooling `0`), `δ = fun _ => 1`, savings `![4]`, state `0`; both hypotheses checked and `cstep_exists` applied.
- `cstep_exists_NEGATIVE`: same economy/`δ`/state, named hypothesis `hS` (positive savings) dropped at `![-4]`; no CRRA step exists, since its equilibrium budget would spend `-4` at positive prices on nonnegative holdings.
- Composition: `cstep_exists` composes stage 504's `crra_exists` with the stage-491 next-savings rule. Unit elasticity and unforseen transfers, as above, unchanged.
