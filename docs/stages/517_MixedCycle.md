# Stage 517: MixedCycle

Status: PROVED

File: [`formal/MixedCycle.lean`](../../formal/MixedCycle.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 7 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

The recurring cycle with any constant relative risk aversion.

The cycle of stage 508, with household risk aversions `1 + δ_h`, `δ_h > −1`, above, at and below one together.
Consumption now and wealth later are valued by `log c + γ Val`, where `Val` is the log certainty equivalent of stage 516.

(i) `joint_optimal`: consuming `y/(1+γ)` and holding the Kuhn–Tucker portfolio of size `γ y/(1+γ)` is the best
    affordable plan, also against plans worth nothing in some states when `δ < 0`.
(ii) `joint_unique`: an equally good plan with positive wealth in every state has the same consumption and state wealth.
(iii) `mstep_exists`, `mstep_unique`: exactly one next state. Positivity and the accounts are `CrraCycle.cstep_pos`,
      `caccounts` and `ctotal_step`, which hold for every `δ`.
(iv) `mpath_exists_unique`: exactly one path for each sequence of realised states.

Limits: the elasticity of substitution between consumption now and wealth later is one; later transfers are not
foreseen; risk neutrality and other utilities are not covered.

## Witness/NEGATIVE backfill
- `joint_optimal_witness`: one state/project, `γ = 1`, `y = 2` (candidate consumption/saving `1`), `π = ![1]`, `R = ![![1]]`, `δ = 0`, Kuhn–Tucker `q = u = ![1]`, alternative `c = 1/2`, `v = ![1/2]`; every hypothesis checked and `joint_optimal` applied.
- `joint_optimal_NEGATIVE`: same data/portfolio, named hypothesis `hb` (affordability) dropped at `c = 2`, `v = ![1]` costing `3 > y = 2`; all other hypotheses hold and the conclusion fails, since it would give `log 2 ≤ log 1 = 0`.
- Composition: `joint_optimal` composes stage 516's `MixedCrra.bound_all` with `key_real`; `mstep_exists` composes stage 516's `mixed_exists`. Elasticity one, unforseen transfers, no risk neutrality, as above.
