# Stage 975: JointResources (where output goes in the economy with chosen labour)

Status: PROVED

File: [`formal/JointResources.lean`](../../formal/JointResources.lean) (2 audited declarations; imports Mathlib, `LabourCapitalCRS`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Capital per unit of labour `k > 0`, total labour `L > 0`, worker labour `L_w`. The holder earns
the net return `ρ = (R(k) - 1) k` per unit of labour on capital `kL`, plus the wage on its own
hours `L - L_w`. Workers earn the wage on `L_w`.

* `resources`: holder consumption `ρL + w(L - L_w)`, worker consumption `w L_w` and replacement
  of worn capital `δ k L` add up exactly to output `A (kL)^α L^(1-α)`.
* `holder_cons_pos`: if the holder's hours are non-negative and `ρ > 0`, its consumption is
  positive.

So the joint stationary state of Stage 966 uses all output and no more: nothing is created or
lost between production, wear, and the two kinds of household.

## Not claimed

That consumption equals income out of steady state.
