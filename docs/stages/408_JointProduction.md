# Stage 408: joint same-date equilibrium of production and ownership demand

Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 4 clean audits `[propext, Classical.choice, Quot.sound]`). Source: [`formal/JointProduction.lean`](../../formal/JointProduction.lean).

## What is proved
The enterprise takes the price as given and chooses capacity in [0, K] at cost k²/(2θ). The buyers are the accepted CRRA households. Both act at the **same** price. `joint_exists`: if some buyer demands a positive amount at some positive price, there is a price at which all of the following hold at once:
* the capacity choice is optimal;
* every buyer's holding is a global optimum;
* holdings clear the chosen capacity;
* production cost is covered by sale proceeds (no borrowing).

Proof: intermediate value theorem on excess demand, using the accepted continuity and monotonicity of actual CRRA demand.
`discrete_menu_no_joint`: with a discrete capacity menu, a joint equilibrium can fail to exist, so the continuum assumption matters. `joint_every_date`: the result holds at every date of a sequence of such economies.
## Limits
* one issue at a time;
* not joint with the secondary ownership market of the same date;
* quadratic (convex) cost only;
* no uniqueness claim.
