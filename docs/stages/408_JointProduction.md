# Stage 408: joint same-date equilibrium of production and ownership demand

Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 6 declarations with qualified `#print axioms` lines (4 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)). Source: [`formal/JointProduction.lean`](../../formal/JointProduction.lean).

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

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_joint_exists` applies `joint_exists` to two buyers with cash `3` and unit parameters, `θ = 1`, `K = 10`; positive aggregate demand at `q0 = 1` is proved from the score at holding `1`.
* NEGATIVE: `joint_exists_NEGATIVE` drops `hK : 0 < K` in the same economy (positive demand rechecked) with `K = -1`: capacity would lie in the empty `Icc 0 (-1)`, so no joint equilibrium exists.
* Composition: The headline composes CRRA demand with quadratic-cost supply at one price; the witness checks its demand hypothesis from primitives.
* Hollow test: Price, capacity and holdings are derived jointly; the economy and technology are supplied. Label unchanged: PROVED.
