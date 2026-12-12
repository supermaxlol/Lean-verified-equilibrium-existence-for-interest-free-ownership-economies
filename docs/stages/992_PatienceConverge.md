# Stage 992: PatienceConverge (households that save by patience: the share path converges, ordered by patience)

File: [`formal/PatienceConverge.lean`](../../formal/PatienceConverge.lean) (6 audited declarations; imports Mathlib, `ManySaverConverge`, `ManySaverOrder`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx). Label: **PROVED** for the claims above.

Stage 885 showed that a log saver with patience `β_i` carries the fraction `β_i` of its total
wealth into the next date, and it put that rule on one path with issuance: the joint path
`s ↦ issue(β s / Σ β s)`. It proved that a stationary split exists. It left uniqueness and
convergence open. Stage 909 showed that this joint path is the many-saver map of Stages 984 to 990
with saving fractions `κ = β`. So those stages apply.

Assume `γ > 0`, `0 ≤ λ < 1` and `β_i > 0` for every household.

* `joint_eq_path`: the joint path of Stage 885 is the many-saver path with `κ = β`.
* `joint_converges`: there is exactly one stationary split, and the joint path converges to it
  from every starting split on the simplex, including splits where some households hold nothing.
* `joint_rate`: the distance falls geometrically, with the factor `ρ < 1` of Stage 986.
* `patience_order`: in the limit, a strictly more patient household holds a strictly larger
  share. Equally patient households hold equal shares (`patience_tie`).
* `limit_floor`: in the limit every household holds at least `(1 - λ)γ/n/(1 + γ) > 0`, however
  impatient it is.

So with the saving rule that log utility gives, ownership does not concentrate on the most
patient household. It settles at one split, ordered by patience, with a positive floor for
everyone.

## Not claimed

Stage 885 also showed that this rule can require borrowing against future grants. The path with
the no-borrowing limit binding is Stage 993. Utility other than log, where the saving fraction
depends on returns, is not covered.

## Builds on

Stages 988 (`ManySaverConverge`) and 970 (`ManySaverOrder`), both imported, Stage 885
(`GrantSaving`), Stage 909 (`ConstrainedShares`) and Stages 984 to 990.
