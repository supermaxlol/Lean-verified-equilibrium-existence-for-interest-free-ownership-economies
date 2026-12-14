# Stage 964: TwoSaverConverge (the two-saver share path reaches the unique split from any start)

Status: PROVED

File: [`formal/TwoSaverConverge.lean`](../../formal/TwoSaverConverge.lean) (3 audited declarations; imports Mathlib, `TwoSaverMonotone`, `TwoSaverUnique`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Two households save the fractions `κ₁, κ₂ > 0`. New issuance grows the share base by `γ > 0`, and
the part `1 - λ > 0` of it is shared equally.

* `limit_fixed`: if the share path converges, its limit is a fixed point of `g`.
* `converges`: from every starting share `x₀ ∈ [0, 1]`, the share path converges to the unique
  split `x*` of Stages 961 and 962.
* `converges_frugal`: if `κ₂ < κ₁`, the share of household 1 converges to a limit strictly
  between `1/2` and `1`.

The argument: `g` is increasing (Stage 963), so the path moves one way and stays in `[0, 1]`. A
bounded monotone path converges. Its limit is a fixed point by continuity, and the fixed point is
unique by Stage 962.

## Not claimed

A rate of convergence, and the case of three or more savers.
