# Stage 930: TieContinuum (under a tie, resting ownership is not pinned down)

Status: NEGATIVE

File: [`formal/TieContinuum.lean`](../../formal/TieContinuum.lean) (3 audited declarations; imports Mathlib, `ConstrainedShares`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 919 showed that when several households tie at the top patience, any split of the capital
among them is optimal. This stage shows the matching fact for ownership shares. Take the issuance
rule of Stage 909 with `γ > 0` and `λ < 1`.

* `tie_rest`: for every distribution `θ` on the simplex, the shares `s = issue θ` are a rest
  point of saving then issuance, for the saving fractions `κ_i = θ_i / s_i`. These fractions are
  zero exactly where `θ` is zero, so `θ` can be put on any tied set.
* `tie_distinct`: different `θ` give different rest points.

So with a tie there is a continuum of resting ownership distributions, one for each way the
tied households divide their saving. The model does not say which one is reached.

## Not claimed

That a given split of the capital in Stage 919 produces a given `θ`;
which rest point a path reaches.
