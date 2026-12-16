# Stage 941: TieLimitShares (where tied savers end up)

Status: PROVED

File: [`formal/TieLimitShares.lean`](../../formal/TieLimitShares.lean) (3 audited declarations; imports Mathlib, `TieConvergence`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

On Stage 940's path, with `S` nonempty, `γ > 0` and `λ < 1`:

* `share_identity`: each saver's share is the average saver share plus its average gap to the
  others, `s_i = (M + Σ_{j ∈ S} (s_i - s_j)) / k`.
* `share_limit`: every saver's share tends to `M / k = ((1 + λ γ) + k c) / ((1 + γ) k)`.
* `floor_after_one`: every non-saver holds the floor `c / (1 + γ)` from date one on.

So the path settles: the tied savers end with equal shares, and everyone else with the floor.
Which of Stage 930's continuum of rest points is reached is the equal one, for this class of
paths.

## Not claimed

The limit when the tied savers save unequal fractions.
