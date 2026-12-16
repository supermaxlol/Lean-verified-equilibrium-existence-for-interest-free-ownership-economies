# Stage 904 — GrantKeepsEveryone (the equal grant keeps every household in)

Status: PROVED

File: [`formal/GrantKeepsEveryone.lean`](../../formal/GrantKeepsEveryone.lean) (3 audited declarations; imports Mathlib, `NoGrantConcentration`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 903 showed that without the grant (`λ = 1`) a less patient household's share goes to zero.
Here any grant at all (`λ < 1`, `γ > 0`) stops that, whatever the patience weights.

* `floor_pos`: the Stage 885 floor `(1 - λ)γ / n / (1 + γ)` is strictly positive.
* `not_vanish`: no household's share converges to zero.
* `grant_contrast`: for the same patience weights and start, `λ = 1` sends the less patient
  share to zero, while every `λ < 1` keeps it above the floor from date 1 on.

## Not claimed

Where the shares settle with unequal patience and three or more households.
