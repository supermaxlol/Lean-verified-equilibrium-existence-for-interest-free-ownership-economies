# Stage 953: LabourChoice (labour chosen, not given)

Status: PROVED

File: [`formal/LabourChoice.lean`](../../formal/LabourChoice.lean) (5 audited declarations; imports Mathlib). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

So far labour weights were primitives. Here a household chooses how much to work. It has
non-labour income `m ≥ 0` (for example capital income), wage `w > 0`, and weight `φ > 0` on
leisure. Working `ℓ ∈ [0, 1)` gives utility

  `u(ℓ) = log (m + w ℓ) + φ log (1 - ℓ)`.

* `lstar_mem`: when `φ m ≤ w`, the choice `ℓ* = (w - φ m) / ((1 + φ) w)` lies in `[0, 1)`.
* `foc`: at `ℓ*`, `w (1 - ℓ*) = φ (m + w ℓ*)`. The marginal gain from work equals the marginal
  loss of leisure.
* `optimal`: `u(ℓ) ≤ u(ℓ*)` for every feasible `ℓ < 1`.

The proof uses only `log x ≤ x - 1`, applied to both terms, and the first-order condition.

## Not claimed

Labour supply inside the full economy, where `w` and `m` depend on the capital stock. Stage 954 gives the corner case and how labour responds to non-labour income.
