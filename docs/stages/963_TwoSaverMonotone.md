# Stage 963: TwoSaverMonotone (the two-saver share map is increasing and keeps shares in [0, 1])

Status: PROVED

File: [`formal/TwoSaverMonotone.lean`](../../formal/TwoSaverMonotone.lean) (8 audited declarations; imports Mathlib, `TwoSaverSplit`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

The share map `g` of Stage 961, with `κ₁, κ₂ > 0`, `γ ≥ 0` and `0 ≤ λ ≤ 1`.

* `ratio_mono`: the saving-weighted share `κ₁ x / (κ₁ x + κ₂ (1 - x))` is increasing on `[0, 1]`.
* `g_mono`: `g` is increasing on `[0, 1]`.
* `g_mem`: `g` maps `[0, 1]` into `[0, 1]`.
* `g_cont`: `g` is continuous at every point of `[0, 1]`.
* `path_mem`, `path_up`, `path_down`: the share path `x_{t+1} = g(x_t)` stays in `[0, 1]`. It is
  increasing if its first step goes up, and decreasing if its first step goes down.

## Not claimed

The limit. That is Stage 964.
