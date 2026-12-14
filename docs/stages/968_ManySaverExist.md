# Stage 968: ManySaverExist (many savers: a stationary split exists)

Status: PROVED

File: [`formal/ManySaverExist.lean`](../../formal/ManySaverExist.lean) (3 audited declarations; imports Mathlib, `ManySaverReduce`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Setting of Stage 967: `n` households with saving fractions `κ_i > 0`, issuance `γ > 0`, and the
part `1 - λ > 0` of new shares spread equally.

* `den_mono`: each `den_i(M)` rises with the saving mass `M`.
* `F_low`: at `M = κ_max` every share is at most `1/n`, so `F(κ_max) ≤ 1`.
* `exists_fixed`: some split on the simplex is stationary. The proof finds a mass `M` with
  `F(M) = 1` by the intermediate value theorem on `[M₁, κ_max]`, where
  `M₁ = (1 + λγ) κ_max / (1 + γ - (1-λ)γ/n)` makes the most frugal saver's share exactly `1`.

## Not claimed

Uniqueness is Stage 969. Convergence of the `n`-saver path from any start is not proved for `n > 2`.
