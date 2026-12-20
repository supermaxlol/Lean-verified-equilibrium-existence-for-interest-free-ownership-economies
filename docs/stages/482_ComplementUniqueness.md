# Stage 482: uniqueness for every mixture of CES and CRRA households

Status: PROVED

File: [`formal/ComplementUniqueness.lean`](../../formal/ComplementUniqueness.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 11 clean audits, no sorryAx).

## Setup
The joint issue equilibrium of stages 429/446 (`MultiJoint`): firms supply `min(θ_j q_j, K_j)`, households have CES demand with their own wealth `W_h ≥ 0`, weights `a_h > 0` and elasticity `σ_h`. Stage 478 proved uniqueness only when every `σ_h ≥ 1` (every CRRA `γ_h ≤ 1`). Stage 471 covered `0 < σ < 1` only for one common elasticity.

## Results
- `cheb_id`, `cheb_le`, `cheb_eq`: weighted Chebyshev sum inequality for `r` against `r^(−σ)` (oppositely ordered for `σ > 0`), with its equality case (all `r_j` equal).
- `house`: for one CES household with `σ > 0` and any two positive price vectors, `Σ_j (D(q)_j − D(q')_j)(q_j − q'_j) ≤ 0`; if `W > 0` and the sum is 0 then `q = q'`.
- `supply_mono`: supply is nondecreasing, so the same sum is `≥ 0` at two equilibria.
- `hetero_unique_pos`: uniqueness for any households with `σ_h > 0`, any weights and wealth.
- `crra_hetero_unique_all`, `crra_hetero_exists_unique`: CRRA households with any `γ_h > 0` and any positive beliefs have exactly one equilibrium.

## Reading
No gross-substitutes condition is needed. The proof is a monotonicity argument: household demand is "monotone" in the sense `(D(q) − D(q'))·(q − q') ≤ 0` because spending shares follow a CES index, while supply slopes up. At `σ = 0` (perfect complements) uniqueness fails (471 example), so `σ_h > 0` is necessary.

## Open
- Non-CES complements.
- Overlapping payoffs in the joint equilibrium (480 covers the household problem only).

## Witness/NEGATIVE backfill
- `crra_hetero_exists_unique_witness`: two issues/households, `θ = K = 1`, savings `![1, 2]`, risk aversions `![2, 3]` (both above log), beliefs `1/2`, payoffs `1`; all hypotheses checked and `crra_hetero_exists_unique` applied.
- `crra_hetero_exists_unique_NEGATIVE`: same model with named hypothesis `hS0` (`0 < S h0`) dropped at all-zero savings (`0 ≤ S h` retained); aggregate demand `0` against positive supply, so no equilibrium exists.
- Composition: existence composes stage-478 `crra_hetero_exists`, uniqueness the `house` monotonicity argument. Non-CES complements remain OPEN as above.
