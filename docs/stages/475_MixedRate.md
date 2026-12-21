# Stage 475: rate of convergence under mixed payout rules

Status: PROVED

File: [`formal/MixedRate.lean`](../../formal/MixedRate.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 9 clean audits, no sorryAx).

## Setup
Under a mixed payout rule (fraction `lam` of output to contributors, the rest pro rata to holdings), stages 463–464 showed that each household's distance from equal shares is `P_t` times its initial value, and the welfare shortfall is `c·G₀·P_t²`, where `P_t = Π_{s<t} (N₀ + sD + A)/(N₀ + sD + D)`. Stage 463 proved `P_t → 0`; the rate was open.

## Results
- `alpha_eq`: the decay exponent is `α = (D − A)/D = n·lam / ((1 − lam) + n·lam)`.
- `fac_lower`, `fac_upper`: each factor lies between `(M/(M + D))^α` and `((M + D)/(M + 2D))^α`, where `M = N₀ + sD`. Both bounds come from Bernoulli's inequality with exponent in `[0, 1]`.
- `prod_lower`, `prod_upper`, `P_bounds`: `(N₀/(N₀ + tD))^α ≤ P_t ≤ ((N₀ + D)/(N₀ + (t+1)D))^α`.
- `shortfall_bounds`: the welfare shortfall lies between `c·G₀·(N₀/(N₀ + tD))^(2α)` and `c·G₀·((N₀ + D)/(N₀ + (t+1)D))^(2α)`.

## Reading
Gaps decay like `t^(−α)` and the welfare shortfall like `t^(−2α)`. This is a power law, not geometric decay. Convergence is slower the smaller `lam` is, and `α → 0` as `lam → 0`. At `lam = 0`, `α = 0` and shares are frozen (stage 462).

## Open
- The exact constant in `P_t ~ C·t^(−α)` (a ratio of Gamma functions).
- A closed form for `Σ β^t P_t²` (stage 469).

## Witness/NEGATIVE backfill
- `P_bounds_witness`: `u = ![1, 3]`, `θ = κ = 1`, `lam = 1/2`, `t = 1`; all hypotheses checked and `P_bounds` applied.
- `P_bounds_NEGATIVE`: same model with named hypothesis `hl0` (`0 ≤ lam`) dropped at `lam = -3` (`lam ≤ 1` retained); lower bound `8` exceeds `P = 4`, so the two-sided bound fails.
- Composition: `P_bounds` itself composes the imported `MixedWelfarePath.P`/`D`/`A` with `prod_lower`/`prod_upper`. Exact Gamma constant remains OPEN as above.
