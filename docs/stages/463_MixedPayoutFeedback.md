# Stage 463: mixed payout rules in the holdings-feedback dynamic

Status: PROVED

File: [`formal/MixedPayoutFeedback.lean`](../../formal/MixedPayoutFeedback.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 7 clean audits, no sorryAx).

## Setup
- A fraction `lam ∈ [0, 1]` of the output of each contribution goes to its contributor; the rest, `1 − lam`, is paid pro rata to holdings.
- Household `i` contributes `c_i = θ(lam + (1−lam)x_i)/κ` and buys units one for one.
- Write `A = θ(1−lam)/κ` and `D = A + nθ·lam/κ`.

## Results
- `total_step`: total units grow by exactly `D` per date.
- `gap_step`: `x_i' − 1/n = (x_i − 1/n)(N + A)/(N + D)`. All gaps from the equal share shrink by a common factor.
- `iterate`: `N_t = N₀ + tD` and `x_i(t) − 1/n = (x_i(0) − 1/n)∏_{s<t}(N₀ + sD + A)/(N₀ + sD + D)`.
- `lam_zero`: with `lam = 0`, `A = D`, so shares are frozen. This is stage 462.
- `lam_pos`, `prod_tendsto_zero`, `shares_converge`: for any `lam ∈ (0, 1]`, each factor is at most `exp(−c/(s+1))`. The harmonic series diverges, so the product tends to 0 and every household's share converges to `1/n`.

The share of output paid to contributors decides whether initial inequality is permanent (`lam = 0`) or washes out (`lam > 0`), however small that share is. Convergence is slow, like a power of `t`, not geometric.

## Open
- The welfare path when `lam > 0`.
- Risk aversion.
- Non-quadratic costs.
