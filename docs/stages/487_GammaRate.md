# Stage 487: the exact constant in the mixed-payout convergence rate

Status: PROVED

File: [`formal/GammaRate.lean`](../../formal/GammaRate.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits, no sorryAx).

## Setup
Stage 475 bounded the stage-463 product `P_t = Π_{s<t} (N₀ + sD + A)/(N₀ + sD + D)` between two
powers of `t`, giving gaps of order `t^(−α)` but no constant. This stage identifies the constant.

## Results
- `ratio_tendsto`: for `a, b > 0`, `n^(b − a) · Π_{j ≤ n} (a + j)/(b + j) → Γ(b)/Γ(a)`, from
  Euler's limit formula (`Real.GammaSeq_tendsto_Gamma`).
- `P_rescaled`: `P_t = Π_{s<t} (a + s)/(b + s)` with `a = (N₀ + A)/D`, `b = (N₀ + D)/D`, and
  `b − a = α`.
- `P_asymptotic`: `n^α · P_{n+1} → Γ((N₀ + D)/D) / Γ((N₀ + A)/D)`. So `P_t ~ C · t^(−α)` with
  `C = Γ((N₀ + D)/D)/Γ((N₀ + A)/D)`.
- `C_pos`: `C > 0`.

## Reading
The constant is explicit and strictly positive, so the stage-464 welfare shortfall behaves like
`c·G₀·C²·t^(−2α)` rather than merely being of that order.

## Open
- The constant depends on initial total holdings `N₀` as well as on the rule; this is a statement
  about the stage-463 model only.
- Rates for the nonlinear feedback laws (stages 465–468) are not identified.