# Stage 802 — FairShares (joining the fund voluntarily)

Status: PROVED

File: [`formal/FairShares.lean`](../../formal/FairShares.lean) (4; imports `SustainablePayout`). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 4 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

## What it closes

801 took the inflow `I` as given. Here `I = S + D`, where `S = Σ τ_h` is the members' contribution per date and `D ≥ 0` is
the dividend from the production tranche. Member `h` holds a payout share `ω_h` and a claim share `θ_h`, with
`Σ ω = Σ θ = 1`.

## Proved

- **(i) `total_recv`, `pass_through`.** At the steady fund, payout plus claims paid equal `I = S + D` per date. The fund passes
  the contributions back together with the dividend, and creates or destroys nothing.
- **(ii) `fair_recv`.** With fair shares `ω_h = θ_h = τ_h / S`, member `h` receives `τ_h + τ_h D / S`.
- **(iii) `fair_voluntary`.** So every member receives at least its contribution. With `D > 0`, every contributing member
  gains strictly.
- **(iv) `unfair_loses` (sharpness).** Suppose `D = 0`, the payout shares are fair, the claim shares differ from them, and
  claims are actually paid. Then some member receives strictly less than it contributes.

## Not claimed / still OPEN

- Only the steady state is covered. The transition is 801 (ii).
- `θ` is an expected claim share. How claims are judged is left to 790 and 793.
