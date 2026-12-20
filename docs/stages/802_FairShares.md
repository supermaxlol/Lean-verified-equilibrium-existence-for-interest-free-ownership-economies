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

## Backfill witness and NEGATIVE

- `witness_802`: two members (`Fin 2`) contributing `τ = (1, 3)`, dividend `D = 2`,
  claims share `κ = 1/4`, payout share `ρ = 1/2`; applies `pass_through` (i) with equal
  shares `1/2` and `fair_voluntary` (iii) for member `0` by name.
- `negative_802_drop_hD`: same members, contributions and shares with dividend
  `D = -2`, dropping `fair_voluntary`'s named hypothesis `hD` (`0 ≤ D`); member `0`
  receives `1/2` under fair shares, below its contribution `1`.
- Qualified `#print axioms` lines for both declarations were added.
- Label alignment: **mismatch flagged** — this note says PROVED, but the formal header
  carries no Status label to align it to, so the note label is retained only as flagged,
  not as header-confirmed.
- Verification honesty: these backfill additions are **not compiled** (no local build run
  for them) and their axiom audits are **not in evidence**; the compiled/audited counts
  above predate the additions and do not cover them. CI is the verdict.
