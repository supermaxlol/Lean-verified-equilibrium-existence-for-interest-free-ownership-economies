# Stage 806 — ConstitutionEquilibrium (a fund constitution that meets every requirement at once)

Status: PROVED

File: [`formal/ConstitutionEquilibrium.lean`](../../formal/ConstitutionEquilibrium.lean) (5; imports `TrancheContract`, `ClaimsIncentive`). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 5 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

## What it closes

801–805 each make one rule endogenous. 806 puts them together. The primitives are:

- the inflow `I = S + D > 0`;
- the expected honest claims `E ∈ (0, I)`;
- the reserve target `T > 0`.

## Proved

- **(i) `pay_add_cap`.** At the steady fund, the payout plus the claims paid at the cap equal `I`.
- **(ii) `payout_bound`.** Hence any constitution whose cap covers the honest claims pays out at most `I − E`.
- **(iii) `constitution_exists`.** Set `ρ̂ = (I − E)/(I + T)` and `κ̂ = E/(T + E)`. Both lie in `(0, 1)`. The constitution
  `(ρ̂, κ̂)` has:
  - steady fund exactly `I + T`, so it meets the target;
  - claims capacity exactly `E`, so honest claims are paid in full;
  - payout `I − E`, the most any covering constitution pays.

  Under fair shares, every member receives at least its contribution.
- **(iv) `constitution_ic`.** With verification `v ≥ b/(b + k)`, false claims do not pay (805). So the claims are the honest
  ones the cap was set for.
- **(v) `enterprise_joins`.** Let `D` be the tranche's dividend (803). The enterprise sells at a price it accepts, which never
  takes the fund below `T`, exactly when `v_s ≤ B₀ − T`.

## How this meets the milestone

| Requirement | Where it is met |
|---|---|
| Voluntary formation by members | 802 (iii), and 806 (iii) |
| Voluntary formation by the enterprise | 803 (vi), and 806 (v) |
| Funding | 802 (i) and 803 (iv) |
| Governance | the unanimous payout choice, 801 (vi); the claims rule, 805 and 806 (iv) |
| Sustaining the fund | 801 (ii) and 803 (ii), with the reserve held at every date |
| Production risk and joint failure | the expected floor from primitives, 804 (iii) |
| Disputes | incentive-compatible claims, 805 (i) |
| Future distributions | the steady payout, 801 and 806 (iii) |

## Not claimed / still OPEN

- The constitution is NOT unique. Any steady fund `B̂ > I` with `B̂ ≥ T` gives another one with the same payout.
- No welfare optimality is claimed.
- No bargaining between members with different shares is modelled. All members rank payouts alike (801 (vi)).
- `E` and `T` are primitives. `T` is not derived from a loss distribution.
- Every result holds in the steady state or in expectation. A path-by-path floor under joint failure is false (796).
- The rates in 804 are bounds per date, not a model of how evidence is produced.

## Backfill witness and NEGATIVE

- `witness_806`: two members (`Fin 2`) contributing `τ = (1, 3)`, dividend `D = 2`,
  expected honest claims `E = 2`, reserve target `T = 4`; applies
  `constitution_exists` (iii) by name (steady fund = inflow + `T`, claims capacity
  exactly `E`, payout = inflow − `E`).
- `negative_806_drop_hE`: same members, contributions, dividend and target with
  `E = 0`, dropping `constitution_exists`'s named hypothesis `hE` (`0 < E`); the
  closed-form cap is `kh 0 4 = 0`, so the `0 < kh E T` component fails.
- Qualified `#print axioms` lines for both declarations were added.
- Label alignment: **mismatch flagged** — this note says PROVED, but the formal header
  carries no Status label to align it to, so the note label is retained only as flagged,
  not as header-confirmed.
- Verification honesty: these backfill additions are **not compiled** (no local build run
  for them) and their axiom audits are **not in evidence**; the compiled/audited counts
  above predate the additions and do not cover them. CI is the verdict.
