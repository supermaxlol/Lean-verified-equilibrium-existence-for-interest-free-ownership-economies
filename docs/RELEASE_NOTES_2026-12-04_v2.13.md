# Release notes — 4 December 2026 (v2.13)

Extends v2.12 (661 modules, 4,631 audited declarations) with Stages 818–828. No earlier module is changed.

- Modules: 672 (was 661). Audited declarations: 4,693 (was 4,631).
- Fresh build: the whole library (672 modules) was built in CI before release: `Build completed successfully`,
  0 errors, **0 warnings**, no `sorryAx`, every audited declaration on `propext`, `Classical.choice` and `Quot.sound`
  only (`scripts/check_build_log.py`).

## What is new: a steady-state constitution derived from stated primitives in one theorem (818–823)

The v2.11 review listed what the fund constitution still took as given: the contributions `τ_h`, the dividend `D`,
the expected honest claims `E`, the reserve target `T`, the seller's valuation `v_s`, the verification and penalty
parameters, and the welfare objective. It also noted that 806 did not import 804. Stages 818–822 derive each of these
from primitives, and Stage 823 puts them in one theorem. Per-stage statements and limits are in
`docs/stages/818_*.md` to `827_*.md`.

| Component | v2.11 | v2.13 |
|---|---|---|
| Contributions `τ_h` | supplied | each household's optimum `δ_h w_h/(1 + δ_h)` (819) |
| Productive dividend `D` | supplied | `g(A − c)²/2` from the profit-maximising input (820) |
| Seller's valuation `v_s` | supplied | `D/(1 − δ_s)`, the value of the dividend stream (820) |
| Tranche price | an interval | the Nash bargaining price in `[v_s, min(v_f, S*)]` (820) |
| Verification, penalty | supplied | set by one test `σ*`; the claimant's stake stops false claims (821) |
| Expected claims `E` | supplied | `(1 − bσ*) m`, the mean of the accepted-claims law (818, 821, 823) |
| Reserve target `T` | supplied | the set `T ≥ T* = max_ω (L'(ω) − C)⁺`, the least reserve paying every state (818) |
| Welfare objective | not specified | stated (utilitarian); `σ*` is best for every member among tests stopping false claims (822) |
| 804 / 805 / 806 | separate results | one theorem, `constitution_from_primitives` (823) |

**Primitives of the 823 theorem:** endowments and patiences of households; technology `A, c` and tranche share `g`;
the seller's and fund's patiences; production reliability `π_p` and the loss on a false accept; the evidence
technology `a, b`; the claim benefit `B` and the claimant's stake `k`; a finite loss law.

## Companion results that relax the remaining assumptions (824–827)

Each is proved on its own; none is yet inside the 823 theorem.

- **824.** For any continuous evidence technology (not only the linear one), a best test exists and has the 822
  welfare property.
- **825.** With members of different patience, every member gains from the tranche purchase exactly when the price is
  at most the least patient member's valuation. This replaces the single fund patience `δ_f` of 820.
- **826.** Under claims at every date, every date is paid in full exactly when every run of consecutive excesses
  totals at most `T`. The least reserve for a claims path is its largest run total (a Lindley recursion), never less
  than the one-date requirement of 818.
- **827.** With other second-date income, contributions depend on the return, and a return exists at which members'
  expectations are fulfilled (`R* = 1 + n/S(R*)`).

## Stage 817 statement tightened (828)

A review of v2.12 noted three gaps in the 817 statement: the candidate allocation was not required to be feasible,
`0 ≤ Q` was missing (so `0 ≤ β*` was not shown), and the retention `r` was not required to be at most 1. Stage 828
restates the capstone with the allocation obtained from 815 `opt_exists` (feasible and optimal), `0 ≤ Q ≤ M` and
`0 ≤ δ̄ ≤ y`, and proves `0 ≤ β* ≤ 1` and `0 ≤ r* ≤ 1` alongside the 817 conclusions. 817 itself is unchanged.
Connecting the energy project to the 818–823 constitution (one state, contributions, claims and reserve) is still
open; it is the next milestone in `docs/ROADMAP.md`.

## What is still chosen (stated plainly)

- `C` and `T` are derived as a set, not one point. Under fair shares they do not change members' steady receipts, so
  picking a point is a choice about tail risk (818 (iv)).
- The welfare objective is stated, not derived.
- Inside the 823 theorem: one fund patience, a linear test family, steady state and one shock, price-taking
  log-utility households with no other second-date income. 824–827 relax these one at a time, not jointly.

## Not claimed

- This is a steady-state constitution derived from stated primitives in one theorem. It is not a dynamic general
  equilibrium, and the primitives above are given, as in any model.
- Uniqueness of the best test (824) or of the fixed-point return (827); a probability bound for repeated shocks over
  an infinite horizon (826).
- Nothing here shows that the arrangement works as a real institution.
