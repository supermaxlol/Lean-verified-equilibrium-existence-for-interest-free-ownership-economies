# Stage 801 — SustainablePayout (the payout share chosen by the members)

Status: PARTIAL as a fund result (the payout-share mathematics below is PROVED for supplied κ, I, T)

File: [`formal/SustainablePayout.lean`](../../formal/SustainablePayout.lean) (9; imports Mathlib). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 9 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

## What it proves

Stages 787–800 run the fund on a supplied payout share `ρ`. This module imports only Mathlib and does not import or join that fund; κ, the inflow I and the reserve target T are supplied. It proves `ρ*` is the unique payout-maximising target-meeting share and that members with positive shares unanimously rank it first; it does not prove an institutional choice mechanism or that members of the 787–800 fund choose ρ. Each date the fund keeps
`(1 − ρ)(1 − κ)` of its balance and receives the inflow `I > 0`. Write `q(ρ) = κ + ρ(1 − κ)`.

## Proved

- **(i) `fund_fixed`, `fund_unique`.** The recursion `B' = (1 − ρ)(1 − κ) B + I` has exactly one fixed point, `B*(ρ) = I / q(ρ)`.
- **(ii) `path_gap`, `path_tendsto`.** From any starting balance, `B_t − B* = ((1 − ρ)(1 − κ))^t (B₀ − B*)`, so the fund converges to `B*`.
- **(iii) `fund_anti`, `pay_mono`, `pay_le`.** A higher payout share strictly lowers the steady fund and strictly raises the
  steady payout `P(ρ) = ρ I / q(ρ)`.
- **(iv) `target_iff`, `feasible_iff`.** Take a reserve target `T > 0` with `T κ ≤ I`. The shares in `[0, 1]` whose steady fund
  is at least `T` are exactly `[0, ρ*]`, where `ρ* = min(1, (I − T κ)/(T (1 − κ)))`.
- **(v) `best_mem`, `best_payout`.** `ρ*` meets the target and pays the most. It is the only share that does both. Every share
  above `ρ*` breaches the target.
- **(vi) `unanimous`.** Member `h` receives `ω_h P(ρ)`. So every member with `ω_h > 0` strictly prefers `ρ*` to every other
  share that meets the target, and the choice is unanimous.

## Not claimed / still OPEN

- `T` is supplied. It is the claims coverage the members require, and it is not derived from a loss distribution.
- The inflow `I` is held fixed. 802 and 806 split it into contributions and dividend.
- The criterion is the largest steady payout subject to the target. It is not a welfare optimum.

## Batch H 600 to 899

best_payout_witness_composition applies best_payout and unanimous at kappa = 1 / 4, inflow 3 and target 4. unattainable_target_NEGATIVE drops target attainability in the same fund model. Kappa remains supplied. Kappa level is OPEN.

## Backfill witness and NEGATIVE (check-first)

- Already present before this round, so no formal edit was made:
  `best_payout_witness_composition` applies `best_payout` and `unanimous` by name at
  `κ = 1/4`, inflow `3`, target `4` (see "Batch H 600 to 899" above), and
  `unattainable_target_NEGATIVE` drops target attainability `T * κ ≤ I` in the same fund
  model (target `16`). Qualified `#print axioms` lines for both are already present.
- Label alignment: this note says PARTIAL as a fund result (supplied `κ`, `I`, `T`), and
  the formal header's "Sharp" paragraph likewise states the target is supplied and the
  inflow held fixed, consistent with PARTIAL; **mismatch flagged** only in that the
  header carries no explicit Status label, so the note label is not header-confirmed word
  for word.
- Verification honesty: no new formal declarations were added in this round; the
  pre-existing witness/NEGATIVE pair was **not compiled** in this round (no local build
  run) and its axiom audits are **not in evidence** here; the compiled/audited count
  above (9 declarations) predates that pair and does not cover it. CI is the verdict.
