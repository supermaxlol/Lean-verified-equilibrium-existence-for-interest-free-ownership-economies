# Release notes — 4 December 2026 (v2.11)

Extends v2.10 (644 modules, 4,524 audited declarations) with Stages 801–806, and removes every linter warning.

- Modules: 650 (was 644). Audited declarations: 4,559 (was 4,524).
- Fresh build: the whole library (650 modules) was built in CI before release: `Build completed successfully`,
  0 errors, **0 warnings**, no `sorryAx`, every audited declaration on `propext`, `Classical.choice` and `Quot.sound`
  only (`scripts/check_build_log.py`).
- Lint pass: the linter warnings carried by earlier modules (deprecated lemma names, unused variables and simp
  arguments, section instances included but unused) are removed. Those edits change no statement that is audited:
  every earlier audit log is byte-identical, and `lint_warnings` is 0 for every module in the manifest.

## What is new: an endogenous fund constitution (801–806)

Stages 787–800 ran the reserve fund on rules that were supplied: the payout share `ρ`, the claims cap `κ` and claims
rule, the contributions, the production tranche, and the productive probability. v2.11 brings these rules into the
model. Per-stage statements and limits are in `docs/stages/801_*.md` to `806_*.md`.

- **801, the payout share chosen by the members.** The fund has one steady balance `I/(κ + ρ(1 − κ))` and converges
  to it from any start. Under a reserve target `T`, the feasible shares are exactly `[0, ρ*]` with
  `ρ* = min(1, (I − Tκ)/(T(1 − κ)))`. `ρ*` is the unique payout-maximising feasible share, and every member with a
  positive fund share prefers it, so the choice is unanimous.
- **802, joining voluntarily.** In the steady state the fund passes back contributions plus dividend exactly. With
  fair shares every member receives at least its contribution, strictly more with a positive dividend. Sharp:
  without a dividend, unfair claim shares make some member lose.
- **803, the tranche bought by contract.** A one-time price paid from the balance never breaches the reserve exactly
  when it lies in `[v_s, B₀ − T]` and the new steady fund meets `T`. Both conditions are needed. There is no interest,
  so payback is `N ≥ P/d`.
- **804, reliability derived.** The 798 probability `p` is derived from the production rate `π` and the evidence
  test's error rates. The resulting floor is `E[B_t] ≥ min(E[B₀], (π(1 − β)d − α(1 − π)w)/(1 − c))`, together with the
  exact condition under which a stricter test raises it.
- **805, honest claims.** False claims do not pay exactly when `v ≥ b/(b + k)`. The least cap that pays the honest
  claims `E` in full is `κ* = Eρ/((1 − ρ)(I − E))`, and `κ* < 1` exactly when `E < (1 − ρ)I`.
- **806, the constitution.** Payout plus claims at the cap equal the inflow, so any constitution that covers the
  honest claims pays at most `I − E`. The constitution `ρ̂ = (I − E)/(I + T)`, `κ̂ = E/(T + E)` attains that bound,
  holds the steady fund at `I + T` and pays honest claims in full. Every member joins voluntarily, and the enterprise
  sells its tranche exactly when `v_s ≤ B₀ − T`.

## Not claimed

- The constitution is not unique, and it is not shown to be welfare-optimal.
- The reserve target `T` and the expected honest claims `E` are primitives.
- Every result is about the steady state, or holds in expectation. A path-by-path floor under joint failure is false
  (796).
- There is no bargaining between members with different shares, and no model of how evidence or courts work.
