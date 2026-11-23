# Release notes — 23 November 2026 (v2.7)

Extends v2.6 (326 modules, 3,187 audited declarations) with Stages 487–489.

- Modules: 329 (was 326). Audited declarations: 3,198 (was 3,187).
- Each new module was compiled with `lake env lean` against the pinned Mathlib (v4.35.0), and its
  retained log shows 0 errors, 0 warnings, and only `[propext, Classical.choice, Quot.sound]`.
- Axiom-log parsing in `scripts/verify_release.py` and in the staging script was widened to handle
  declaration names that contain an apostrophe (`ratio_tendsto_one'`) and log lines that wrap onto a
  second line. No statement changed; the earlier modules re-verify unchanged.
- Lean file headers still carry "(draft)" stage labels; the sources are exactly the compiled ones.
- `scripts/verify_release.py` passes for all 329 modules.
- Per-stage statements and limits: `docs/stages/487_*.md` to `docs/stages/489_*.md`. The
  proved / tested / external / open map is [`INTEGRATION_STATUS.md`](INTEGRATION_STATUS.md).

## What is new

See the README section "New in this release: Stages 487–489 (v2.7)".

## Still open

- Existence of the joint issue equilibrium with overlapping payoffs under heterogeneous beliefs
  (common beliefs are settled by 489).
- Non-log utility with overlap.
- The exact power-cost equalisation boundary.
- Convergence rates for the nonlinear feedback laws.
- Not provable here: identity and authorisation, attester honesty, off-chain asset and settlement
  checks, calibration, legal and Shariah review, and an implementation shown to refine the model.
