# Release notes — 23 November 2026 (v2.6)

Extends v2.5 (235 modules, 2,589 audited declarations) with Stages 396–486.

- Modules: 326 (was 235). Audited declarations: 3,187 (was 2,589).
- Each new module was compiled with `lake env lean` against the pinned Mathlib (v4.35.0), and its
  retained log shows 0 errors, 0 warnings, and only `[propext, Classical.choice, Quot.sound]`.
- The stage-422 module is named `CycleOwnershipDynamics` (namespace `CycleOwnershipDynamics`) so it does
  not collide with the published stage-363 `OwnershipDynamics`, which is unchanged. It and its direct
  importer `IntegratedEconomy` were recompiled after the rename. The modules downstream of
  `IntegratedEconomy` refer to it only through that import, not by name; their retained logs are from
  compilations made before the rename, and a full recompile under the new name was still running at
  release time.
- The aggregate `AllStages` file is not part of this release (its log predates the rename).
- Lean file headers still carry "(draft)" stage labels; the sources are exactly the compiled ones.
- `scripts/verify_release.py` passes for all 326 modules.
- Per-stage statements and limits: `docs/stages/396_*.md` to `docs/stages/486_*.md`. The
  proved / tested / external / open map is [`INTEGRATION_STATUS.md`](INTEGRATION_STATUS.md).

## What is new

See the README section "New in this release: Stages 396–486 (v2.6)".

## Still open

- Existence of the joint issue equilibrium with overlapping payoffs; non-log utility with overlap.
- The exact power-cost equalisation boundary.
- Convergence rates for the nonlinear feedback laws.
- Trade rules derived from household optimisation (486 takes the rule as given).
- Not provable here: identity and authorisation, attester honesty, off-chain asset and settlement
  checks, calibration, legal and Shariah review, and an implementation shown to refine the model.
