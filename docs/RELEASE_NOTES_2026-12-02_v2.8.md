# Release notes — 2 December 2026 (v2.8)

Extends v2.7 (329 modules, 3,198 audited declarations) with Stages 490–762.

- Modules: 602 (was 329). Audited declarations: 4,268 (was 3,198).
- Each new module was compiled with `lean` against the pinned Mathlib (v4.35.0) and the real
  repository imports. Its retained log shows 0 errors, no `sorryAx`, and only
  `[propext, Classical.choice, Quot.sound]` for every audited declaration.
- Linter warnings are not errors. 161 of the new modules have linter warnings
  (711 in total): deprecated lemma names, unused variables, unused simp arguments, unused
  tactics and unused section variables. The count for each module is under `lint_warnings` in
  `evidence/verification-manifest.json`.
- The Stage 615 module is named `ShareLawConvergence`, because `ShareConvergence` is the published
  Stage 435 module.
- Lean file headers keep the wording they were compiled with. Where a later stage closed an item that a
  header lists as open, the per-stage note in `docs/stages/` records it in a dated update.
- The Brouwer fixed-point theorem used in every existence proof comes from
  [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4) (MIT); see
  `NOTICE.md`.
- `scripts/verify_release.py` passes for all 602 modules.

## Erratum to Stage 372 (`ContinuousMantel`, published in v2.0 and later)

`ContinuousMantel.continuous_decomposition` assumes `ε ≤ q k` for every price `q` in `Cap`, over the
whole positive unit sphere. With two or more goods no `ε > 0` satisfies this, because points of `Cap`
have arbitrarily small coordinates. So the theorem holds only vacuously, although
`docs/stages/372_ContinuousMantel.md` describes it as a statement on the ε-interior. The supporting
lemmas (`step_lt`, `warp`, `trade_injOn`, `no_cycle`, `rationalised`, `positive_weight`) are not
affected. Stage 606 (`RevealedUtility`) proves the intended statement on the ε-interior, and a stronger
one: a monotone, quasi-concave utility in place of a linear order. Stages 637, 647 and 648 extend it to
strictly quasi-concave utilities. The Stage 372 source is unchanged in this release.

## What is new

See the README section "New in this release: Stages 490–762 (v2.8)".

## Still open

- Equilibrium data rationalised by concave (not only strictly quasi-concave) utilities. The known
  results for infinitely many observations give quasi-concave utilities only, and the concave
  Afriat route can fail there.
- Incomplete markets with different beliefs, and different risk aversion across households under
  correlated failure.
- Uniqueness of steps and rates without the monotone-ratio condition (it may fail under increasing
  returns).
- Continuous shock distributions; the Stage 746 theorem on `(0, R]` with `1 < R < 2` in Lean; value
  iteration for CRRA `γ ≠ 1` on a continuum.
- Active lemons resale (`g(1 − f) > 1`); state-dependent productivity; outside claimants modelled as
  households.
- Not provable here: identity and authorisation, attester honesty, off-chain asset and settlement
  checks, calibration, legal and Shariah review, and an implementation shown to refine the model.

## Update — 3 December 2026

A cold build of the whole library from source was run on the published tree
(`d7f1ede`, toolchain `v4.35.0`): 602 of 602 modules compiled, 0 errors, no `sorryAx`,
every audited axiom set within `[propext, Classical.choice, Quot.sound]`, 8 h 45 m.
The build reports 722 linter warnings across 167 modules; the manifest figures are 711
across 161, and the difference is confined to six modules from Stages 234–244. Nothing
in the sources changed. `scripts/verify_release.py` passed on the freshly built tree.
Details: `docs/COLD_BUILD_2026-12-03.md`.
