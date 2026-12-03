# Release notes — 4 December 2026 (v2.9)

Extends v2.8 (602 modules, 4,268 audited declarations) with Stages 763–794.

- Modules: 632 (was 602). Audited declarations: 4,458 (was 4,268).
- Stage 774 has no new module: Stages 512 (`CrraLow`) and 516 (`MixedCrra`), published in v2.8,
  already prove it. Stage 789 is proved inside 788 (`long_floor`, `long_income_floor`).
- Fresh build: the whole library (632 modules) was built from source in CI on 3 December 2026:
  `Build completed successfully`, 0 errors, no `sorryAx`, and all 4,458 audited declarations on
  `propext`, `Classical.choice` and `Quot.sound` only (`scripts/check_build_log.py`). Linter warnings
  fell from 722 to 185 across the library; they are not errors and are counted per module under
  `lint_warnings` in the manifest.
- Lint pass: 167 published modules from earlier releases were edited only to remove linter warnings.
  The edits were deprecated lemma names, `push_neg` → `push Not`, `haveI` → `have`, unused simp
  arguments and tactics, unused hypotheses renamed with a leading `_`, and unused section instance
  arguments dropped with `omit … in`. A dropped instance argument makes a theorem slightly more
  general, since it assumes less. No hypothesis that a proof uses was removed, and every audited
  declaration keeps its name. Source hashes, audit logs and warning counts in
  `evidence/verification-manifest.json` are refreshed from the same build.
- Two module headers were corrected to name only theorems that exist: `FundedReturn` (788) and
  `DividendFloor` (792).
- CI (`.github/workflows/ci.yml`) runs `scripts/verify_release.py` and a fresh `lake build`, and
  checks every audited declaration in the build log with `scripts/check_build_log.py`.

## What is new

See the README section "New in this release: Stages 763–794 (v2.9)", the per-stage notes in
`docs/stages/763_*.md` to `794_*.md`, section 2d of `docs/INTEGRATION_STATUS.md`, and the table
of proved limits in `docs/PROVED_LIMITS.md`.

The main addition is the integrated funded cycle (787–794). One theorem now goes from primitives to
the whole system: voluntary formation, a reserve fund that owns a production tranche, reserve income
with a positive floor, claims through a dispute register, evidence gating, and an append-only log with
exact replay. The positive dividend floor assumes that every issue yields at least `r₀ > 0` in every
state. This cannot be dropped, because joint failure gives a zero dividend.

## Still open

- A fully forward-looking formation valuation, in which buyers at date 0 price the whole cycle
  (contributions, later reserve income and dividends). This is an infinite-horizon fixed point. Stage
  794 prices only the date-1 savings the cycle delivers.
- The exact concave decomposition for excess demand that is continuous but not Lipschitz (783
  gives any precision δ > 0).
- Step uniqueness with several states and increasing returns.
- The 746 optimality theorem for `R ≥ 2` in general (771 covers undominated rates).
- Uniqueness for non-CRRA overlap utilities (780 proves existence).
- Choosing the loss rule and the fund contribution optimally; both are given.
- Not provable here: identity and authorisation, attester honesty, off-chain asset and settlement
  checks, calibration, legal and Shariah review, and an implementation shown to refine the model.
