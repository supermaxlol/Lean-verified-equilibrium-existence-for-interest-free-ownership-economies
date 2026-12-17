# Stage 776 — ClaimantHouseholds: outside claimants as households inside the loop

Status: PROVED

File: [`formal/ClaimantHouseholds.lean`](../../formal/ClaimantHouseholds.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 4 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Imports `OutsideClaims`.

## What it closes
Stage 700 lets each project pay the share `ω_j` of its installed operating cash flow to outside claimants. They sit
outside the household sector, so their receipts leave the loop. Its note leaves open "Outside claimants as
households inside the loop". This stage closes that.

## Setting
Claim `j` is held by households in proportions `σ_j h ≥ 0` with `Σ_h σ_j h = 1`. Household `h`'s income stake in
project `j` is `(1 − ω_j) H_hj + ω_j σ_jh Σ_k H_kj`.

## Statements
- `withClaims_nonneg`, `col_sum`: stakes are nonnegative and add up, project by project, to installed units.
- `income_kept`: households together receive the full installed operating cash flow of 690. Nothing leaves the
  loop.
- `TStep`, `tstep_exists`, `tstep_pos`, `tstep_unique`, `tpath_exists_unique`: 700's loop with ANY reallocation of
  income stakes that keeps them nonnegative has exactly one path for every sequence of states.
- `cstep_iff`: 700 is the case `T = cut ω`.
- `claims_path`: claimant households have exactly one path.
- `balanceT`: accounts close each period.

## Not claimed
- Trading of claims between households (`σ` is fixed over time; a time-varying `σ_t` would only change `T` each
  period).

## Status
PROVED. `ClaimantHouseholds.lean` is Lean-clean: 0 errors, 0 `sorryAx`, 4 audited statements. Confirmed by the release CI build. This closes 700's open item.
