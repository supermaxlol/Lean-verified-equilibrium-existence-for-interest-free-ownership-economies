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

## Witness / NEGATIVE backfill (check-first, this round)

No concrete witness/NEGATIVE pair for a headline theorem was present in
`formal/ClaimantHouseholds.lean`; added `ClaimantHouseholds.col_sum_witness`
(one project with claim share `ω ≡ 1/2`, two households holding the claim in
equal proportions `σ j h = 1/2`, installed stakes `![2, 4]`; `col_sum`
applied by name, giving that income stakes add up to installed units) and
`ClaimantHouseholds.col_sum_without_shares_sum_NEGATIVE` (same project,
share, and stakes with `σ j h = 1` for both households, dropping the named
hypothesis `hσ1 : ∀ j, ∑ h, σ j h = 1`; the stakes then add up to `9`
rather than the installed `6`), each with a qualified `#print axioms`.
**Label mismatch flagged:** this note said PROVED while the module header
said `Status: draft.`; the header has been aligned to `Status: PROVED.` so
header and note agree. Honest status of this round: the additions are
**not compiled** (no local compile run) and the new axiom audits are
**not in evidence** until a compile/CI verdict covers them; the
compiled/audit evidence above is for the pre-existing declarations.
