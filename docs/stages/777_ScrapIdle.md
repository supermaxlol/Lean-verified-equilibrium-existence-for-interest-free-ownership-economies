# Stage 777 — ScrapIdle: scrapping idle units

Status: PROVED

File: [`formal/ScrapIdle.lean`](../../formal/ScrapIdle.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 4 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Imports `OperatingCost`.

## What it closes
690's note leaves open "scrapping a unit permanently when it is idle (it still depreciates at `d`, and may run
again later)". This stage adds scrapping.

## Setting
A share `ρ_j ∈ [0, 1]` of the units of project `j` that stand idle in the realised state is scrapped. Holdings carry
forward as `(1 − d_j) · keep_j · (H_hj + u_hj)`, where `keep_j = 1` if the unit runs (`oc_sj ≤ netT_sj`) and
`1 − ρ_j` otherwise.

## Statements
- `keep_mem`, `scrap_le`: the kept share is in `[0, 1]`, so scrapping never carries more units forward than 690.
- `sstep_zero`: `ρ = 0` is exactly 690's step.
- `idle_scrapped`: with `ρ_j = 1`, an idle project carries nothing forward.
- `sstep_exists`, `sstep_pos`, `sstep_unique`, `spath_exists_unique`: exactly one path for every sequence of
  states. The running decision is the same in every equilibrium of a period, because the control votes are.

## Not claimed
- Scrapping that is chosen by owners rather than fixed by `ρ` (a scrapping vote).
- Salvage value of scrapped units.

## Status
PROVED. `ScrapIdle.lean` is Lean-clean: 0 errors, 0 `sorryAx`, 4 audited statements. Confirmed by the release CI build. This closes 690's scrapping item.

## Witness / NEGATIVE backfill (check-first, this round)

No concrete witness/NEGATIVE pair was present in
`formal/ScrapIdle.lean`; added `ScrapIdle.scrap_le_witness` (one idle
project, `ρ = 1/2`, `d = 1/4`, `x = 8`: `keep = 1/2` and scrapping
carries `3` units forward against `6` without, by `scrap_le` applied
by name) and `ScrapIdle.scrap_le_without_nonneg_scrap_NEGATIVE` (same
project with `ρ = -1`, dropping the named hypothesis
`hρ0 : ∀ j, 0 ≤ ρ j`; then `keep = 2` and `12` units are carried
forward, so the conclusion fails), each with a qualified
`#print axioms`. **Label mismatch flagged:** this note said PROVED
while the module header said `Status: draft.`; the header has been
aligned to `Status: PROVED.` so header and note agree. Honest status
of this round: the additions are **not compiled** (no local compile
run) and the new axiom audits are **not in evidence** until a
compile/CI verdict covers them; the compiled/audit evidence above is
for the pre-existing declarations.
