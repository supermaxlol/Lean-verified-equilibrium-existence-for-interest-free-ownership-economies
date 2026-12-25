# Next-47 reconciliation: mortgage tests, old branches and build storage, second strict read, next release

Snapshot: 2026-12-25 about 19:17 Dhaka. Main `49bf9c62` (2026-12-25 19:00 Dhaka,
"Price a claim on one sector's stock against a claim on another's"). Prepare only:
nothing here publishes, tags, releases, deletes, or touches main. This file is the
only new work; everything below first reconciles what already exists.

## Corrected counts first

- Items in this lane: 4 (75, 94, 112, 113). DONE on main: 0 of 4 as whole items.
  PARTLY: 3 (75, 94, 112). BLOCKED: 1 (113, version and publish are decisions
  that have not been made; its preparation is in this file). NOT DONE: 0.
  DONE on a branch waiting: 0 for these four items; the branch list of job 9 and
  the strict read of job 2 were reports, and their substance is reconciled below
  against current main rather than repeated.
- Main has moved since both earlier jobs: `598139ba` (18:38 Dhaka, the branch
  list snapshot and the strict-read queue) to `49bf9c62`, four commits:
  `42447e72`, `47563cdd`, `735e8a6b`, `49bf9c62`. Five new Lean files came with
  them (`CompleteLoopPool`, `CompleteLoopRulePath`, `CoreFirmLives`,
  `CoreIdleYearly`, `CorePartPrices`), so new Lean files since the v2.37 release
  commit `336f3cfd` number 29, not 22 or 24.
- Remote branches: 164 including main, up from 159 at the job 9 snapshot. No
  branch was deleted in between.
- The retained manifest on main (`docs/PROGRAMME_STATUS.md`, first lines) holds
  2,053 modules and 22,124 audited declarations, against 2,024 and 21,811 in
  v2.37. `evidence/axioms/` holds 2,053 files.
- CI verdict for main `49bf9c62`: unknown from here. The GitHub CLI on this
  machine is not signed in and the connector has no Actions tool, so no run
  number or conclusion is claimed. The manifest and axiom files in the tree are
  evidence the modules were compiled somewhere; they are not a CI verdict.

## Item 75: mortgage tests — PARTLY, execution BLOCKED for this worker

What exists: in `supermaxlol/endogenous-reproduction-formula`, commit
`d19e12f6` (2026-12-24, Shehzad Ahmed author and committer) "Add plan and
script for grouped error ranges in the mortgage tests, before any result". The
plan was written and hashed before its new results were computed, and it is a
sensitivity check (lender and county grouped errors), not a completed or
confirmatory test. No result from it is claimed anywhere in this lane.

Why blocked here: empirical and real-data work by this worker is stopped until
Shehzad resumes it by name. Running the script on real mortgage data would be
exactly that work, so it was not run, and no data was touched.

Exact remainder, in order, for whoever Shehzad names as the real-data owner:

1. Confirm the plan and script at `d19e12f6` are still the registered version;
   if the formula repo has moved them, record the new head and hash first.
2. Run the grouped-error script unchanged on the already-collected mortgage
   data; do not retune groupings after seeing output.
3. Report lender-grouped and county-grouped error ranges beside the original
   ranges, with the sensitivity label kept: a wider range weakens the original
   claim, it does not replace it with a new confirmatory one.
4. If either grouped range crosses the original decision threshold, the
   mortgage claim is downgraded in the formula repo's status file in the same
   commit as the numbers.
5. Nothing in the Lean repo depends on this item; no Lean file changes either way.

## Item 94: old branches and build storage — PARTLY, list only, delete nothing

Job 9 listed 159 branches against main `598139ba`: KEEP 1, SAFE DELETE 12,
CHECK 7, LIKELY SAFE, VERIFY DIFF 9, NOT SAFE 130 (1 + 12 + 7 + 9 + 130 = 159).
Re-checked by `git ls-remote --heads` at this snapshot: 164 branches.

- New since the snapshot (5): `claude/definitions-and-links-m3eoac` `bcd5a888`,
  `closure-docs-batch-2` `b46bf20f`, `closure-docs-core-map` `6920dbb9`,
  `closure-docs-reuse-2` `5e2b5393`, and `closure-next-joined` `49bf9c62`,
  whose tip is main itself. The first four are unclassified here and are NOT
  SAFE on this evidence; `closure-next-joined` loses no commit if deleted, but
  it is today's joined lane name, so it is CHECK, not SAFE DELETE, until its
  owner says the name is done.
- Tips moved since the snapshot (2, besides main): `claude/rules-people-choose-efxbpb`
  `006766c7` to `ccdbe097` and `closure-next-debt-overhang` `5dbdbfad` to
  `96d2170b`. Both were NOT SAFE and stay NOT SAFE.
- The 12 SAFE DELETE tips are unchanged and main has only advanced, so they are
  still ancestors of main; the verdict stands, with the same caution for the
  two merged today (`closure-next-hits`, `closure-next-shared`): confirm the
  lane owners are done with the names first.
- CHECK 7, LIKELY SAFE 9 and NOT SAFE 130 are unchanged as classifications;
  the 9 still need a tree or cherry diff before any deletion, which has not
  been run. Corrected totals: 164 = KEEP 1 + SAFE DELETE 12 + CHECK 8
  (7 + `closure-next-joined`) + LIKELY SAFE 9 + NOT SAFE 134 (130 + 4 new).
- Nothing was deleted, and no deletion is proposed here. Re-check heads
  immediately before any deletion Shehzad orders; this list moved by five
  branches in under an hour.

Build storage: current artifact and cache totals are unknown from here, for the
same reason as the CI verdict (no signed-in GitHub CLI, no Actions tool in the
connector). Last verified figures, not current ones: on 2026-12-19 the Lean
repo had 0 Actions artifacts and the account storage meter read 0.5 of 0.5 GB,
dominated by an `eoir-data` artifact of 4.321 GiB that was deleted that day
after a verified copy, leaving 3.221 MiB in that repo; the meter resets
2027-01-01 and the Billing check remained Shehzad's. On 2026-12-24 the Lean
repo Actions cache totalled 10,514,100,022 bytes across 7 listed caches,
nothing deleted. What is known today: `draft-check.yml` on main already runs
only on `closure-*` pushes that touch Lean, the lakefile, the manifest, the
toolchain, or itself, so a docs-only branch like this one starts no build.
Remainder: one read of the Actions artifact and cache lists by a signed-in
route, then a keep/delete list for Shehzad. No cache or artifact was deleted.

## Item 112: second strict read of 22 new files — PARTLY

Scope fixed here, because the queue named 22 files at main `598139ba` when 24
Lean files had been added since v2.37: the 19 named in the lane brief plus
`CompleteLoopConstitutionHours`, `CompleteLoopLongShareRisk` and
`CoreFamilies`. Excluded, and still unread in this lane: `CompleteLoopLot`
(123 lines) and `CoreReads` (62 lines) from before `598139ba`, and the five
files added after it (`CompleteLoopPool`, `CompleteLoopRulePath`,
`CoreFirmLives`, `CoreIdleYearly`, `CorePartPrices`). Those seven are the
genuinely missing remainder of a strict read of everything new since v2.37;
they were not read here beyond their names, sizes and theorem counts, so no
verdict on them is claimed.

How the 22 were read: every header read whole; every theorem name and
signature line skimmed (371 theorems in the 22 files); proofs not read; no
statement was re-derived and nothing was guessed. Checks per file:
(a) header against statement names and limits, (b) unnamed or supplied
hypotheses the header must carry, (c) witness really applies and is not
vacuous or conditional in a hidden way, (d) NEGATIVE drops one named
hypothesis, (e) receivers named and label honest, including the axiom evidence
file and the stage page, which exist for all 22. No `sorry`, `admit` or
`native_decide` occurs in any of the 22, and no axiom file contains `sorryAx`.

Problems, worst first, file and line on main `49bf9c62`:

1. `CompleteLoopConstitutionHours.lean` has no NEGATIVE theorem and no
   NEGATIVE section (header lines 10-41; five theorems, lines 122-278). The
   package choice has no drop-one failure beside it; the nearest is
   `CompleteLoopAmendSizeHours.reserve_cut_NEGATIVE`, which is about voters at
   one node, not about the package quota. Check (d) fails.
2. `CompleteLoopDebtOverhang.lean:44-47` labels `small_debts_clear` as the
   NEGATIVE. It is the converse direction (small debts do clear), not a
   failure when one hypothesis of `too_much_debt` is dropped, and there is no
   NEGATIVE-named theorem in the file. Check (d) is met in spirit only.
3. `CompleteLoopLongShareRisk.lean` likewise has no NEGATIVE-named theorem;
   `equal_patience_keeps` (line 915, header lines 28-29) does drop the
   patience gap and is a real drop-one, but it is filed under PROVED, so a
   reader counting NEGATIVE theorems misses it. Labelling, check (e).
4. Three witnesses are conditional on a free number, not closed yearly
   numbers: `package_witness` (`CompleteLoopConstitutionHours.lean:278`),
   `lasting_hours_witness` and `lasting_hours_owner_witness`
   (`CompleteLoopHoursVoteLasting.lean:399,432`) and `size_hours_witness`
   (`CompleteLoopAmendSizeHours.lean:453`) each take `{dc}` with
   `0 ≤ dc` and `dc < 1`. The headers say "yearly numbers" without naming the
   free `dc`. Check (c) passes only with that named.
5. Axiom evidence covers fewer declarations than the file has theorems in 11
   of the 22: `CoreGrowth` 9 of 46, `CoreGoods` 11 of 24, `CoreSectors` 15 of
   35, `CoreNewcomers` 12 of 28, `CoreFamilies` 11 of 22,
   `CompleteLoopLongShareRisk` 17 of 35, `CompleteLoopMissedPayments` 13 of
   20, `CompleteLoopDebtToOwnership` 14 of 18, `CoreOneEconomy` 7 of 11,
   `CoreWear` 7 of 8, and `CoreByPlace` 6 lines for 4 theorems and
   `CoreHits` 8 for 6 the other way. This may be the retained-evidence
   convention (headline declarations only), but the headers do not say so, so
   "every audited declaration" must not be read as "every theorem in the
   file". Check (e), wording.
6. `CompleteLoopMissedPayments.lean:52-53` says the who-bears question is
   answered in part, PARTIAL, under a header whose results section is headed
   PROVED (line 27) with no PARTIAL label at the top. The limit is honest; the
   label placement is not. Check (e).
7. `CompleteLoopHonestReader.lean:184` `no_limit_NEGATIVE` is the arithmetic
   fact that `1 < q * τ` fails for `q ≤ 1`, `τ ≤ 1`. It drops the limit, but
   it is not an economy in which readers are bought; that work is done by
   `one_hand_NEGATIVE` (line 170). Check (d) weak, not wrong.
8. `CompleteLoopGrant.lean:66-67`: `lock_floor` is accounting along one path
   with no equilibrium, and the header says so; but the PROVED list (lines
   23-41) places it beside `grant_no_last_date` without that mark in the list
   itself. Check (a), mild.
9. Every loop headline still rests on the unnamed bundles of the core
   (`VoteBase`, `InfOK`, `Within`, `VInf.Plain`, `SplitCore`, `NodeData`,
   `Joins`, `NetReg`, `GrowOK`, `PackageOK`). The headers name most of them
   and inherit the core's limits by reference; none of the 22 unfolds them.
   That is consistent with the core files, and it is still the largest thing a
   reader cannot see from these files alone. Check (b), standing.

Per-file table, five at a time. PASS means no problem found at the read level
above; PART means a problem above or a limit the header carries; FAIL is used
only for check (d) in `CompleteLoopConstitutionHours`.

| File | (a) header | (b) hypotheses | (c) witness | (d) NEGATIVE | (e) receiver/label |
|---|---|---|---|---|---|
| CompleteLoopGrant | PART, point 8 | PART, Plain and θ bound named | PASS `grant_witness` | PASS two | PART, lock equilibrium OPEN named |
| CompleteLoopDebtOverhang | PASS, sizes named | PART, VoteBase/InfOK | PASS `overhang_witness` | PART, point 2 | PASS, exact limit OPEN |
| CompleteLoopHonestReader | PASS | PART, g/τ/q given | PASS `honest_witness` | PART, point 7 | PASS, recount pattern OPEN |
| CompleteLoopOutOfOrder | PASS | PART, shock limits named | PASS `out_of_order_witness` | PASS two | PASS, charter act costless named |
| CompleteLoopConstitution | PASS, known result cited | PART, Within bundle | PASS `charter_witness` | PASS `small_quota_NEGATIVE` | PASS, stands is not wins |

| File | (a) header | (b) hypotheses | (c) witness | (d) NEGATIVE | (e) receiver/label |
|---|---|---|---|---|---|
| CompleteLoopConstitutionHours | PASS | PART, PackageOK | PART, point 4 | FAIL, point 1 | PART, standing package not computed |
| CompleteLoopHoursVoteLasting | PASS | PART, SplitCore, N jumps | PART, point 4 | PASS `endless_jumps_NEGATIVE` | PASS, PROVED with limits |
| CompleteLoopAmendSizeHours | PASS, reading stated | PART, Plain, later nodes given | PART, point 4 | PASS `reserve_cut_NEGATIVE` | PASS |
| CoreShortLives | PASS | PASS, Lives bundle is the subject | PASS `three_dates_witness` | PASS two | PASS, PROVED as NEGATIVE |
| CoreWear | PASS | PART, NetReg, age wear one rate | PASS `wear_witness` | PASS `one_rate_NEGATIVE` | PASS, unlike age wear OPEN |

| File | (a) header | (b) hypotheses | (c) witness | (d) NEGATIVE | (e) receiver/label |
|---|---|---|---|---|---|
| CoreByPlace | PASS | PART, NodeData bounds | PASS `by_place_witness` | PASS `no_work_yet_NEGATIVE` | PASS, data not chosen named |
| CoreNewcomers | PASS | PART, Joins bundle | PASS `births_witness` | PASS `born_with_nothing_NEGATIVE` | PART, finitely many join, endless OPEN |
| CoreHits | PASS, damage named as levy | PART, damage bounded part of output | PASS `hit_witness`, vote decides nothing there | PASS `alone_NEGATIVE` | PART, unmended stock OPEN |
| CoreSectors | PASS | PART, first stocks in best proportions | PASS `sector_witness` | PASS `unlike_wear_NEGATIVE` | PASS, no entry or exit named |
| CoreGoods | PASS | PART, Mix and HawkinsSimon | PASS `goods_witness` | PASS `last_date_NEGATIVE` | PART, unlike parts and baskets OPEN |

| File | (a) header | (b) hypotheses | (c) witness | (d) NEGATIVE | (e) receiver/label |
|---|---|---|---|---|---|
| CoreGrowth | PASS | PART, GrowOK, Plain, fixed hours | PASS `growing_witness` | PASS `too_fast_NEGATIVE`, values only | PASS |
| CoreOneEconomy | PASS, three files joined | PART, inherits all three limits | PASS `one_economy_witness` | PASS `stock_without_heir_NEGATIVE` | PART, baskets not joined |
| CoreFamilies | PASS | PART, family always has a living member | PASS `families_witness` | PASS `no_heir_NEGATIVE` | PASS, newcomers without family elsewhere |
| CompleteLoopLongShareRisk | PASS | PART, Plain, same curvature, no wages | PASS `risk_witness` | PART, point 3 | PART, wage risk OPEN |
| CompleteLoopWhoKeeps | PASS | PART, Plain except two statements | PASS `who_keeps_witness` | PASS `use_falls_NEGATIVE` | PART, locked grant equilibrium OPEN |

| File | (a) header | (b) hypotheses | (c) witness | (d) NEGATIVE | (e) receiver/label |
|---|---|---|---|---|---|
| CompleteLoopMissedPayments | PART, point 6 | PART, pledged part given | PASS `missed_witness` | PASS three | PART, later misses OPEN |
| CompleteLoopDebtToOwnership | PASS, who loses stated | PART, freeze and parts given, no vote | PASS `path_witness` | PASS two | PART, pay-until-gone rule OPEN |

Counts: 22 files, 371 theorems, 22 witnesses present, NEGATIVE-named theorems
in 19 files, absent in 3 (`CompleteLoopDebtOverhang`,
`CompleteLoopConstitutionHours`, `CompleteLoopLongShareRisk`), of which one
has no drop-one at all. Stage pages and axiom files present for 22 of 22.

## Item 113: next release — BLOCKED on decisions, preparation done here

Already done: v2.37 is tagged and released on GitHub and published on Zenodo
once (release commit `336f3cfd`, DOI `10.5281/zenodo.25620320`). Main since
then carries 29 new Lean files and a manifest of 2,053 modules and 22,124
audited declarations. `docs/PROGRAMME_STATUS.md` already describes the
post-v2.37 additions on main. No tag beyond v2.37 exists, and no release
branch for a next version exists; the `release-*` branches are old versions
v2.12 to v2.28 and `release-v230`, several with no matching tag, which is why
they are CHECK and not SAFE DELETE in item 94.

Blocked, in this order, each a decision for Shehzad and none taken here:

1. The version number. Unknown until he names it; nothing in this file
   assumes v2.38 or any other number.
2. The release commit: which main head, after the lanes still moving today
   (five branches appeared and two tips moved during this snapshot) have
   landed or been left out by name.
3. Whether to tag, release on GitHub, and publish on Zenodo, each separately.

Gates, all to pass on the chosen release commit before any of those decisions
is acted on: full build green with zero errors and zero warnings; axiom audit
with no `sorryAx` and every audited declaration on the standard axioms;
retained manifest regenerated and its module and declaration counts matching
the tree; README, `docs/PROGRAMME_STATUS.md`, stage pages and
`docs/OLDER_GAPS.csv` in step with the code; release notes checked line by
line against theorem statements, with the limits in item 112 carried into the
notes and no headline claiming more than its theorem; author and committer
Shehzad Ahmed only, no other attribution anywhere in commits or files; CI
verdict read back from GitHub for the exact release head, not inferred from
the manifest.

Release notes draft, skeleton only, to be filled at the chosen head: what was
added since v2.37, grouped as named stocks, wear and damage
(`CoreSectors`, `CoreWear`, `CoreHits`, `CorePartPrices`); many goods and
growth (`CoreGoods`, `CoreGrowth`); people (`CoreFamilies`, `CoreShortLives`,
`CoreNewcomers`, `CoreOneEconomy`, `CoreByPlace`); rules chosen and changed
(`CompleteLoopConstitution`, `CompleteLoopConstitutionHours`,
`CompleteLoopAmendSizeHours`, `CompleteLoopHoursVoteLasting`,
`CompleteLoopOutOfOrder`, `CompleteLoopRulePath`); grants, shares and who
keeps (`CompleteLoopGrant`, `CompleteLoopLongShareRisk`,
`CompleteLoopWhoKeeps`, `CompleteLoopPool`); debt (`CompleteLoopDebtOverhang`,
`CompleteLoopMissedPayments`, `CompleteLoopDebtToOwnership`); firms, idle
compute and the honest reader (`CoreFirmLives`, `CoreIdleYearly`,
`CompleteLoopHonestReader`); and `CompleteLoopLot` and `CoreReads`. Each group
gets its limits from the file headers, the OPEN items stay OPEN in the notes,
and the counts line is written from the manifest at the release head, not
copied from this snapshot.

## What was read, skimmed, guessed, not checked

Read whole: the 22 headers, the job 9 branch list counts and verdicts,
`docs/PROGRAMME_STATUS.md` opening, the mortgage plan commit record.
Skimmed: all 371 theorem signature lines in the 22 files, the five post-snapshot
files by name and theorem count only. Guessed: nothing; where a figure could
not be read (main CI, current storage) it is marked unknown. Not checked:
proofs, the seven excluded new files, tree diffs for the 9 likely-safe
branches, current Actions artifacts and caches, and the formula repo beyond
the mortgage commit record.
