# Older gaps, seven PARTIAL labels, stages 1785-2040 and the roadmap: reconciliation

Checked 25 December 2026 against main `49bf9c62d12fd225103962d1f769b085b3c1f6a1`
(CI run 51790500428 in progress at check; previous main `42447e72` CI 51788445281 success).
No new proof is claimed here. A relabel or rename is not a fix. The fix-brief and the
hollow nine remain OPEN for Claude and are not claimed here.

## Corrected counts first

`docs/OLDER_GAPS.csv` on main has 411 rows: 69 ANSWERED, 179 PARTLY ANSWERED,
11 ON MAIN, 152 OUTSIDE PROOF, 0 OPEN. The older count 178 partly / 1 open is stale:
row 45 (stage 1769, new people) moved OPEN to PARTLY on main with `CoreNewcomers`,
and rows 35 and 56 gained `CoreFirmLives`. 69 + 179 + 11 + 152 = 411.

Re-audit of the 179 partly rows against the 29 Lean modules added after v2.37
(`336f3cfd` to `49bf9c62`), per row in `docs/audit/older_gaps_reaudit_2026-12-25.csv`:
0 closed, 68 still PARTLY but narrowed by a named new theorem, 111 still PARTLY
unchanged. 68 + 111 = 179. No partly row is closed by the new modules: each new
theorem carries its own named limit (charter chosen once, grant floor under use not
ownership, claim-part prices with no trade, firms without fixed cost or least size,
newcomers finite only), and that limit is the row's remaining gap.

The 152 outside rows, per row in the same CSV: 116 not Lean-settleable (70 facts
about the real world, 35 legitimacy/consent/values, 6 legal validity, 3 release
gates, 1 religious validation, 1 objectives of AI agents), 15 Lean-conditional only
(hardness of a computation: a scheme conditional on a named assumption can be
formalised, hardness itself cannot), 20 mixed engineering (mechanism modellable,
deployment not settleable by proof), 1 Lean-settleable in principle (row 47, cost
of computing an equilibrium; no such theorem on main yet).
116 + 15 + 20 + 1 = 152.

## Item by item

- Item 55, older gaps: PARTLY DONE on main, PARTLY DONE branch waiting, remainder
  done here. On main: the 411-row list with corrected counts above, and
  `docs/PROGRAMME_STATUS.md` lines 43-47 stating them. Branch waiting:
  `closure-docs-gap-triage` `4e804f8c` adds `docs/OLDER_GAPS_TRIAGE.csv`
  (342 rows: 12 threatens main theorem, 44 limits how general it is, 263 changes
  how it is read, 18 only older wording, 5 UNSURE; states there are the stale
  178 partly / 1 open) and is not on main; no CI run found for that branch.
  Missing remainder was the re-audit against post-v2.37 main and the outside
  classification: this file and its CSV.
- Item 57, seven older main theorems kept PARTIAL: DONE on main. Stages 400, 486,
  498, 511, 531, 796, 798 each carry `Status: PARTIAL` with a named gap in
  `docs/stages/400_CycleIterate.md`, `486_TradeFeedback.md`,
  `498_InvestmentGrowth.md`, `511_ExactGrowth.md`, `531_ShareDynamics.md`,
  `796_RecurrentFloor.md`, `798_ExpectedFloor.md`. Branch
  `closure-docs-partial-seven-8065d37` `1b72424f` (draft-check 51034792808 success)
  holds byte-identical blobs for all nine files it touches, so it is redundant
  waiting, not missing work. Keeping the label is honest labelling, not a fix:
  the seven gaps (supplied per-date data, assumed trade rule, assumed scale
  following savings twice, given returns, assumed recurrence, assumed
  measurability/integrability) remain open as mathematics.
- Item 58, stages 1785-2040 kept PARTIAL: DONE branch waiting, labels on main.
  All 256 stage notes 1785-2040 exist on main (256 of 256, none missing).
  Branch `closure-docs-older-gaps` `ed292920` adds
  `docs/audit/older_gaps_1785_2040.csv` (256 rows, one per stage, file and line
  and supplied-instead-of-derived named; 24 rows name nothing supplied) and
  `docs/audit/status_line_conflicts_by_cause.md`; neither is on main and no CI
  run was found for that branch. This re-audit checked the 179 partly rows in
  full against new-module headers; it did not re-read all 256 stage proofs, so
  the 256-row audit itself remains branch evidence, not re-verified here.
- Item 68, old roadmap pages: NOT DONE before this branch. `docs/ROADMAP.md`
  still opened "Current position (14 December 2026; v2.30 released)". This branch
  adds a current position at the top and keeps the old text below as history.
  Nothing in the old text is deleted.

## How this was checked

Read in full: `docs/OLDER_GAPS.csv` (411 rows), the triage CSV on its branch,
`docs/PROGRAMME_STATUS.md` complete-core section, `docs/ROADMAP.md` headings.
Skimmed: headers of the 29 post-v2.37 modules and the seven stage notes' status
lines; blob identity for item 57. Not checked: the 256 stage proofs of
1785-2040 line by line, and no Lean build was run for this docs-only change.
Guessed: nothing; narrowed verdicts name the theorem and the remaining limit.
