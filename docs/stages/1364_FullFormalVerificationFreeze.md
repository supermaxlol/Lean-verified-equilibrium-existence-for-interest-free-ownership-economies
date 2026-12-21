# Stage 1364: Full formal verification freeze

**Label: PARTIAL.** Module:
`FullFormalVerificationFreeze.lean` (namespace
`FullFormalVerificationFreeze`). Milestone 10 (architecture and
release), row 1364 of `CLOSURE_1317_1366_MAP.md`: base is
`verify_release` / `check_build_log` with the manifest stopping
at 1146; gap is a green full build plus harvest at the freeze
head. This stage formalises the freeze criteria and proves each
leg necessary. It does not perform the build, regenerate the
manifest, or claim a freeze. Integrated in v2.32.

## The position, plainly

The retained manifest (`evidence/verification-manifest.json`)
records `latest_stage = 1146`, 988 modules and 7101 audited
endpoints. The landed frontier is beyond 1146, so on the
criteria formalised here the present record cannot freeze:
coverage fails. `staleEvidence` states that position as a
record (manifest `Icc 0 1146`, frontier `Icc 0 1290`, every
other leg satisfied) and `stale_evidence_not_freeze` proves it
is not freeze-ready, with exactly 144 missing stages
(`stale_missing_card`). Those numbers are supplied
documentation state, not a build outcome.

## Results

- `standardAxioms` / `mem_standardAxioms_iff` /
  `sorry_axiom_not_standard` / `standardAxioms_card`: the whitelist
  is exactly `propext`, `Classical.choice`, `Quot.sound`;
  `sorryAx` is outside it. This mirrors the `STANDARD` set in
  both scripts.
- `FreezeEvidence` (eleven data fields, each on its own line)
  and `FreezeReady` (nine legs: manifest coverage, manifest
  exactness, same head, zero errors, zero `sorry`, audit
  completeness, audit exactness, standard axioms, pinned
  toolchain).
- `freeze_ready_iff`: readiness is exactly the conjunction of
  its legs. `freeze_manifest_eq_frontier`,
  `freeze_printed_eq_declared`, `freeze_card_eq`,
  `freeze_audit_card_eq`, `freeze_axiom_named`: the equalities
  and counts a freeze would license.
- NEGATIVE, necessity of every leg:
  `stale_manifest_not_freeze`, `orphan_manifest_not_freeze`,
  `head_mismatch_not_freeze`, `errors_not_freeze`,
  `sorry_not_freeze`, `missing_audit_not_freeze`,
  `extra_audit_not_freeze`, `nonstandard_axiom_not_freeze`,
  `sorry_axiom_not_freeze`, `toolchain_not_freeze`, plus the
  two-sided forms `overcovered_not_freeze` and
  `undercovered_not_freeze`.
- `missingStages`, `missing_empty_iff`, `missing_card`,
  `missing_pos_of_proper`, `freeze_missing_empty`: missing-set
  arithmetic; a proper sub-manifest always leaves a positive
  missing count.
- `staleEvidence`, `stale_evidence_not_freeze` (NEGATIVE),
  `stale_missing_card` (= 144), `stale_other_legs`: coverage is
  the sole failing leg at the supplied numbers, so manifest
  regeneration to the frontier head is the named repair.
- `intervalEvidence`, `interval_stale_not_freeze` (NEGATIVE,
  any `m < f`), `interval_missing_card` (= `f - m`),
  `interval_equal_freeze`: the obstruction and its repair in
  general, not only at 1146/1290.
- Freeze dynamics: `extendFrontier` / `extendBoth` /
  `extend_frontier_breaks_freeze` (NEGATIVE: a new stage alone
  breaks a freeze) / `extend_both_preserves_freeze`;
  `rehead` / `freeze_not_transferable` (NEGATIVE: evidence at
  one head does not freeze another).
- Audit harvest: `AuditLeg`, `freeze_audit_leg`,
  `audit_leg_iff` (printed = declared plus standard axioms),
  `print_more_preserves_complete`,
  `extra_print_breaks_exactness` (NEGATIVE: completeness is
  monotone in the printed set, exactness is not),
  `manifest_growth_preserves_coverage`.
- `exemplar_width`: Stage 1090
  `CertifiedAlgorithms.bisection_width` at numbers
  (`width 8 3 = 1`), one landed endpoint of the kind a harvest
  records.
- `witnessEvidence` / `witness_freeze_ready` / `freeze_witness`
  (non-vacuity): all legs discharged at small numbers
  (frontier = manifest = `{1,2,3}`, declared = printed =
  `{10,20}`, axioms `{propext}`, heads equal, counts zero),
  alongside the stale record failing and the dynamics at
  stage 4. The predicate is neither vacuous nor automatic.

## Built on

Stage 1090 (`CertifiedAlgorithms.width`,
`CertifiedAlgorithms.bisection_width`; signature grep-verified
in `formal/CertifiedAlgorithms.lean`, the only import).
Supplied documentation state, read directly:
`scripts/verify_release.py` (hash binding, source/log
rejections, printed = manifest = log declaration lists,
standard-axiom whitelist, import closure, pinned revisions and
toolchain), `scripts/check_build_log.py` (fresh-log check: no
`sorryAx`, no errors, completion line, every audited
declaration present with standard axioms), and
`evidence/verification-manifest.json` (`latest_stage = 1146`,
988 modules, 7101 audited endpoints). Stages 1362/1363 are
prose neighbours only; no unintegrated draft (1291–1316 or
1317–1366) is imported.

## Assumptions supplied vs derived

| Supplied | Derived |
|---|---|
| Every field of every `FreezeEvidence` record (frontier, manifest, declared/printed sets, axioms used, heads, counts, toolchain strings) | `FreezeReady` is exactly its nine legs; manifest = frontier and printed = declared under a freeze |
| Manifest position 1146, frontier 1290, 988 modules, 7101 endpoints (documentation state) | Stale record not freeze-ready; 144 missing stages; coverage the sole failing leg |
| The standard-axiom whitelist and pinned toolchain string, from the scripts | Necessity of each leg (ten NEGATIVE forms, counting sorryAx separately); `sorryAx` excluded |
| Stage 1090 `bisection_width` as a landed endpoint | Freeze dynamics: frontier-only extension breaks, joint extension preserves, no transfer across heads |
| That a record faithfully describes a real build (not checked here) | Audit-harvest equivalence; completeness monotone, exactness not |

## Gaps and open items

- The freeze itself: no green full build at a freeze head is in
  hand and no harvest at such a head has been performed. The
  manifest must be regenerated from 1146 to the frontier head
  and `check_build_log.py` run against that build's log. That
  is compiler and scripting work at integration, not a theorem
  gap in the criteria.
- Hash binding, import closure, dependency-revision pinning and
  declaration-list order are checked by the scripts outside
  Lean; this stage formalises the set-level content only and
  does not claim the script-level checks follow from it.
- The record-to-reality link is supplied: `FreezeReady` over a
  record does not prove the record describes an actual build.
- Whether the frontier at integration is 1290 or beyond, and
  the resulting missing count, must be recomputed at the freeze
  head; 144 is the gap at the supplied numbers only.

## Not claimed

That any build is green; that the manifest covers the current
frontier; that 988 modules or 7101 endpoints describe the
present library; that satisfying `FreezeReady` certifies a real
build; empirical validity of anything. Consistent with the
closure map, this stage closes the criteria question and names
the remaining gap as a build plus harvest.

## Risks

Not compiled locally (no Lean toolchain or oleans available in
this environment; the only import is the landed
`CertifiedAlgorithms`). CI at integration is the first
compiler. Fix-forward spots: `decide` closing subset and
membership goals over the defined `standardAxioms`,
`witnessEvidence` and `intervalEvidence` records (kernel
unfolding of the definitions); `simp [staleEvidence]` /
`simp [intervalEvidence, ...]` reducing interval membership
goals; `simp [missingStages, Finset.sdiff_eq_empty_iff_subset]`
in `missing_empty_iff`; `Finset.Icc_subset_Icc` argument form
(two inequalities, as used in landed `EndogenousMoney`);
`simp [staleEvidence, Nat.card_Icc]` and the interval
analogue closing the card arithmetic after `missing_card`;
anonymous-constructor flattening in `freeze_ready_iff` and the
`refine` tuples against the nine-field `FreezeReady`;
`Finset.exists_of_ssubset` destructuring in the over/under-
covered NEGATIVEs. Hygiene: no `sorry`/`admit`, no variable
named with the lambda glyph, structure fields each on their
own line, qualified `#print axioms` for every declaration
(56 declarations, 56 prints).

## Priority 1 and 3 audit

`freeze_ready_iff_witness` now applies `freeze_ready_iff` to the witness record. `one_error_not_freeze_NEGATIVE` changes only the error count in that record. No freeze is performed. The stage stays PARTIAL. Declaration count is 56, with 56 qualified `#print axioms` lines. The appended pair was not compiled in this backfill round; CI is the compiler verdict.
