# Stage 1366: Endogenous reproducing economy release

**Label: PARTIAL.** Module:
`EndogenousReproducingEconomyRelease.lean` (namespace
`EndogenousReproducingEconomyRelease`). Milestone 10
(architecture and release), row 1366 of
`CLOSURE_1317_1366_MAP.md`, the capstone target of the closure
programme: base is existing release machinery (squash, pages, a
notes draft); gap is the synthesis release after 1331 (primary
target) and 1346, with the DOI decision still open and not to be
invented. This stage formalises the release criteria and proves
each leg necessary. It does not perform the release, integrate
any milestone, choose a DOI, or claim a complete economy.
Integrated in v2.32. The record below is a historical snapshot, not current repository state.

## Historical snapshot position, plainly

The supplied record `currentEvidence` is a historical snapshot of the v2.34 candidate, taken before v2.34 and v2.35 were released. It is not the current repository state. In that snapshot all seven required milestones are covered, the version advances from minor 33 to 34 with tag "v2.34", notes are present, scope is stated, no complete economy is claimed, error and `sorry` counts are recorded as zero, and the manifest frontier is Stage 1781. The one failing leg is the unrecorded DOI decision, so `current_not_release` holds and `current_missing_card` is 0. Those numbers are supplied documentation state, not a build outcome.

## Results

- `requiredMilestones` (`{1321, 1331, 1346, 1362, 1363, 1364,
  1365}`), `mem_requiredMilestones_iff`,
  `requiredMilestones_card` (= 7), `primary_required`
  (1331 required).
- `ReleaseEvidence` (fifteen data fields, each on its own line)
  and `ReleaseReady` (twelve legs: milestone coverage,
  milestone exactness, version advance, tag matches citation
  version, DOI decision recorded, notes present, scope stated,
  no complete economy claimed, no mislabelled PARTIAL, zero
  errors, zero `sorry`, manifest current).
- `release_ready_iff`: readiness is exactly the conjunction of
  its legs. `release_covered_eq_required`,
  `release_all_milestones_covered`, `release_primary_covered`,
  `release_synthesis`, `release_covered_card` (= 7),
  `release_no_complete_claim`: the equalities and headline
  consequences a release would license.
- NEGATIVE, necessity of every leg:
  `missing_milestone_not_release`,
  `missing_primary_not_release` (1331 specifically),
  `orphan_milestone_not_release`,
  `version_not_advancing_not_release`,
  `tag_mismatch_not_release`, `doi_undecided_not_release`,
  `notes_absent_not_release`, `scope_unstated_not_release`,
  `no_complete_economy_claim_NEGATIVE`,
  `mislabelled_partial_not_release`, `errors_not_release`,
  `sorry_not_release`, `manifest_stale_not_release`, plus the
  two-sided forms `overcovered_not_release` and
  `undercovered_not_release`.
- `missingMilestones`, `missing_empty_iff`, `missing_card`,
  `missing_pos_of_proper`, `release_missing_empty`,
  `missing_card_lt_of_complete`: missing-set arithmetic;
  completing a missing required milestone strictly decreases
  the missing count.
- `currentEvidence`, `current_not_release` (NEGATIVE),
  `current_missing_card` (= 0), `current_failing_legs`,
  `current_other_legs`: the v2.34 candidate snapshot fails only
  the DOI-decision leg.
- Release dynamics: `completeMilestone` /
  `missing_card_lt_of_complete`; `cover_more_preserves_coverage`
  with `orphan_addition_breaks_exactness` (NEGATIVE: coverage
  is monotone, exactness is not); `extendRequired` /
  `extend_required_breaks_release` (NEGATIVE: a new required
  milestone alone breaks a release); `withMinor` /
  `release_not_at_released_version` (NEGATIVE: no transfer back
  to the released version).
- Landed exemplars at numbers: `exemplar_reproducing` (Stage
  1186 `worked_example_wave4`: `Kstar = 8`, `Cstar = 4`,
  `Ystar = 16`) and `exemplar_infinite` (Stage 1276
  `infinite_capstone_witness`: stationary stocks `K = 1`,
  `Kc = 1`), cited, not re-derived.
- `witnessEvidence` / `witness_release_ready` /
  `release_witness` (non-vacuity): all twelve legs discharged
  at small numbers (all seven milestones covered, minor 31 past
  30, tag and citation version "v2.31" as an illustration of
  the criteria, DOI decision recorded, notes present, scope
  stated, no complete economy claimed, counts zero, manifest
  current), alongside the snapshot record failing on the DOI
  leg, its missing count of zero (1331 already covered in the
  snapshot, so completing it again leaves the count at zero),
  and both exemplars. The predicate is neither vacuous nor
  automatic.

## Built on

Stage 1186 (`EndogenousReproducingEconomy.worked_example_wave4`;
`StationaryPartialDepreciationComputeGE.Kstar`, `Cstar`,
`Ystar`) and Stage 1276
(`InfiniteCapstone.infinite_capstone_witness`,
`InfiniteCapstone.InfiniteAssumptions`, cited with named
arguments `I := Fin 1`, `κ := Fin 1`, `J := Fin 1`,
`P := Unit` for the section implicits); signatures
grep-verified in `formal/EndogenousReproducingEconomy.lean`
and `formal/InfiniteCapstone.lean`, the only imports. Supplied documentation state in the snapshot: the v2.34 candidate record described above. Stages 1321, 1331, 1346 and 1362–1365 are required milestones and prose neighbours only; they are not imported. The only imports are Stage 1186 and Stage 1276.

## Assumptions supplied vs derived

| Supplied | Derived |
|---|---|
| Every field of every `ReleaseEvidence` record (milestone sets, version minors, tag/version strings, four flags, counts, manifest/frontier positions) | `ReleaseReady` is exactly its twelve legs; covered = required and card 7 under a release |
| Historical v2.34 candidate snapshot: all required milestones covered, minor 33 to 34, tag "v2.34", manifest frontier 1781, DOI decision unrecorded | Snapshot not release-ready on the DOI leg only; zero milestones missing |
| The required milestone list {1321, 1331, 1346, 1362, 1363, 1364, 1365} from the closure map | Necessity of each leg (thirteen NEGATIVE forms, counting the primary-target and two-sided forms); no complete economy claim compatible with readiness |
| Stage 1186 worked example and Stage 1276 infinite witness as landed exemplars | Release dynamics: completion strictly reduces the missing count, orphan addition breaks exactness, extending the required list breaks a release, no transfer to the released version |
| That a record faithfully describes a real repository state (not checked here); which DOI to cite (not decided here) | Synthesis consequences: 1331 covered, version advances, DOI decision recorded, no complete claim, labels honest |

## Gaps and open items

- The release itself: no required milestone is integrated.
  1331 and 1346 must land first, then 1362–1365, each with its
  own label, witness and NEGATIVE legs, before coverage can
  hold. That is integration work in dependency order, not a
  theorem gap in the criteria.
- Version and citation: the version must advance past v2.30
  and `CITATION.cff` must be brought from "2.29" to the tagged
  version string; the witness "v2.31" illustrates the criteria
  and decides nothing.
- The DOI decision (concept DOI versus version DOI) remains
  open and is not taken here; the criteria require only that
  it be taken and recorded before release. No DOI value is
  asserted for the synthesis release.
- Release notes are a draft outside the release; they must be
  present in what is released, with the scope stated and no
  complete economy claimed.
- The manifest must be regenerated from 1146 to the release
  frontier and the build at that head must be green with zero
  `sorry`; the zero error/`sorry` counts in `currentEvidence`
  are as recorded for the criteria, not a build claim.
- The record-to-reality link is supplied: `ReleaseReady` over
  a record does not prove the record describes an actual
  repository state, and the frontier at integration must be
  recomputed then; 1290 is the supplied landed frontier only.

## Not claimed

That any build is green; that any required milestone is
integrated, proved or release-ready; that a complete economy
has been formalised (the predicate expressly excludes claiming
one, and the exemplars are a stationary worked example and an
assumptions package with supplied legs); that any particular
DOI should be used; that satisfying `ReleaseReady` certifies a
real repository state; empirical validity of anything.
Consistent with the closure map, this stage closes the criteria
question and names the remaining gap as integration of
1321–1365 in order, the version/citation/DOI decisions, notes,
and a green build with a current manifest.

## Risks

Not compiled locally (no Lean toolchain or oleans available in
this environment; the imports are the landed
`EndogenousReproducingEconomy` and `InfiniteCapstone`, both
heavy). CI at integration compiles the integrated library. Fix-forward
spots: conjunction projections `.2.2.1` / `.2.2.2.1` /
`.2.2.2.2.1` into `worked_example_wave4` (component order
kappa, betaEff, Kstar, Cstar, Ystar, Kcstar, existence, as
grep-read); `obtain ⟨A, -, hK, hKc, -⟩` flattening of
`infinite_capstone_witness` and the `A.st.sStar.K` /
`A.st.sStar.Kc` projections copied from its statement;
`decide` closing membership, subset and card goals over the
defined `requiredMilestones`, `currentEvidence` and
`witnessEvidence` records (kernel unfolding of the
definitions); `rfl` for `currentEvidence.required =
requiredMilestones` in `current_not_release`;
`simp [missingMilestones, currentEvidence,
requiredMilestones]` closing `current_missing_card`;
anonymous-constructor flattening in `release_ready_iff` and
the `refine` tuples against the twelve-field `ReleaseReady`;
`Finset.exists_of_ssubset` destructuring in the over/under-
covered NEGATIVEs; the `constructor` split of `⊂` into subset
and not-superset in `missing_card_lt_of_complete`, with
`simp only [missingMilestones, completeMilestone, ...]`
reducing the projections; `Bool.noConfusion` closing the flag
NEGATIVEs after rewriting. Hygiene: no `sorry`/`admit` as proof
terms, no variable named with the lambda glyph, structure
fields each on their own line with their own type, qualified
`#print axioms` for every declaration (55 declarations, 55
prints).

## Priority 1 and 3 audit

`release_synthesis_witness` now applies `release_synthesis` to the witness record. `version_held_not_release_NEGATIVE` changes only the minor version in that record. No release is performed. The stage stays PARTIAL.

## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
## Priority 4 composition update

`release_synthesis` is a bookkeeping projection of
`ReleaseReady` fields and applies no imported theorem.
`release_synthesis_composed` is the headline-level composition:
the projection joined to Stage 1186 `worked_example_wave4` and
Stage 1276 `infinite_capstone_witness`, applied by name in its
proof at their numbers. The exemplars do not feed the release
predicate and the predicate does not certify the exemplars.
Joining milestone coverage in the record to the actual
milestone theorems is OPEN. Label remains PARTIAL.

## Backfill audit (1365–1369 round)

Witness + NEGATIVE pair already present in formal, so no Lean
change: `release_synthesis_witness` applies `release_synthesis`
by name at `witnessEvidence`/`witness_release_ready` (with
`release_witness` and the composed headline
`release_synthesis_composed` beside it), and
`version_held_not_release_NEGATIVE` drops the single named
`version_advances` leg in the same witness record. No separate
`Witness1366` module. Count corrected against formal: 55
declarations, 55 qualified `#print axioms` lines (note
previously said 51). Label remains PARTIAL; not upgraded, no
release performed or claimed. Not compiled in this round —
note-only alignment; CI is the verdict.
