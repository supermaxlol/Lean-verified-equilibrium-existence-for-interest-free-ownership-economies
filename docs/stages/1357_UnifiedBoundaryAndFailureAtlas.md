# Stage 1357: Unified boundary and failure atlas

**Status: PARTIAL.** Milestone 9 (closure map row: partial —
NEGATIVEs throughout, boundary legs per capstone; gap: one
catalogue keyed to canonical economy). This stage keys nine
landed failure results to one common four-leg frame and proves
the frame logic, including new NEGATIVEs about scalar
certificates. The margins are supplied coordinates, not derived
from or joined to a canonical economy; that keying remains
pending the Stage 1317 integration. Integrated in v2.32;
Stage 1324 is context only and is not imported.

Stage 1039 (`BoundaryAtlas`) already catalogued Stages
984–1038 and claimed no completeness beyond its list. This
stage extends the idea to later subsystems and adds the common
frame Stage 1039 did not have: physical `V_P`, financial `V_F`,
institutional `V_I` and coordination `V_C` viability legs, a
signed margin per leg (nonnegative holds, negative fails,
margin `0` is the exact boundary), and a mode-to-leg assignment
stated once in `modeLeg`.

## Atlas

| Mode | Leg | Failure | Landed stage / theorem | Cited as |
|---|---|---|---|---|
| `upkeepDeficit` | physical | harmonic deficits tend to `0` yet defeat every finite reserve; summable deficits have exact prefix deficit `2` | 1275 `ViabilityForever.deficit_boundary_cases` | `cited_upkeep_deficit` |
| `viabilityLegBinding` | coordination | clearing, capacity, solvency and reserve legs each bind alone; no leg is redundant | 1156 `ComputeProjectViabilityPath.constraints_independent` | `cited_viability_legs_independent` |
| `reserveRun` | financial | reserve `1/10` below the sharp `6/25` does not honour exits `1/5` after loss `1/20`; stayers get `31/40 < 19/20` | 1033 `ReserveExit.example_run`, via 1039 `BoundaryAtlas.b35_reserve_sharp` | `cited_reserve_run`, `cited_prior_atlas_entry` |
| `fundingGap` | financial | principal `1` against output `0`/`4`: interest-free loan returns `1/2` in expectation, fair ownership share `1/2` returns `1` | 1032 `FundingProvider.example_gap` | `cited_funding_gap` |
| `stochasticInsolvency` | financial | expected cash positive with insolvent mass `1/2`; law/pathwise solvency fail; refill reserve strictly stronger than solvency | 1192 `StochasticComputeSolvency.expected_solvent_not_pathwise`, `refill_reserve_strict` | `cited_stochastic_solvency`, `cited_refill_reserve_strict` |
| `concentrationCapture` | institutional | vote cap holds, no singleton decisive at capped weights, yet top share `3/5 > 1/2`, index `11/25 > 1/4` | 1262 `ConcentrationBounds.cap_bounds_vote_not_shares` | `cited_concentration_capture` |
| `issuanceFloor` | institutional | floor `1/8` below every grant share, yet no interior pure governance fixed point | 1285 `IssuanceFloorFixedPoint.pure_fixed_point_may_not_exist` | `cited_issuance_floor` |
| `recognitionShortfall` | institutional | nothing recognised: receipts `0`, cash falls by at least `s > 0` per date, opening cash exhausted, buffer at least `n * s` | B2 `EscFinancedProject.unrecognised_cannot_fund` | `cited_recognition_shortfall` |
| `governanceCycle` | coordination | majority cycle A > B > C > A, nothing on the menu unbeaten | 1267 `AmendmentCycles.majority_cycle` | `cited_governance_cycle` |

Every cited name and signature was grep-verified against
`formal/`; each `cited_…` theorem restates its source in full
and is proved by it, with named arguments for section-implicit
parameters (`S`, `P`, `b`, `lines`, `I`, `ρ`/`eb`/`ℓb`).

## Results

- `catalogue_length`, `leg_coverage`: nine modes; every leg
  carries at least one. Leg coverage only — not exhaustiveness.
- Frame logic: `allHold_iff`, `someFail_iff_not_allHold`,
  `weakest_le_margin`, `weakest_nonneg_iff_allHold`,
  `deficit_eq_zero_iff_allHold`, `deficit_pos_iff_someFail`.
  All legs hold iff each margin is nonnegative iff the weakest
  margin is nonnegative iff the deficit `max (-weakest) 0` is
  zero; some leg fails iff the deficit is positive.
- Composition: `allHold_mono`, `failure_antitone`,
  `allHold_add` — weakly larger margins preserve all-hold and
  cannot repair a failure; buffers add leg by leg.
- `boundary_sharp`: margin `0` holds, margin `-ε` fails for
  every `ε > 0`. No slack at the boundary.
- `each_leg_fails_alone`, `leg_separability`: each leg can be
  the unique failing leg while the other three hold, mirroring
  Stage 1156 independence in margin coordinates.
- `weakest_is_certificate`: `0 ≤ weakest` is equivalent to all
  legs holding — a scalar certificate exists, but only as
  weakest-leg monitoring.
- `atlas_package` (headline): leg coverage, separability, the
  certificate NEGATIVEs, the weakest-leg certificate, the
  simultaneous-failure NEGATIVE, and the sharpest cited
  conclusion from six subsystems in one conjunction.

## NEGATIVE

- `no_aggregate_certificate_NEGATIVE` (headline, new): no
  function of the aggregate margin alone certifies all four
  legs. `goodState` (all legs at `1`) and `failPhysicalState`
  (margins `-1, 2, 2, 1`) share aggregate `4`
  (`same_aggregate_NEGATIVE`, with all four single-leg failures
  at aggregate `4`), so any aggregate predicate is wrong on
  one of them. `no_threshold_certificate_NEGATIVE`: no buffer
  level `t` with `t ≤ aggregate` equivalent to all holding.
- `no_single_leg_certificate_NEGATIVE` (new): for every leg,
  no function of that leg's margin alone certifies all four;
  the named leg can sit at margin `1` while another fails.
- `aggregate_unbounded_despite_failure_NEGATIVE` (new): for
  every bound `B`, a state with aggregate above `B`, physical
  leg failing, other three holding. No aggregate buffer
  excludes a named leg failure.
- `simultaneous_failure_not_single_mode_NEGATIVE` (new):
  `doubleFailState` (`-1, -1, 3, 3`, aggregate `4`) fails two
  legs together and matches no single catalogue entry. Joint
  failures need joint entries, not supplied here.
- `modeLeg_not_injective_NEGATIVE`: the leg does not determine
  the mode — reserve runs and funding gaps share the financial
  leg. Leg-level diagnosis is coarser than mode-level.

## Witness

`witness_atlas`: same-aggregate states at aggregate `4`,
weakest margins `1` and `-1`, deficits `0` and `1`; catalogue
counted at nine, two modes on the financial leg, governance
cycle on coordination; `boundary_sharp` at `ε = 1/10` (margin
`0` holds, margin `-(1/10)` fails); and
`aggregate_unbounded_despite_failure_NEGATIVE` at bound `100` —
a state clearing aggregate `100` with the physical leg failing
and the other three holding. All headline hypotheses are
discharged at these concrete numbers.

## Supplied vs derived

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Four legs; mode-to-leg assignment | Supplied | classification, stated in `modeLeg` |
| Margins of any state | Supplied | coordinates, not canonical-economy derived |
| Deficit paths; budgets; reserve/exit parameters | Supplied | Stages 1275, 1156, 1033 |
| Output distribution; shock law and cash states | Supplied | Stages 1032, 1192 |
| Share profile and cap; patience and issuance rule | Supplied | Stages 1262, 1285 |
| Recognition record and budget lines; constitution menu | Supplied | Stages B2, 1267 |
| Leg coverage; leg coarser than mode | Derived | catalogue as listed |
| Frame logic; deficit sign; composition; boundary sharpness | Derived | margin definitions only |
| Separability; same-aggregate exhibits | Derived | concrete margin states |
| No aggregate/threshold/single-leg certificate | Derived | same-aggregate and margin-`1` exhibits |
| Weakest-leg certificate; unbounded aggregate despite failure | Derived | |
| Simultaneous failure not a single entry | Derived | `doubleFailState` |

## Built on / not claimed

Built on Stage 1275 (`ViabilityForever`), Stage 1156
(`ComputeProjectViabilityPath`), Stage 1033 (`ReserveExit`)
through Stage 1039 (`BoundaryAtlas`), Stage 1032
(`FundingProvider`), Stage 1192 (`StochasticComputeSolvency`),
Stage 1262 (`ConcentrationBounds`), Stage 1285
(`IssuanceFloorFixedPoint`), Stage B2 (`EscFinancedProject`),
Stage 1267 (`AmendmentCycles`). Cited statements are used as
proved there, not re-derived. No draft module is imported.

Not claimed: that the atlas is exhaustive — modes outside the
nine entries, joint modes beyond the one simultaneous-failure
NEGATIVE, and boundaries stated only in stage notes are not
catalogued, and no completeness theorem is stated or implied.
That the four legs are the only possible classification, or a
mode's leg assignment is forced. That margins of a real or
canonical economy take any stated value. Any empirical claim.

## Gaps and CI risks

Gaps: PARTIAL as above — canonical-economy keying of the
margins pending Stage 1317 integration; catalogue not
exhaustive and not a census of the 236 NEGATIVE notes; joint
failure modes uncatalogued beyond the one NEGATIVE; no
dynamics on margins (how a failing leg moves the others is in
the cited stages, not in the frame).

CI risk: stage is integrated, integrated in v2.32, not compiled
locally; no local oleans, so the integration build and axiom
harvest are the integrated library build check -- stated honestly, no
compiler verification is claimed. Main risks: the quantified
restatements matching their sources exactly (instance and
section-implicit binders in `cited_recognition_shortfall`,
`PathwiseSolvent (S := Fin 2)` in `cited_stochastic_solvency`,
transitive names `CostlyVerification.dpay`,
`DynamicOwnershipVoteCaps.CapHolds`/`cappedWeights`,
`CaptureConcentration.herf`, `ConstrainedShares.stepK`,
`VotedOwnership.above`/`below`/`Simplex`/`votedRule`,
`FormationLedgerCore.bufferNeeded`, `RepeatedShocks.d`,
`ComputeFirmBudgetPath.Budget` projections `reserve`/`cash`/
`Solvent`); `simp_all` closing the `other ≠ leg` cases in
`leg_separability`; `norm_num` unfolding `margin` matches and
structure projections in the exhibits; definitional `show`
steps for anonymous-constructor margins; `decide` on
`FailureMode` inequality; `#print axioms` on the two inductive
types.

## Priority 1 and 3 audit

`atlas_package_witness` now applies `atlas_package` at the good and physical failure states. The existing NEGATIVE results use the same four leg margin model.

Backfill recount (this round, note only): label remains **PARTIAL** in both the formal header and this note; no label upgrade. `atlas_package_witness` already applies `atlas_package` by name at concrete values, and 7 NEGATIVE declaration(s) are present in the same model, so no Lean addition was made. Declaration count is 57 with 57 qualified `#print axioms` lines (grep recount, comments excluded). Not compiled locally in this round; CI is the compile and axiom verdict.
