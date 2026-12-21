# Stage 1339: GovernanceProductionFeedback

**Status: PARTIAL.**

Closure Milestone 5 (1337–1341), paper track P1 consumer.
Base: 1253 feedback, 1268 access, 1270 governed economy with
`GovernedCompatibility` supplied. Gap closed in part: compatibility
is derived from local one-step feedback closure plus prescribed
shares; the remaining supplied content is localised and named, with
obstructions showing it cannot be derived from the menu alone.

## Results

- `FeedbackClosure`: one-step condition — from any good state
  carrying prescribed shares, a derived step (`DerivedRegime`,
  `Step'`) lands back in the good set with constitution/access
  exactly the Stage 1266 `govSuccessor` and next prescribed shares.
  Form of Stage 1256 `GoodStates`, strengthened to the governance
  successor.
- `realisedGame_eq_of_shares`: production generating exactly
  `game.shares` makes the realised game the supplied game; the
  apparent fixed point in compatibility is resolved by share
  prescription.
- `compatibility_of_feedback_closure` (principal): closure +
  good set inside `InvariantStates` + initial shares derive
  Stage 1270 `GovernedCompatibility`, path built by recursion.
- `governed_equilibrium_of_feedback_closure`,
  `feedback_identification`: governed equilibrium, subgame
  perfection, value-sum at realised shares; spending equation
  `θ * expenditure = γ * output` at positive output, unit-cost
  price, viability floors along the governed path.
- `compatibility_necessary_conditions`: any compatible path, every
  date — successor constitution status quo or decisive amendment,
  successor access status quo or `AdmitsVote` application, shares
  by `ConstrainedShares.stepK`, issuance rule `par.lam` or ballot
  at `par.lo`.
- `step_constitution_version`, `step_access_version`: changed
  constitution/access lands at version exactly current + 1.
- `successor_production_channels`: successor in menu, `GovRanges`
  transport, `lamUsed` at successor is its `lo` or 1 in [0,1],
  `gateParams` are successor fields.
- `issuance_identification`: `lamUsed c x = votedRule par.lo x x`
  iff-side conditions `c.lo = par.lo`, cap ≥ 1, simplex shares.
- `constitution_successor_bridge`: zero discount + rule weights =
  capped weights + rule quota = amendment quota ⇒ backward-induction
  successor constitution = Stage 1253 `ruleSuccessor` constitution.
- `access_successor_bridge`, `closed_access_persists`: rule weights
  = Stage 1268 `gatedWeights` + rule quota = regime quota ⇒ governed
  access successor = preference-based `accessSuccessor`; closed
  regime persists against incumbents (1268 `closed_no_reopening`).
- Witnesses: `feedback_closure_witness` (1256 stationary economy,
  singleton menu, agenda outside menu — degenerate, labelled;
  compatibility derived by principal theorem);
  `governed_feedback_witness` (1270 witness, challenger adopted,
  governance moves, median NEGATIVE attached).

## Supplied vs derived

| Object | Status |
|---|---|
| Menu, agenda, voting rule, payoff channels, discount (inside `GovernanceGame`) | Supplied (1253/1266) |
| Prescribed share path `game.shares` | Supplied; production generating it is part of closure |
| `FeedbackClosure` (one-step realisation of governance successor) | Supplied — the localised remainder; not derivable from menu alone (version obstruction, median refusal) |
| Good set inside invariant domain, initial state/shares | Supplied hypotheses |
| `GovernedCompatibility` (whole path) | **Derived** from closure + share prescription |
| Governed equilibrium, subgame perfection, value-sum | Derived (via 1270 principal) |
| Production identification (spending/output/price/floors) | Derived (via 1270 identification) |
| Necessary step constraints on compatible paths | Derived |
| Version arithmetic / mismatch obstruction | Derived |
| 1253 constitution-successor = 1266 successor | Derived under discount/weight/quota identifications (hypotheses) |
| 1268 access successor = 1266 access successor; closure persistence | Derived under gated-weight/quota identification (hypothesis) |
| `lamUsed c x` = production ballot | Derived under `c.lo = par.lo`, cap ≥ 1 (hypotheses) |
| Agenda legitimacy, identity behind weights, channel correctness | Open / not claimed |

## NEGATIVE

- `negative_version_mismatch_blocks`: successor constitution with
  version neither current nor current + 1 is unreachable by any
  derived step; menu-only derivation of compatibility is false.
- `negative_constant_governance`: every compatible path at the 1270
  witness menu adopts the challenger at date 1; median coalition
  (1253 `median_blocks_clearing`) refuses every distribution in
  [3/4, 1].
- `access_preference_blind_negative`: 1253 access successor adopts
  without strict preference where 1268 successor keeps status quo;
  preference-blind form superseded in the loop.

## Open gap

Prove `FeedbackClosure` from parameters/menu in non-degenerate
cases (successor adequacy at the governance target, share-step
hitting prescribed shares, regime persistence after amendment);
remove the identification hypotheses by aligning landed definitions
(constitution `lo`/cap vs `par.lo`, rule weights vs capped/gated
weights, discount in continuation payoff vs 1253 channel payoff);
infinite-horizon and stochastic feedback (1341).

## Not claimed

Closure for arbitrary menus/agendas/parameters; prescribed shares
generated without closure; governance equilibrium implying clearing
against median refusal; uniqueness; welfare optimality; any real
economy number.

## Built on

1253 `GovernanceMenu`, `amendmentPayoff`, `ruleSuccessor`, `lamUsed`,
`gateParams`, `menu_successor_valid`, `median_blocks_clearing`,
`access_gates_activity`; 1268 `gatedWeights`, `accessSuccessor`,
`ClosedRegime`, `closed_no_reopening`, `preference_blind_superseded`,
`access_closure_absorbing`; 1270 `realisedGame`,
`GovernedCompatibility`, `GovernedEquilibrium`,
`governed_equilibrium_exists`, `governed_identification`,
`govSuccessor_witness`, `governed_clearing_can_fail`,
`governed_witness`; 1266 `GovernanceGame`, `govSuccessor`,
`adoptStep`, `continuationPayoff`, `AccessBeats`,
`adoption_iff_beats_continuation`, `successor_in_menu`; 1256 `Step'`,
`GoodStates`, `equilibrium_witness`; 1255 `DerivedRegime`,
`DerivedSelection`, `outputAt`, `expenditureAt`; 1254
`InvariantStates`, `DomainBounds`.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `governed_equilibrium_of_feedback_closure_witness` applies the headline at the concrete feedback closure.

NEGATIVE. `negative_version_mismatch_blocks`, `access_preference_blind_negative`, and `negative_constant_governance` are the negatives.

OPEN remainder. Feedback closure remains a hypothesis in the general theorem.

Backfill recheck (2026-12-21): no `Witness1339` module; the pair is
already in `formal/GovernanceProductionFeedback.lean`
(774 lines, 22 declarations, 22 qualified `#print axioms`).
`governed_equilibrium_of_feedback_closure_witness` applies
`governed_equilibrium_of_feedback_closure` by name at the concrete
stationary `Fin 1` economy, singleton game and good set `{s0}` with
derived `FeedbackClosure`; principal NEGATIVE
`negative_version_mismatch_blocks` drops the successor-version
condition — a successor constitution with version neither current
nor current `+ 1` is unreachable by any derived step, so menu-only
derivation without closure is false. Three NEGATIVEs and three
witnesses (`feedback_closure_witness`,
`governed_feedback_witness`,
`governed_equilibrium_of_feedback_closure_witness`) in total.
Label remains PARTIAL, not upgraded. This recheck was note-only and
not compiled locally; no compile verdict is claimed for this round.
