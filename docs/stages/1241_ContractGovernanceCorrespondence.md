# Stage 1241: ContractGovernanceCorrespondence: fixed rule determinate, rule choice discrete

**Status: PARTIAL.** Fixed/restricted rule by design. The
governance correspondence is finite-valued and closed in the
discrete topology, and the ESC legs are determinate under the
agreement map, but existence with endogenous rule choice inside
the horizon is open and, by the two NEGATIVEs, not obtainable by
convexification. Integrated in v2.31, compiled in the library; CI compiles the integrated library. Manifest, lakefile and axiom-log entries are in the integrated library.

## What is proved

Stages 1239/1240 build best-response correspondences for operators
and households. This stage is the third correspondence, and it is
where the existence argument stops. The join added here is the
agreement map: Stage 1230 made the constitution a state, but its
`auditBudget`, `attestK` and `voteCap` fields were bare numbers,
tied to nothing. `ruleAgreement` ties them to the Stage 1220 audit
market's financed budget, the Stage 1221 attestation regime's
quorum and the Stage 1231 cap parameter, and
`fixed_rule_esc_determinate` proves the constitution's numbers are
then exactly the gate parameters. `RuleSpace` is a constitution
paired with an access regime over the same holders (one type `ι`
for holders, contract parties and attesters: the identity
identification is supplied, uniqueness in the world not claimed).
`governanceBR` is the successor-rule correspondence from a
restricted menu: one decisive amendment (Stage 1230 `Amends`) or
one decisive access decision (Stage 1233 `AdmitsVote`). The menu
is supplied agenda power.

- `fixed_rule_esc_determinate`: under `ruleAgreement`, deterring
  every job at the least audit rates fits the constitution's audit
  budget exactly when the Stage 1220 threshold spend
  `unitCost * (∑ i, gain i) / penalty` does
  (`deterrence_budget_exact` at the agreed budget); joint
  attestation error at the constitution's quorum is at or above
  the common-mode floor and equals Stage 1221 `jointError` at the
  regime quorum (`attestation_floor`); the cap condition at the
  constitution's cap is Stage 1231 `CapHolds` at the agreed cap;
  admissible contracts (both parties subscribers in the access
  regime) trigger obligations only between subscribers, at the
  contract amount (`EscPrimitives.triggered_source`); ledger
  receipts are a determinate function of contracts, history and
  dispute record (Stage 1217 `ledgerReceipts`); a certified false
  job still funds exactly `price` in receipts (Stage B1
  `false_job_funds`: determinacy is settlement, not truth); and a
  contingent payment right with share in `[0, 1]` never exceeds
  realised settled receipts state by state (Stage 1222
  `contingent_never_defaults`).
- `governanceBR_finite_closed`: successor rules from a restricted
  menu form a finite set (subset of the menu images), nonempty
  exactly when some menu item has a decisive coalition, and closed
  in the discrete topology on rule space: stated as
  `IsClosed[⊥]`, topology named, so it is not mistaken for the
  Euclidean closed-graph property Stages 1239/1240 prove. Every
  decisive coalition contains a minimal winning one (Stage 1229
  `minimal_winning_exists`); blocking is the Stage 1229 weight
  characterisation; a blocking minority at the amendment quota
  vetoes entrenched amendment by its complement (Stage 1230
  `entrenchment_binds`). None of this gives a fixed-point property
  across the governance margin.
- `contract_lifecycle_join`: the two amendment notions joined.
  Both-party consent carries a contract amendment in the
  `ContractLifecycle.Step` form; a terms change under any step
  forces payee consent (`terms_change_consent`) and version
  monotonicity (`step_version`); a coalition decisive at the
  constitution's quota containing both parties carries the same
  step under governance consent (consent or decisive-coalition
  membership) even if neither party consents; and if the payee
  does not consent, a terms change under governance consent is
  exactly accounted for by a decisive coalition containing the
  payee. The override is governance power over contracts, with
  its incidence named. Constitutional amendment is decisiveness at
  the applicable quota (Stage 1230 `amendment_validity`).
- `restricted_rule_regressions`: an empty menu reaches no
  successor rule (the supplied-rule form Wave 8 assembled); a zero
  audit budget recovers the Stage 1220 `underfunded_audit_theatre`
  boundary inside the correspondence: some job cheats with
  positive, scalable profit; equal saving weights recover the
  frozen voted rule (Stage 1227 `frozen_regressions`); crossing
  one half on the retaken-vote path makes the voted rule pro rata
  from then on (Stage 1228 `eventual_rule_capture`); and replay
  determinacy does not certify truth (Stage 1224 `replay_not_truth`
  exhibit: an admitted done-event pays exactly `price`).

## NEGATIVEs

- `no_fake_convexity`: constitutions with quotas `1 / 3` and
  `2 / 3` at weights `![2, 2, 3]` have a midpoint constitution
  (fieldwise average, quota `1 / 2`) whose decisive-coalition
  family differs from either endpoint's: `{2}` (weight 3 of 7)
  decides at quota `1 / 3` and not at `1 / 2`; `{0, 1}` (weight 4)
  decides at `1 / 2` and not at `2 / 3`. When both endpoints are
  the reachable successors of a restricted menu, both endpoint
  rules are in `governanceBR` and the midpoint rule is not:
  amendment successors have quota `1 / 3` or `2 / 3`, access
  successors increment the access version. Averaging rules
  produces a rule with different governance content that the
  process cannot reach. Convex-valuedness fails; an existence
  proof that convexifies the rule space proves existence for a
  different institution. This is why Stage 1244 fixes the
  constitution within the horizon.
- `governance_not_continuous`: for every `ε > 0`, weights
  `![1/2 + ε/4, 1/2 - ε/4]` and `![1/2 - ε/4, 1/2 + ε/4]` are
  within `ε` coordinatewise, and coalition `{0}` amends at the
  first and not at the second, same constitution (quota `1 / 2`)
  and same unentrenched amendment. Rule choice has no continuous
  selection in weights; arbitrarily small share movements flip
  constitutional outcomes: the Stage 1228 flip stated as a
  correspondence failure.

## Supplied vs derived

Supplied: the rule menu (agenda power), quotas, the identity
identification `ι` for holders/parties/attesters, the book and
history, gate parameters. Derived: the agreement map's
consequences, finiteness and discrete closedness of the successor
correspondence, the lifecycle join, the non-convexity and
discontinuity exhibits.

## Design corrections / adaptations

- The design's `RuleSpace := Constitution × AccessRegime P` with
  weights over `ι` needs the identity identification before
  `AdmitsVote` can take the same weights; implemented with one
  type `ι` throughout, identification named as supplied in the
  module doc. `admissibleContracts` ties contract parties to the
  subscriber set; the attestation-quorum tie is carried by
  `ruleAgreement` (`attestK = reg.k`) rather than inside
  admissibility.
- `governanceBR` takes the restricted menu explicitly (amendments
  and access changes as finite sets), which is what makes
  finiteness a theorem rather than a hope; the design's
  "finitely many decisive coalitions / amendment targets in the
  restricted menu" is exactly this.
- `no_fake_convexity` is stated with `midpointConstitution`
  (fieldwise averaging) since rule space carries no module
  structure to state `Convex ℝ` against; the exhibit shows the
  midpoint's decisive family differs from both endpoints' and the
  midpoint rule is unreachable in the menu. Decisiveness at a
  single quota is monotone in the quota, so "midpoint admits a
  coalition neither endpoint admits" is impossible for quota
  averaging alone; the two-coalition form proved here is the
  correct content.
- `governance_not_continuous` is the flip form; "no continuous
  selection" is stated in prose, since a selection theorem would
  need a topology on weights that no integrated stage fixes.
- Design citations `admission_decision_form`, `exclusion_incidence`,
  `amendment_under_concentration` and `bribery_bound` are not
  restated as legs (their content is carried by `AdmitsVote`/
  `applyAccess`, the frozen/capture regressions and the
  attestation floor); Stage 1226's supplied-rule assembly is
  recovered as the empty-menu regression rather than transcribed.

## Risks

Integrated and compiled in the library. Main fix-forward spots:
`rcases`/`unfold` on `governanceBR` and `admissibleContracts`
membership (setOf unfolding); the `show` defeq steps reducing
`Amends` at the exhibited constitution/amendment to
`Decisive _ (1/2) {0}` and quota projections of anonymous
constructors in `no_fake_convexity`; `norm_num [weight]` singleton
and pair weight computations (pattern copied from Stage 1229
`blocking_minority_veto`); `simp [governanceBR]` closing the
empty-menu regression; transcription of the `false_job_funds`,
`frozen_regressions` and `eventual_rule_capture` legs (instance
binders, `VotedOwnership.Simplex`/`votedRule` transitive names);
`@isClosed_discrete _ ⊥ (@DiscreteTopology.mk _ ⊥ rfl) _`
term-mode discrete closedness (stub-compiled clean against
Mathlib alone); possible unused-import lint if any import resolves
only transitively (all 15 imports are used by qualified name).
Proofs are otherwise direct citations and elementary arithmetic;
no statement gaps known.

## Backfill witness/NEGATIVE (not compiled)

Check-first found NEGATIVEs but no concrete witness applying a
headline by name, so one pair was added, additions only:
`governanceBR_finite_closed_witness` applies
`governanceBR_finite_closed` at one holder of weight `1`,
constitution/access quotas `1 / 2` and empty menus (finite,
nonempty-iff-decisive-menu-item, discrete-closed);
`governanceBR_negative_weight_NEGATIVE` is the same one-holder
model dropping the named hypothesis `hw : ∀ i, 0 ≤ w i`
(weight `-1`, quota `1 / 2`: `∅` decisive, `Finset.univ` not,
so decisive monotonicity fails). Corrected count: 13
declarations (5 definitions/abbreviations, 8 theorems), 13
`#print axioms` lines. Status unchanged; no label upgrade.
These additions were not compiled in this round; the CI
verdict is still owed.
