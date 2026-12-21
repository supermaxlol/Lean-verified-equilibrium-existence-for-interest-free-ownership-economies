# Stage 1226: ESCDerivedComputeFinanceEquilibrium: restricted ESC-derived finance equilibrium


Status: **PARTIAL**. Accounting assembly over supplied numbers and assumed identity. Equilibrium derivation is not proved.
**Status: PARTIAL.** The assembly, accounting, cost share, acceptance
legs and worked example are proved for supplied rules, prices,
parameters and incidence assignments; existence is restricted-form
assembly under the stage clearing conditions, with no new fixed-point
argument. Integrated in v2.31, compiled in the library; CI compiles the integrated library. Wave 8
(ESC events to financeable cash flows) closes here; no release gate
follows this stage: the next gate is v2.35 after Stage 1236, with
manifest/axiom-log sync at the wave boundary so that gate does not
carry two waves of backlog.

## What is proved

Stages 1217–1225 priced and gated the conversion layer: dated ledger
(1217), evidence quality (1218), appeals (1219), audit budget (1220),
attestation floor (1221), contingent rights (1222), escrow/reserve/
waterfall (1223), replayable settlement (1224), financeability
haircut (1225). This stage assembles them: given supplied rules
(quorum, window, appeal rule, gate list, priority), chosen evidence
quality and audit budget, an attestation regime, escrow terms and
state prices, recognised work settles into receipts that fund
replacement and distribution. The bundle `EscFinanceEquilibrium`
carries quality, audit budget, subscriptions, primary proceeds,
buffer, settled receipts, operating cost, replacement, distribution
and the four institutional cost components, each field on its own
line with its own type. `IsEscEquilibrium` is the conjunction of the
clearing conditions: quality in range, audit budget non-negative,
proceeds inside subscriptions, buffer split into delay and
attestation parts, the aggregate funding identity (operating cost,
replacement, distribution and institutional cost exhaust settled
receipts plus primary proceeds), replacement inside settled
receipts, distribution non-negative. Recognised claims, secondary
trade and right prices never appear on the funding side.

- `esc_equilibrium_exists_restricted`: under the stage conditions —
  optimal evidence quality exists (Stage 1218
  `optimal_quality_exists`, net-value form), the deterrence budget is
  financed (Stage 1220 `deterrence_budget_exact`), the subscription
  clearing range is nonempty (Stage 1207
  `subscription_clearing_exists`), subscriber cash clears the issue
  at the no-arbitrage price (Stage 1208 `issue_clears_at_pstar`),
  financeability at the bridge test (Stage 1225
  `claims_financeable_iff`), escrow released with free cash zero at
  date zero and reserve seeded (Stage 1223 `release_join_identity`)
 : an equilibrium bundle exists at exactly those stage values:
  quality at the Stage 1218 optimum, audit budget at the deterrence
  spend inside the financed budget, subscriptions, proceeds and
  buffer at their stage values, construction plus reserve plus
  buffer inside subscriptions, and the funding identity holding.
  Constructive assembly; hypotheses are exactly the stage conditions.
- `equilibrium_accounting`: uses exhaust settled receipts plus
  primary proceeds exactly; distribution is the residual after
  operating cost, replacement and institutional cost, so replacement
  is funded before distribution in the identity; proceeds do not
  exceed subscriptions; the buffer splits into delay and attestation
  parts; distributions come only from free cash after the buffer
  with owner shares exhausting them (Stage B3
  `distributions_only_free`); contingent rights exhaust receipt value
  at state prices (Stage 1210 `value_state_price`); replacement
  holds the compute stock exactly when investment meets the required
  rate (Stage 1209 `replacement_funded_at_clearing`).
- `institutional_cost_share`: total conversion cost is evidence plus
  audit plus delay buffer plus attestation buffer, each component
  bounded by the total at non-negative other components; its share
  of settled receipts is derived, weakly increasing in cost at fixed
  receipts, below one when cost is below receipts, and zero at zero
  friction. The zero-friction boundary is Stage B3
  `esc_project_milestone` for one project: dated solvency, stock
  held at replacement, construction plus reserve plus buffer inside
  subscriptions. The share is the price of conversion made explicit;
  who bears it is the supplied incidence assignment, a decomposition
  of the proved total, restated not derived.
- `acceptance_tests_wave8`: the wave's headline legs in quantified
  form: ledger telescope (1217 `ledger_telescope`), optimal quality
  (1218), appeal decay and finality (1219 `appeal_error_decay`,
  `finality_bounds_correction`), deterrence budget exact (1220),
  attestation floor and bribery bound (1221 `attestation_floor`,
  `bribery_bound`), contingent rights default-free (1222
  `contingent_never_defaults`), escrow release join (1223
  `release_join_identity`), replay determinism and retry idempotence
  (1224 `replay_deterministic`, `retry_idempotent`), financeability
  haircut (1225 `claims_financeable_iff`): with regressions: one
  project recovers Stage B3 `esc_project_milestone`, zero initial
  appeal error stays zero, zero common-mode correlation recovers
  vanishing joint error, and one book recovers Stage B2
  `financeable_from_activity`.
- `worked_example_esc_finance`: explicit parameters continuing the
  Stage B1–B3 lineage. Quality `3 / 4`; audit spend at the deterrence
  threshold exactly `1` (one job class, gain `2`, penalty `2`, unit
  cost `1`); one appeal round takes residual error from `1 / 2` to
  `1 / 4`; two contracts of `5` and `3` settle `8` at date one, and
  the `5` contract is a certified false job: admitted by an on-time
  quorum and paid into receipts at exactly `5` (Stage B1
  `false_job_funds` at price `5`), priced in the example rather than
  assumed away; subscriptions `10` finance construction `5`, reserve
  `3` and haircut `2` on settled flows `[-2, 2]` (Stage 1225 test);
  escrow at price `2`, cap `5`, construction `6`, reserve `3`
  releases with builder paid `6`, operating cash `4` and escrow
  empty (Stage 1223 `many_buyer_regression`); the bundle has settled
  receipts `16`, proceeds `4`, operating cost `6`, replacement `4`,
  distribution `6`, institutional cost `4` (evidence, audit, delay
  and attestation `1` each), buffer `2` split evenly, and cost share
  exactly `1 / 4`.
- `boundaries_wave8` (NEGATIVE, bundled): ledger not cash (1217
  `ledger_not_cash`), duplicate events double count (1217
  `duplicate_event_double_counts`), quality not truth (1218
  `quality_not_truth`), perfect evidence not free (1218
  `perfect_evidence_not_free`), appeals delay funding (1219
  `appeals_delay_funding`), late truth unpaid (1219
  `late_truth_unpaid`), underfunded audit theatre (1220
  `underfunded_audit_theatre`), audit not self-financing (1220
  `audit_not_self_financing`), more attesters not more safety (1221
  `more_attesters_not_more_safety`), quorum not truth (1221
  `quorum_not_truth`), contingent right not cash (1222
  `contingent_right_not_cash`), fixed right reintroduces default
  (1222 `fixed_right_reintroduces_default`), escrow not reserve
  (1223 `escrow_not_reserve`), gates are vetoes (1223
  `gates_are_vetoes`), replay not truth (1224 `replay_not_truth`),
  consistency not liveness (1224 `consistency_not_liveness`),
  recognised not financeable (1225 `recognised_not_financeable`),
  haircut cannot be waived (1225 `haircut_cannot_be_waived`).
  Retained opens: governance of the recognition, audit and appeal
  rules themselves (Wave 9), general equilibrium existence with
  production (Stage 1244), metering truth, almost-sure ruin. No
  complete-ESC-economy claim.
- `headline_witness` (backfill witness, not compiled in this round,
  no CI verdict in evidence): `equilibrium_accounting` applied by
  name at `witnessEsc` (receipts `20`, proceeds `4`, operating `8`,
  replacement `5`, distribution `5`, institutional cost `6`);
  equilibrium, identity `8 + 5 + 5 + 6 = 20 + 4`, distribution
  residual, replacement inside receipts. This witnesses the
  accounting headline, not the restricted existence assembly.
- `he_drop_NEGATIVE` (backfill NEGATIVE, not compiled in this
  round, no CI verdict in evidence): same bundle with distribution
  `6`, dropping the named hypothesis `he`
  (`IsEscEquilibrium e`); not an equilibrium, identity fails.
  Second NEGATIVE theorem after `boundaries_wave8`. Label remains
  **PARTIAL**; manifest/axiom-log counts follow CI confirmation.

## Supplied, derived, not claimed

Supplied: rules (quorum, window, appeal rule, gate list, priority),
state prices, evidence and audit parameters, attestation regime,
escrow terms, subscription market, issue terms, settled flow
process, uses (operating cost, replacement, distribution) and the
incidence assignment of institutional cost. Derived: assembly
existence at stage values, the accounting identities and residual
distribution, the cost total, share and its signs, the acceptance
legs and regressions, the worked example arithmetic, and the bundled
boundaries. Not claimed: that the supplied rules are the right
rules, that the incidence assignment is fair, that conversion cost
can be driven to zero at positive receipts, governance of the rules
(Wave 9), general existence with production (Stage 1244), honesty of
the underlying metering: the worked example prices a false job
inside the equilibrium: or any number about a real economy.

## Design corrections and adaptations

- The design bundle's joint fields (`quality auditBudget : ℝ` and
  kin) are split into twelve fields, each on its own line with its
  own type (the joint-binder parse trap of Stages 1155/1188), and
  the bundle additionally carries settled receipts, operating cost,
  replacement, distribution and the four cost components, so the
  accounting identity and cost share are statements about the bundle
  rather than about external parameters. `IsEscEquilibrium` is the
  explicit conjunction of clearing conditions, not the design's
  placeholder.
- Existence hypotheses are the stage conditions in their integrated
  forms: Stage 1218 optimality in net-evidence-value form (the
  feasible-set and corner forms stay in Stage 1218), Stage 1220
  deterrence as the exact budget inequality, Stage 1207 clearing as
  the nonempty-range equivalence, Stage 1208 clearing at the
  no-arbitrage price, Stage 1225 financeability, Stage 1223 release
  join. The aggregate funding identity at supplied uses is a listed
  hypothesis, since no integrated stage derives the use split; deriving
  it is not claimed.
- Acceptance and boundary legs state each stage's headline form in
  quantified form: the legs the assembly consumes: rather than
  transcribing every conjunct of every cited theorem; full
  statements live in the cited modules. The Stage B3 milestone
  regression appears in both `institutional_cost_share` (zero-
  friction boundary) and the acceptance regressions, cited directly
  each time.
- Stage 1216 `MultiProjectComputePortfolioGE` is integrated since the
  design was written; it is not cited here, since the assembly's
  multi-project legs are Stages 1207–1209 as designed and nothing in
  this stage needs the joint form restated.
- The worked example's escrow leg is Stage 1223
  `many_buyer_regression` at concrete terms (one buyer class, price
  `2`, cap `5`), and its false job is Stage B1 `false_job_funds` at
  the concrete price-`5` book, so both are exact by unfolding rather
  than exhibited at supplied parameters.

## Imports and declaration count

Imports: `ComputeEventRevenueLedger`,
`EndogenousComputeEvidenceQuality`, `DynamicComputeRecognitionAppeals`,
`ComputeAuditBudgetEquilibrium`,
`ComputeCommonModeAttestationEquilibrium`,
`ContingentComputePaymentRights`, `ComputeEscrowReserveWaterfall`,
`ComputeSettlementReplayConsistency`,
`ComputeClaimsFinanceabilityBridge`, `EscReplacementAndDistribution`,
`EndogenousComputeSubscriptions`, `ComputeEquityIssueClearing`,
`ComputeInvestmentFundingClearing`, `RiskAdjustedComputeEquityValuation`,
`RecognisedReceipts`, `EscFinancedProject`, `ComputeFirmBudgetPath`,
`FormationLedgerCore`, `EscPrimitives`, `ComputeEventStateContracts`,
`RightsObligations`, `EventHistory`, `EvidenceMechanism`,
`EvidenceAdmission`, `EvidenceGate`, `CanonicalState`, `AtomicEscrow`,
`EscrowSnapshot`, `DisputeFinality`, `EventEconomy`, `ShockIncidence`,
`PrimaryEscrow`, `AdversarialEvidenceGE`, `ChallengeRound`,
`CoalitionChallenge`, `ComputeReplacementPolicy`, `NoArbitrageIssue`
— each used by name in the module. 14 declarations (1 structure, 5
definitions, 8 theorems) after the backfill pair; 10 before it
(1 structure, 3 definitions, 6 theorems), `#print axioms` on each. Manifest, lakefile
and axiom-log entries follow CI confirmation at the wave boundary.

## Risks

Integrated and compiled in the library. Main fix-forward spots:
anonymous-constructor projection reduction in the existence assembly
and worked-example bundle (the funding-identity `show` step and the
`rfl` field legs); `Set.Icc` membership used as the quality-range
conjunction; `simp` computing the two-contract settled stock
(`settledAt`/`payable`/`triggered` unfolding with `Finset` membership
decisions) and the concrete audit spend sum over `Fin 1`;
`norm_num [haircut, bufferNeeded]` on the concrete financeability
exhibit; the concrete escrow terms and budget anonymous constructors
in `many_buyer_regression` (field order and proof fields by
`norm_num`, unit-sum and injectivity legs); transcription of the
quantified acceptance and boundary legs against cited statements
(signatures verified by grep, named arguments supplied on
section-implicit citations: Stages 1217/1219 `P`/`K` and dispute
predicates, Stage 1220/1207 `ι`, Stage 1221 `A`/`Ω` and shock sets,
Stage 1222 `P`/`S`/`ι`, Stage 1223 `A`, Stage 1224 gate types,
Stages B2/B3 `b`/`lines` and milestone parameters); `Filter.Tendsto`
and `nhds` forms in the appeal and attestation legs;
`div_le_div_of_nonneg_right` and `div_lt_one` forms in the cost
share; possible unused-import lint if any import's names resolve only
transitively. Proofs are otherwise direct citations, `linarith`, and
elementary arithmetic; no statement gaps known.

Witness status: strict backfill pair added (`headline_witness` /
`he_drop_NEGATIVE`, not compiled in this round, no CI verdict in
evidence). The witness applies the accounting headline
`equilibrium_accounting` by name at a concrete bundle; the
restricted existence assembly is not re-instantiated, and the
worked accounting example remains a separate exhibit.
