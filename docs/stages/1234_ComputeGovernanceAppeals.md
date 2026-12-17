# Stage 1234: ComputeGovernanceAppeals: appeal the governance decision

**Status: PARTIAL.** Standing, bond and window incidence,
arbiter deterrence, finality accounting and appeal financing
are proved given supplied standing rule, bond, arbiter
selection, error model and window. Arbiter selection governance
is Stage 1236. The composition theorem cites Stage 1230 and Stage
1233 decision types. Integrated in v2.31, compiled in the library;
CI compiles the integrated library.

## What is proved

Stage 1219 appeals a recognition decision inside a supplied
rule. This stage appeals the governance decision itself: a
vote, an amendment, an admission or exclusion, a controller
action: adding standing, the arbiter as an actor with recusal,
appeal cost and financing, and finality of governance acts.
Governance without appeal is conversion power without
correction; appeal without finality is no governance at all.

- `GovernanceAppeal` / `Standing` / `CanAppeal`: appellant,
  arbiter, bond, window, rounds, each field on its own line.
  `CanAppeal` is the conjunction of the three gates —
  standing at the weight threshold, bond postable from liquid
  wealth, filing inside the window: none assumed silently.
  Recusal is the hypothesis `arbiter ∉ deciders`.
- `appeal_error_governance`: error decay exactly as Stage 1219
  `appeal_error_decay` (iterate form, antitone, vanishing
  below survival factor one, constant at one); finite optimal
  rounds under unbounded delay cost
  (`optimal_appeal_length`); constrained optimum inside any
  appeal window (`Finset.exists_min_image`); total cost =
  residual error loss + delay cost, incidence split
  `α`/`1 - α` between appellant and all holders with the
  total unchanged.
- `standing_threshold_incidence`: threshold excludes exactly
  holders below it; under harm antitone in weight, excluded
  harm ≥ included harm: the gate binds where incidence is
  largest. Bond above liquid wealth bars appeal at every
  filing date, with Stage 1211 `solvent_but_illiquid`
  alongside (solvent in value, illiquid at the date). Late
  filing bars appeal. Exhibit: weights `![3/5, 2/5]`, every
  threshold in `(2/5, 3/5]` gives the large holder standing
  and denies the small holder: self-protecting threshold.
- `arbiter_incentives_governance`: honest iff bribe ≤ audit ×
  stake (Stage 418 `honest_iff` via Stage 1220
  `auditor_incentives`); flat fee with no penalty corruptible
  (`flat_fee_corruptible`); contingent fee is a side payment
  (`contingent_fee_bias`); least deterring audit = bribe
  bound / stake (`minAudit_deters`/`minAudit_least`), falling
  in stake (`stake_audit_tradeoff`). No recusal: ruling is
  the decider's own. Recusal: arbiter differs from every
  decider.
- `finality_governance`: `DisputeFinality.paid_final` /
  `reverse_needs_open` quantified; Stage 1219
  `finality_bounds_correction` (settled ≤ final ≤ recognised,
  receivables maximal correctable); `DisputeAudit`
  conservation, paid-disputed-upheld, no-pay-while-disputed.
  Late filing barred. Interim dilution irreversible: share
  `w` under interim issuance `g > 0` falls to `w / (1 + g)`,
  loss exactly `w * g / (1 + g)`: reversal restores the
  rule, not the shares.
- `appeal_financing`: fee + Stage 1220 deterrence spend +
  delay buffer booked on the Stage 1149 maintenance line
  cuts closing cash one-for-one (`budget_identity`). Audit
  leg strictly positive, exact
  `unitCost * (∑ gain) / penalty`, least among deterring
  allocations, zero net gain at the boundary
  (`audit_not_self_financing`); Stage 1232
  `extraction_equilibrium` leg (controller benefit profitable
  exactly below required audit). Bonds cover the system only
  if their total reaches the cost; bond above liquid wealth
  bars appeal; bond above reversal gain deters filing
  exactly.
- `recognition_appeal_regression`: Stage 1219 recovered —
  one round multiplies error by the survival factor, zero
  rounds recover initial error, receipts telescope, priced
  form Stage 1143 `appeals_clear_errors` (via Stage 1219
  `regressions`). Zero threshold at non-negative weights is
  universal standing; zero bond at non-negative liquid wealth
  never bars on liquidity.
- `amendment_access_appeal_composition`: one coalition at one quota
  carries both decisions. Entrenched amendment decisiveness
  (Stage 1230 `Amends`) gives access decisiveness (Stage 1233
  `AdmitsVote`) when the access quota equals the amendment quota.
  Both versions increment by one. A blocking coalition vetoes both
  decisions for its complement. Bond and window gates still bar
  the appeal.
- `appeal_theatre` (NEGATIVE): weights `![3/5, 2/5]`,
  threshold `1/2`, small holder appellant, bond `1` against
  liquid `1/2`, large holder arbiter, window `5`, three
  rounds, error `1 → 1/8`. Procedure operates; affected
  holder cannot appeal at any filing date; arbiter takes any
  positive bribe at zero audit. Procedure without correction.
- `finality_locks_capture` (NEGATIVE): Stage 1228
  `eventual_rule_capture` quantified (crossing one half votes
  pro rata forever, concentrates to one); late filing barred
  at re-equalised weights `![1/2, 1/2]` where both holders
  have standing and the bond is postable; general late-filing
  bar at every profile. Finality protects captured
  constitutions exactly as legitimate ones.

## Design corrections / adaptations

1. Stages 1230 (`Constitution`/`Amends`) and 1233
   (`AccessRegime`/`AdmitsVote`) are imported. The composition
   theorem binds them at one shared quota. Other theorems still
   take the decision under appeal as a supplied value. The Stage
   1233 `exclusion_incidence` binding remains OPEN.
2. "Reversal probability zero for the affected class"
   (`appeal_theatre`) is formalised as `¬ CanAppeal` at every
   filing date plus arbiter corruptibility at zero audit —
   no probability space over rulings is invented.
3. Interim irreversible effects are stated as exact dilution
   arithmetic (`w / (1 + g)`, loss `w * g / (1 + g)`) rather
   than through a share-register type; the register join is
   Stage 1148/1227 territory.
4. `CanAppeal` named as a definition (11 declarations total:
   1 structure, 2 definitions, 8 theorems).

## Citations verified

By grep in `formal/`: `DynamicComputeRecognitionAppeals`
(Stage 1219: `AppealProcess`, `residualError`,
`totalAppealCost`, `appeal_error_decay`,
`optimal_appeal_length`, `finality_bounds_correction`,
`regressions`); `ArbiterIncentives` (Stage 418: `honest`,
`wrong`, `contingentHonest`, `contingentWrong`, `minAudit`,
`flat_fee_corruptible`, `stake_audit_tradeoff`, and
`honest_iff`/`contingent_fee_bias`/`minAudit_deters`/
`minAudit_least` via Stage 1220 `auditor_incentives`);
`DisputeFinality` (`St`, `Step`, `Reach`, `paid_final`,
`reverse_needs_open`); `DisputeAudit` (`State`, `Status`,
`paidAmt`, `initial`, `Reachable`, `conservation`,
`paid_disputed_upheld`, `no_pay_while_disputed`);
`ComputeAuditBudgetEquilibrium` (Stage 1220: `AuditMarket`,
`requiredAudit`, `auditSpend`, `auditor_incentives`,
`audit_not_self_financing`); `ComputeFirmBudgetPath` (Stage
1149: `Budget`, `budget_identity`, section-implicit `b`
supplied by name); `ComputeLiquidityCapitalCallEquilibrium`
(Stage 1211: `solvent_but_illiquid`);
`UnequalPatienceComputeVoting` (Stage 1228: `PatienceVote`,
`toRepeated`, `eventual_rule_capture`);
`ComputeControllerPrivateBenefits` (Stage 1232: `Controller`,
`extraction_equilibrium`). Named arguments supplied on
section-implicit citations (`budget_identity` `b`,
`audit_not_self_financing` `ι`).

## Risks

Integrated and compiled in the library. Main fix-forward
spots: `norm_num [Standing]` evaluating `![3/5, 2/5]` /
`![1/2, 1/2]` entries and the `simp only [Standing,
Matrix.cons_val_one, Matrix.head_cons]` threshold exhibit;
anonymous-constructor projection reduction in `appeal_theatre`
/ `finality_locks_capture` (`hcan.1` standing leg, `change
filed ≤ 5 at hwin`); transcription of the quantified
`solvent_but_illiquid`, `finality_bounds_correction` and
`eventual_rule_capture` conclusions (instance binders,
`Tendsto`/`𝓝` forms); `field_simp; ring` closing the dilution
identity; transitive name resolution
(`ComputeEventRevenueLedger`, `EventEconomy`,
`RecognisedReceipts`, `RiskAdjustedComputeEquityValuation`,
`RepeatedComputeIssuanceVoting`, `VotedOwnership`: all
reachable via direct imports, standard in this repo);
possible unused-import lint if any of the 9 imports resolves
only transitively (all used by name). Proofs are otherwise
direct citations, `linarith`, and elementary arithmetic; no
statement gaps known. Manifest/lakefile/axiom-log entries
follow CI confirmation.
