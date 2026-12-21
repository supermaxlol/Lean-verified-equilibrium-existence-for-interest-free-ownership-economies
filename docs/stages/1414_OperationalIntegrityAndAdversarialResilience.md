# Stage 1414: Operational integrity and adversarial resilience

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 20
(1412–1416), Stage 1414: evaluate fraud, identity, cyber risk,
evidence manipulation, auditing and operational failures.
Landed base: recognition needs stated quorum of authorised yes
reports, quorum recognises whether or not event happened, late
reports inadmissible, fewer dishonest than quorum ⇒ recognised
event happened (`EvidenceAdmission.admits_quorum`,
`false_recognised`, `late_rejected`, `honest_quorum_true`,
1062); independent all-wrong product probability, common-shock
error floor (`CorrelatedAttesters.independent_all_wrong`,
`common_error_floor`, 1055); least-cost deterrence budget
condition, short budget leaves claim under-checked
(`OptimalAudit.deter_all_iff`, `budget_short`, 1053);
exaggeration gains at most exaggerated amount, truthful filing
optimal under stated conditions (`HonestClaims.exaggerate_le`,
`truthful`, 513) -- grep-verified in `formal/`. stage integrated in v2.32
only; integrated in v2.32. Neighbours
1410–1413, 1415–1416 prose-cited only, not imported. **No
system in hand and none claimed; operational integrity, fraud
resistance, identity assurance, cyber security and Shariah
compliance are not validated by Lean** — they need independent
real-world security/operational validation of an identified
system. Parameters/outcomes are supplied numbers for one
stated operation under one stated adversarial load.

## Model

One operation, one adversarial load. Attesters/quorum/
dishonest, audit budget/cost per check/claims/checked, fraud
gain/penalty/detection rate, identity attempts/false accepts/
false rejects, evidence/verified/manipulated items, downtime/
total hours, recovery/window, backup/compromised copies, loss
exposure/reserve cover/incident loss, monitoring cost/
prevented loss. No authentication, audit, attack or recovery
in this layer; positive quorum margin ≠ attesters honest or
independent; expected penalty above gain ≠ fraud will not
occur; surviving copies ≠ backups restorable.

## Results

- `quorum_and_dishonest_margin`: margin = quorum − dishonest,
  positive iff dishonest < quorum, zero iff equal; honest =
  attesters − dishonest.
- `audit_coverage_and_budget`: unchecked = claims − checked;
  surplus = budget − checked × cost/check, ≥ 0 iff checking
  fits budget.
- `deterrence_expected_penalty`: expected = rate × penalty;
  gap = expected − gain, sign/zero forms; break-even detection
  = gain/penalty (`div_mul_cancel₀`, `div_lt_iff₀`).
- `identity_false_accept_reject`: false accept/reject rates,
  each < 1 iff count < positive attempts (`div_lt_one`);
  correct = attempts − both errors; rate difference
  (`sub_div`).
- `evidence_verification_and_manipulation`: unverified =
  items − verified; verified ratio form; manipulated share.
- `availability_downtime_recovery`: uptime = (total −
  downtime)/total, < 1 at positive downtime/total; recovery
  remaining sign forms.
- `backup_redundancy_and_compromise`: surviving = copies −
  compromised, positive iff compromised < copies, zero iff
  equal.
- `loss_exposure_and_reserve_cover`: uncovered = exposure −
  reserve, sign/zero forms; reserve after incident sign form;
  cover ratio form.
- `monitoring_cost_and_prevented_loss`: net benefit =
  prevented − monitoring, sign/zero forms; cost per claim.
- `integrity_criteria`: stated criteria iff quorum/audit/
  deterrence/backup/incident differences ≥ 0; negative
  margin/gap/surviving rules criteria out.
- `joint_operational_integrity`: margin/budget/deterrence/
  backup/incident conditions ⇒ margins/gaps positive,
  surpluses ≥ 0, unchecked/uncovered forms.
- `scale_and_units_operational`: common scaling leaves
  dishonest/quorum ratio unchanged (`mul_div_mul_left`);
  scaling prevented/monitoring scales net benefit; per-unit ×
  base returns amount.
- `operational_integrity_and_adversarial_resilience`
  (headline): under stated conditions — quorum margin +
  deterrence gap positive, audit + reserve surpluses ≥ 0,
  surviving copies positive, unchecked/uncovered/net forms.

## NEGATIVE

- `dishonest_quorum_NEGATIVE`: quorum 5, dishonest 5 ⇒ margin
  0; dishonest 6 ⇒ −1. Met quorum ≠ honest quorum.
- `audit_budget_short_NEGATIVE`: 40 claims × cost 10 = 400 vs
  budget 100 ⇒ surplus −300; 30 unchecked at 10 checked.
  Stated audit plan ≠ coverage of every claim.
- `deterrence_fails_NEGATIVE`: gain 200, rate 1/5, penalty 500
  ⇒ expected 100, gap −100. Stated penalty ≠ deterrence at low
  detection rate.
- `all_backups_compromised_NEGATIVE`: copies 3, compromised 3
  ⇒ surviving 0; downtime = total hours ⇒ uptime 0. Redundancy
  ≠ survival under common compromise.

## Witness (concrete)

Attesters 9, quorum 5, dishonest 2, budget 400, cost/check
10, claims 40, checked 30, gain 200, penalty 500, detection
3/5, attempts 100, false accepts 2, false rejects 3, evidence
80, verified 76, manipulated 4, downtime 6, total 720,
recovery 4, window 12, copies 3, compromised 1, exposure
1000, reserve 700, incident 250, monitoring 60, prevented
400. Margin 3, honest 7, unchecked 10, audit surplus 100,
expected 300, gap 100, correct 95, unverified 4, uptime
119/120, recovery remaining 8, surviving 2, uncovered 300,
reserve after incident 450, net benefit 340. 22 conjuncts.
Note reserve covers incident but not full exposure: trade-off
stated, not hidden.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Attesters, quorum, dishonest | Margin, honest count |
| Audit budget, cost/check, claims, checked | Unchecked, check cost, surplus |
| Fraud gain, penalty, detection rate | Expected penalty, gap, break-even |
| Attempts, false accepts/rejects | Error rates, correct decisions |
| Evidence, verified, manipulated | Unverified, verified/manipulated shares |
| Downtime, total, recovery, window | Uptime share, recovery remaining |
| Backup/compromised copies | Surviving copies |
| Exposure, reserve, incident loss | Uncovered, reserve after incident |
| Monitoring cost, prevented loss | Net benefit, cost per claim |

No system supplied or claimed; supplied = parameters and
outcomes an operational assessment would report for an
identified system.

## Built on / not claimed / honest gaps

Built on `EvidenceAdmission` (1062), `CorrelatedAttesters`
(1055), `OptimalAudit` (1053), `HonestClaims` (513), cited as
proved there. Not claimed / gaps: **operational integrity,
fraud resistance, identity assurance, cyber security, evidence
authenticity, audit effectiveness, recovery capability, Shariah
compliance — none validated here, none certifiable by Lean;
independent real-world security/operational validation
required**; supplied numbers ≠ any real system/attester set/
audit/incident/attacker; legal enforceability (1413); pilots
(1415); release (1416); constitutional comparison (1412);
matched comparison (1410); out-of-sample validation (1411);
authentication/key management/cryptography as implemented;
attacker adaptation; causal attribution; join to landed GE;
no real numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
compile verdict (attempted Mathlib-only stripped copy, killed
under CPU starvation before verdict) — first full check is
integration build + axiom harvest. Main risks:
`EvidenceAdmission.honest_quorum_true` implicit
`{happened}`/`[Decidable happened]`/`[DecidablePred honest]`
and landed `auth.filter fun a => ¬ honest a` form transcribed
exactly (one `fun`, no lambda symbol);
`EscPrimitives.Event` qualification, `e.time` projection;
`CorrelatedAttesters.common_error_floor` implicit
`{shock}`/`{wrong}` with `∑ ω ∈ shock, μ ω` notation;
`OptimalAudit` implicit `{ι}`/`{F c B}` sum forms;
`HonestClaims.exaggerate_le`/`truthful` implicit real binders
and `res`/`value` qualification; `div_lt_iff₀`/`ring_nf` on
uptime forms; tuple indices in joint/headline projections;
import weight of `EvidenceAdmission`/`HonestClaims`. Audit:
1039 lines, 33 declarations, 33 qualified `#print axioms` in
declaration order, fields one per line, clean token audit (no
sorry/admit as words — `admits_quorum` is the landed name, no
lambda, no tool mentions).

## Headline witness fix

- `headline_witness`: the concrete witness record satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
- Changed: all four NEGATIVEs. Old arithmetic legs. New same record forms. One named criterion fails in each. The matching conclusion leg fails.
- Not compiled in this round: no local compile verdict; CI is the verdict.
Composition OPEN: `cited_operational_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.
