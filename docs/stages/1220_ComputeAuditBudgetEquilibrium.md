# Stage 1220: ComputeAuditBudgetEquilibrium: the audit budget, allocated and financed

**Status: PARTIAL.** Gains, penalty, unit cost, budget and auditor
payment form are supplied; the exact deterrence budget, least-cost
allocation, short-budget incidence and financing identity are derived
given them. Endogenous gain from Stage 1217 prices, a per-job penalty
schedule, auditor market structure, and collectability of the slash
against reachable assets are named open. Integrated in v2.31, compiled in the library; CI
compiles the integrated library.

## What is proved

Stage 1143 priced deterrence for one false job and Stage 1053 priced
deterring every claim, but neither allocated an audit budget across
many jobs nor financed it. This stage joins allocation, auditor
incentives and financing. Recognition is not truth: even at the
deterrence boundary, jobs whose gain was understated when the gains
were supplied remain a false-recognition channel, named open.

- `deterrence_budget_exact`: deterring every job at the least per-job
  rates fits the financed budget iff
  `unitCost * (∑ i, gain i) / penalty ≤ budget` (Stage 1143
  `audit_budget_sum_form` / Stage 1053 `deter_all_iff`); per-job least
  deterring rate `gain i / penalty` (Stage 1051 `least_audit`), cost
  falling in the penalty (`least_audit_cost`, Stage 313 `need_anti`);
  stake–audit substitution at the exact rate `B / S` (Stage 418
  `stake_audit_tradeoff`).
- `short_budget_someone_cheats` (NEGATIVE): any allocation inside a
  short budget leaves some job below its deterring rate (Stage 1053
  `budget_short`), with positive false-job profit scalable without
  bound (Stage 1143 `underaudit_profits`); zero audit deters nothing
  (`no_audit_no_deterrence`); at zero penalty only certain audit
  deters (Stage 313 `need_zero_fine`).
- `audit_allocation_equilibrium`: the `requiredAudit` profile deters
  every job, spends exactly the deterrence budget, is least-cost among
  deterring allocations and the unique least-cost one at positive unit
  cost (proved directly from `least_audit` minimality, not cited).
  Randomised audit strictly dominates deterministic audit at equal
  deterrence where Stage 308 applies (`astar_ic`, `astar_lt_one`,
  `astar_le_det`, `cost_saving`).
- `auditor_incentives`: flat fee with zero penalty exposure is
  corruptible (`flat_fee_corruptible`); honesty iff bribe ≤ audit
  probability × slash (`honest_iff`); least audit of the auditor
  `minAudit B S` (`minAudit_deters`, `minAudit_least`); contingent fee
  biases exactly like a side payment of the fee
  (`contingent_fee_bias`). Payment form is supplied, with signed
  incidence.
- `audit_budget_financed`: booking the deterrence spend on the Stage
  1149 lines reduces closing cash one-for-one (`budget_identity`,
  spend added to the maintenance line); financed from subscriptions
  it is bounded by aggregate saving plus retained (Stage 1207
  `subscriptions_cannot_exceed_saving`): deterrence is bought out of
  the same saving that funds capacity. Stage 1059
  `financing_feasible` form and the Stage 821 `ic_of_strict` quality
  leg stated alongside: quality and audit substitute along the `s0`
  exchange rate (Stage 1218's margin).
- `regressions`: one job recovers the single-job budget identity and
  the ESC bridge deterrence legs (Stage B3
  `deterrence_condition_for_truth`, cited with its dated-book
  hypotheses); required audit → 0 as the penalty grows (Stage 313
  `need_tendsto` form, plus `gain i / F → 0` directly); zero gains
  recover zero budget.
- `underfunded_audit_theatre` (NEGATIVE): below the threshold there is
  no partial aggregate deterrence: some job cheats profitably at
  scale while the budget is still spent, and the shortfall against
  the exact threshold is positive. Reporting spend as assurance
  overstates recognition quality by the undeterred gain.
- `audit_not_self_financing` (NEGATIVE): at the boundary every job's
  net false-job gain is exactly zero, so no deterred gain is ever
  collected, while deterrence spend is strictly positive whenever
  some gain is and every deterring allocation spends at least that
  much. The budget is a real claim on receipts or subscriptions.

- `zero_unit_cost_no_unique_audit_NEGATIVE` (NEGATIVE): dropping
  positive unit cost breaks unique least-cost audit. A larger
  deterring allocation spends the same at zero unit cost.
- `headline_witness` (backfill witness, not compiled in this round,
  no CI verdict in evidence): `audit_allocation_equilibrium` applied
  by name at two jobs with gain `2` each, penalty `4`, unit cost `2`
  and budget `2`, stating the deterrence, exact-spend, least-cost and
  unique least-cost legs.
- `hF_drop_NEGATIVE` (backfill NEGATIVE, not compiled in this round,
  no CI verdict in evidence): same gain, unit cost and budget,
  dropping the named hypothesis `hF` (`0 < m.penalty`) at penalty
  `-4`; the least-cost leg fails (allocation `-1` deters and spends
  `-4`, below the required-audit spend `-2`). Fifth NEGATIVE
  boundary, after `short_budget_someone_cheats`,
  `underfunded_audit_theatre`, `audit_not_self_financing` and
  `zero_unit_cost_no_unique_audit_NEGATIVE`. Label remains
  **PARTIAL**, aligned with the formal header; manifest/axiom-log
  counts follow CI confirmation.

## Supplied vs derived

Supplied: per-job gains, common penalty, unit audit cost, financed
budget, auditor payment form, financing assignment. Derived: exact
deterrence budget, least-cost allocation and its uniqueness,
short-budget incidence, financing identity and saving bound.

## Not claimed

That real fines can be collected; that supplied gains bound real
false-job gains; which jobs to leave undeterred under a short budget;
auditor market structure or endogenous gains; any number about a real
audit market. Governance choice of penalty, fee form and budget is
Wave 9. Manifest, lakefile and axiom log entries are integrated.
