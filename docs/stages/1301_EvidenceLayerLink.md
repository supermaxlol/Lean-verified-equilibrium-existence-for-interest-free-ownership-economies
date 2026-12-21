# Stage 1301: The evidence layer — profit-sharing needs verified output

**Status: PARTIAL.** Audit technology (audit rate `a`, fine `F`, unit
cost) is supplied; the deterrence bound, budget form and leakage are
derived. Metering truth remains open (Stage 1252).

## Results

- `deterrence_iff_audit_bound`: a false profit-share report does not
  pay if and only if the audit rate meets the stated bound
  `a ≥ price / F` (Stage 1143 transported).
- `leakage_unbounded`: below the bound, leakage per false unit is
  positive and scalable without bound.
- `deterrence_budget_form`: deterring every operator fits budget `B`
  exactly when `c * (∑ i, gain i) / F ≤ B` (Stages 1143, 1220).
- `audit_cost_is_real`: deterrence spend is strictly positive and
  never collected back (Stage 1220), so R0 investment net of audit
  cost is the honest comparison quantity, strictly below gross.
- `debt_verifies_only_on_default`: standard debt verifies exactly on
  the default set and dominates profit-sharing audited in every
  state (Stage 301). Verification burden differs by regime: default
  set in R1, every state or the audit bound in R0.
- `underaudited_r0_worse` (NEGATIVE, headline): below the bound, net
  R0 investment falls below any fixed R1 investment level for enough
  false units. Under-audited profit-sharing underperforms debt on
  investment.
- `recognition_not_truth` (NEGATIVE): recognised is not done in
  either regime (Stage 1142).
- Backfill pair: `evidence_backfill_witness` applies the headline
  `underaudited_r0_worse` by name at the witness numbers;
  `evidence_backfill_negative_h` (NEGATIVE) is the same model with
  the single named hypothesis `h` (`a * F < price`) dropped by
  raising the audit rate to the bound `1 / 4`, where the bound is
  met and the headline conclusion fails.

## Witness

`price = 1`, `F = 4`: bound `a ≥ 1/4`; leakage zero at `a = 1/4`,
`1/2` per false unit at `a = 1/8`; eight false units take net R0
investment from gross `2` to `-2`, below an R1 level of `1`.

## Supplied vs derived

| Item | Status | Basis |
|---|---|---|
| Audit technology: price, audit rate `a`, fine/penalty `F`, unit cost | Supplied | Arguments of the deterrence theorems; `AuditMarket` fields for the budget form |
| Operator gains, financed budget `B` | Supplied | `AuditMarket` fields in `deterrence_budget_form`, `audit_cost_is_real` |
| Gross R0 investment level, fixed R1 investment level | Supplied | Arguments of `audit_cost_is_real`, `underaudited_r0_worse`; Stage 1299 enters through investment levels only |
| Debt face, output/receipts, state masses, verification cost | Supplied | Arguments/hypotheses of `debt_verifies_only_on_default` (Stage 301 setup) |
| Recognition quorum, timing and authorisation data | Supplied | Arguments/hypotheses of `recognition_not_truth` (Stage 1142 setup) |
| `auditBound` (`price / F`), `leakage` (`price - a * F`) | Derived (defined here) | Definitions the deterrence statements are about |
| Deterrence iff audit rate meets the bound | Derived here, citing Stage 1143 | `deterrence_iff_audit_bound` |
| Below the bound, leakage positive and scalable without bound | Derived by transport | Stage 1143 `underaudit_profits` in `leakage_unbounded` |
| Deterrence budget form `c * (∑ i, gain i) / F ≤ B` | Derived by transport | Stages 1143/1220 in `deterrence_budget_form` |
| Audit spend strictly positive and not collected back; net R0 investment strictly below gross | Derived by transport | Stage 1220 `audit_not_self_financing` in `audit_cost_is_real` |
| Debt verifies exactly on the default set and dominates audit-in-every-state | Derived by transport | Stage 301 `full_audit_dominated` in `debt_verifies_only_on_default` |
| Under-audited R0 net investment below any fixed R1 level for enough false units | Derived here (NEGATIVE) | `underaudited_r0_worse`, from `leakage_unbounded` |
| Recognised is not done, in either regime | Derived by transport (NEGATIVE) | Stage 1142 `certified_not_done` in `recognition_not_truth` |
| Witness bound, leakage values and net-investment numbers | Derived (evaluated) | `evidence_witness` at `price = 1`, `F = 4` |
| Audit technology itself (how `a`, `F`, unit cost are set or cleared); collectability of real fines | Not derived | Supplied technology; no audit-market claim |
| Metering truth; welfare/Pareto ranking | Not derived | Metering truth open (Stage 1252); no Pareto claim here |

## Built on

Stage 301 (`CostlyVerification.full_audit_dominated`), Stage 1142
(`certified_not_done`), Stage 1143 (`false_job_unprofitable`,
`underaudit_profits`), Stage 1220 (`deterrence_budget_exact`,
`audit_not_self_financing`). Stage 1299 enters through investment
levels only; no Pareto claim is made here. Design imports 1218/1225
not used: no headline leg needed them, trimmed to avoid unused
imports.

## Not claimed

Metering truth, collectability of real fines, any number about a
real audit market, or a welfare ranking. Recognition is not truth.
