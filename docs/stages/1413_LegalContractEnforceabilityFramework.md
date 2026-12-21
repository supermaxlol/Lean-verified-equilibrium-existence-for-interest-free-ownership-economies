# Stage 1413: Legal contract enforceability framework

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 20
(1412–1416), Stage 1413: map formal contracts and recognised
economic rights to actual legal systems and enforcement
processes. Landed base: formed contract carries both consents,
no self-acceptance, no third-party or mismatched formation,
enforceable terms both sides
(`ContractFormation.forms_both_consent`, `no_self_acceptance`,
`third_party_no_form`, `mismatch_no_form`, `forms_enforceable`,
1065); total duties = total rights, no recognition no duty
(`RightsObligations.duty_eq_right`, `no_recognition_no_duty`,
1064); priority total = min fund claims, class bounds, priority
and pro-rata same total, worked examples
(`PriorityWaterfall.total_priority`, `pay_le`, `same_total`,
`example_priority`, `example_prorata`, 419); paid item
admissible/final/unreversed, reversed unpaid
(`DisputeFinality.paid_final`, `reversed_unpaid`, 1068) —
grep-verified in `formal/`. stage integrated in v2.32 only; not
integrated. Neighbours 1410–1412,
1414–1416 prose-cited only, not imported. **No legal system in
hand and none claimed; legal enforceability and Shariah
compliance are not validated by Lean** — they need independent
real-world legal validation in a stated jurisdiction.
Parameters/outcomes are supplied numbers for one stated claim
on one stated route.

## Model

One claim, one legal route. Formal/recognised/documented
claim, secured claim, collateral, debtor assets, senior
claims, enforcement/legal/filing/dispute costs, collected,
judgment, settlement offer, escrow held/released, limitation
period/elapsed, appeal window/elapsed, guarantee, guarantor
assets, reserve held/required. No filing, pleading, judgment
or collection in this layer; recognised = formal is equality
of supplied numbers, not a holding of validity; collateral
cover ≠ perfected security; open window ≠ advice claim is in
time.

## Results

- `recognition_and_documentation`: gap = formal − recognised,
  sign/zero forms; recognised ratio < 1 iff recognised <
  positive formal (`div_lt_one`); documented gap.
- `secured_unsecured_and_collateral`: unsecured = formal −
  secured, parts sum to formal; collateral surplus ≥ 0 iff
  secured ≤ collateral; collateral ratio form.
- `priority_and_residual_assets`: residual = assets − senior −
  secured, ≥ 0 iff senior + secured ≤ assets; parts sum to
  assets.
- `judgment_collection_shortfall`: shortfall = judgment −
  collected, sign/zero forms; collected ratio < 1 iff
  collected < positive judgment.
- `enforcement_cost_and_net_recovery`: total cost = four
  stated costs; net = collected − total cost, below collected
  at positive cost; settlement gap sign form.
- `escrow_release_and_reserve`: unreleased = held − released,
  ≥ 0 iff released ≤ held; reserve surplus sign form;
  released ratio form.
- `limitation_and_appeal_windows`: remaining = window −
  elapsed; positive iff elapsed inside window, non-positive
  iff not; both windows.
- `guarantee_and_cover`: cover surplus = assets + guarantee −
  formal, ≥ 0 iff formal ≤ assets + guarantee; guarantor
  surplus.
- `settlement_vs_enforcement`: settlement gap form; break-even
  collection = offer + total cost gives net = offer;
  collection above break-even ⇒ net above offer.
- `enforceability_criteria`: stated criteria iff collateral/
  asset/window/escrow/reserve differences ≥ 0; negative
  surplus/remaining/unreleased rules criteria out.
- `joint_legal_route`: cover + open windows + reserve ⇒
  surpluses ≥ 0, windows open, gap/net forms.
- `scale_and_units_legal`: common scaling leaves recognised
  ratio unchanged (`mul_div_mul_left`); scaling collected/cost
  scales net; per-unit × base returns amount.
- `legal_contract_enforceability_framework` (headline): under
  cover/window conditions — collateral + reserve surpluses
  ≥ 0, both windows open, recognition gap, shortfall, net
  recovery, settlement gap forms.

## NEGATIVE

- `recognition_gap_NEGATIVE`: same witness record, recognised
  0 ⇒ full-recognition criterion fails, gap 1000, zero gap
  leg fails.
- `collateral_and_priority_shortfall_NEGATIVE`: same record,
  collateral 450 vs secured 600 ⇒ cover hypothesis fails,
  surplus −150, non-negative surplus leg fails.
- `enforcement_costs_exceed_recovery_NEGATIVE`: same record,
  collected 100 vs total cost 140 ⇒ cost criterion fails,
  net −40, non-negative net leg fails.
- `limitation_and_appeal_expired_NEGATIVE`: same record,
  elapsed 7 vs period 6 ⇒ window hypothesis fails, remaining
  −1, positive remaining leg fails.

## Witness (concrete)

Formal 1000, recognised 800, documented 900, secured 600,
collateral 750, assets 900, senior 200, costs 50/30/20/40,
collected 720, judgment 800, settlement 650, escrow 300/240,
limitation 6/2, appeal 30/10, guarantee 200, guarantor assets
500, reserve 100/80. Recognition gap 200, unsecured 400,
collateral surplus 150, residual 100, shortfall 80, total cost
140, net 580, settlement gap 70, unreleased 60, limitation
remaining 4, appeal remaining 20, cover surplus 100, reserve
surplus 20. Ratios 4/5, 9/10, 4/5. 22 conjuncts. Note witness
settlement offer exceeds net recovery: trade-off stated, not
hidden.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Formal/recognised/documented claim | Recognition/documented gaps, ratios |
| Secured claim, collateral | Unsecured part, collateral surplus |
| Debtor assets, senior claims | Residual assets |
| Four enforcement costs | Total cost |
| Collected, judgment, settlement | Shortfall, net recovery, settlement gap |
| Escrow held/released | Unreleased, released ratio |
| Limitation/appeal windows, elapsed | Time remaining |
| Guarantee, guarantor assets | Cover/guarantor surpluses |
| Reserve held/required | Reserve surplus |

No legal system supplied or claimed; supplied = parameters
and outcomes a legal assessment would report for an identified
route.

## Built on / not claimed / honest gaps

Built on `ContractFormation` (1065), `RightsObligations`
(1064), `PriorityWaterfall` (419), `DisputeFinality` (1068),
cited as proved there. Not claimed / gaps: **legal
enforceability, contract validity, recognition of rights,
perfection of security, priority as law, limitation/appeal/
execution as procedure, insolvency ranking, Shariah
compliance — none validated here, none certifiable by Lean;
independent real-world legal validation required**; supplied
numbers ≠ any real contract/claim/case/registry/jurisdiction;
positive net ≠ enforcement will succeed or be lawful;
operational integrity (1414); pilots (1415); release (1416);
constitutional comparison (1412); matched comparison (1410);
out-of-sample validation (1411); causal attribution; join to
landed GE; no real numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
compile verdict (attempted Mathlib-only stripped copy, killed
under CPU starvation before verdict) — first full check is
integration build + axiom harvest. Main risks:
`ContractFormation` citations with implicit `{P}`/`{K}` and
`[DecidableEq P]`; `RightsObligations.duty_eq_right` instance
order `[DecidableEq K]` (variable) then `[DecidableEq P]`
`[Fintype P]`, transcribed `@`-explicit;
`EscPrimitives.Contract`/`Event`/`Obligation` qualification;
`PriorityWaterfall.pay_le` `List.Forall₂ (· ≤ ·)` form;
`DisputeFinality` implicit `{adm upholds closed}`/`{s}`/`{i}`;
`div_lt_one`/`mul_div_mul_left`/`div_mul_cancel₀` forms;
tuple indices in joint/headline projections; import weight of
`ContractFormation`/`DisputeFinality`. Audit: 1108 lines, 33
declarations, 33 qualified `#print axioms` in declaration
order, fields one per line, clean token audit (no
sorry/admit as words, no lambda, no tool mentions).

## Headline witness fix

- `headline_witness`: the concrete witness record satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
- Changed: all four NEGATIVEs. Old arithmetic legs. New same record forms. One named criterion fails in each. The matching conclusion leg fails.
- Not compiled in this round: no local compile verdict; CI is the verdict.
Composition OPEN: `cited_legal_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.
