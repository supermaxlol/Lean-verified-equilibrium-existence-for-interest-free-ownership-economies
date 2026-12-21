# Stage 1328 — IntertemporalBudgetAndTVC

**Status: PARTIAL.** Draft only, not compiled; CI compiles the integrated library.
Milestone 3 (1327–1331), target 1328, per
`CLOSURE_1317_1366_MAP.md`: base 1272 TVC derived on 1271 paths,
1149 budget path; gap was budget-to-stock linkage on the canonical
state (1276 named gap: viability quantified over budgets, joining a
budget to the path's dated stocks not asserted).

## Route

A 1271 step `Step'` carries at every date an existential recognition
fraction `ψ` and clearing quantities `q` whose 1252 `stepStocks`
update is the successor's dated stocks. Extract those witnesses
along the path, feed them to 1252 `budgetOf`, and prove the
resulting 1149 `Budget`'s cash and reserve paths equal the
equilibrium state's cash and reserve stocks at every date. The
budget is then the path's own dated stocks read as a budget, not a
second object quantified over separately. 1149 horizon/reserve
accounting transports to the intertemporal budget identity on the
state's stocks; summation by parts gives the discounted form with
explicit terminal term `β ^ T * cash T`.

State used is 1252 `EndogenousState` (the state 1317 canonicalises);
the 1317 draft type is not imported — originals only
(`TransversalityNoBubble`, `ComputeFirmBudgetPath`,
`ESCBookBudgetDynamics`, all verified in `lean-work/formal/`).

## Supplied vs derived

- **Supplied:** the 1271 infinite equilibrium (domain, regime,
  clearing, steps, price pin are its fields); parameter validity;
  for the discounted limit only, `0 < β < 1` and a bound `B` on
  dated cash. The `ψ`/`q` paths in `LinkedBudgetPath` are extracted
  witnesses of the step existential, not new primitives, and are
  not claimed unique.
- **Derived:** budget-to-stock linkage; intertemporal budget and
  reserve identities on the state's stocks; discounted identity
  with terminal term; household and claim TVC on the linked path
  (1272, unconditional in regime — simplex shares bound holdings);
  under bounded cash, vanishing discounted terminal cash and the
  present-value budget limit.

## Declarations (15, each with qualified `#print axioms`)

- `LinkedBudgetPath` — equilibrium + extracted `ψ`, `q` +
  `stocks_step`. Each field own line and type.
- `linked_of_infinite` — every 1271 infinite equilibrium is linked
  (`choose` on the step existential); same `par`/`menu`/`b`/`eq`.
- `budgetOfPath` — 1252 `budgetOf` at opening stocks.
- `stocksPath_eq_state` — iterated stocks = path stocks, induction.
- `budget_cash_eq_stocks`, `budget_reserve_eq_stocks` — linkage via
  1252 `budgetOf_cash_reserve`. The 1276 named gap, closed.
- `budget_net_eq` — budget net = 1252 `netOf` of derived lines;
  cash stock steps by budget net.
- `intertemporal_budget` — closing cash stock + cumulative outflows
  = opening cash stock + cumulative inflows, every horizon, plus
  reserve identity; lines are derived 1252 budget lines.
- `discounted_net_identity` — summation by parts, terminal term
  explicit.
- `discounted_budget_identity` — discounted budget on linked path.
- `discounted_budget_limit` — bounded cash ⇒ discounted terminal
  cash → 0 and discounted net-flow partial sums → present-value
  form (geometric comparison for summability).
- `intertemporal_budget_and_tvc` (headline) — linkage + identities
  + 1272 household TVC ∀ types + claim TVC + discounted identity +
  bounded-cash limit clause, one linked path.
- `budget_identity_not_tvc` (NEGATIVE) — budget with non-negative
  receipts, cash `β⁻¹ ^ t`, discounted terminal cash identically
  `1`. Bounded-cash hypothesis cannot be dropped; 1254 domain
  bounds cash below and reserve by cash but not cash above, so it
  does not supply the bound. Cash analogue of 1272
  `bubble_without_tvc`.
- `cash_path_not_lines` (NEGATIVE) — receipts/distributions shifted
  together: identical cash paths, different lines every date.
  Linkage identifies stocks, not a unique line decomposition.
- `intertemporal_witness` (non-vacuity) — 1271 witness equilibrium
  linked; budget cash/reserve = dated stocks, intertemporal
  identity every horizon, household and claim TVC there.

## Not claimed

- Dated cash bounded above on general equilibrium paths, or that
  the domain implies it.
- Uniqueness of extracted `ψ`, `q`, or budget lines.
- General consumption-path discount factor beyond 1272's
  stationary-consumption regime; pricing regime or claim-price
  formation beyond 1272.
- That the 1317 canonical type (draft, not imported) changes any
  statement here.
- Any number about a real economy.

## Risks for CI

- `intertemporal_budget`: `exact` relies on definitional unfolding
  of `budgetOfPath`/`budgetOf` fields to `budgetLinesOf` lines and
  `cash0` to opening stock.
- `budget_net_eq`: `unfold …; ring` and the `rfl` cash projection
  of `stepStocks`.
- `discounted_budget_limit`: `Summable.of_norm_bounded` signature,
  `hsumm.hasSum.tendsto_sum_nat`, `simpa [add_assoc]` limit shape.
- NEGATIVE/witness: `show` reductions of literal budget fields,
  `one_le_inv₀`, witness obtain pattern copied from 1272
  (`P := Unit` verified against `finite_to_infinite_witness`).

## Priority 1 and 3 audit

Label before and after: PARTIAL (formal header and this note agree).
Declarations: 15, each with qualified `#print axioms` (count
checked, unchanged). Not compiled in this round; CI compiles
the integrated library.

Witness. `intertemporal_witness` already applies `intertemporal_budget_and_tvc` at the concrete linked path.

NEGATIVE. `budget_identity_not_tvc` and `cash_path_not_lines` are same model negatives.

OPEN remainder. The linked path object remains supplied as a package.
