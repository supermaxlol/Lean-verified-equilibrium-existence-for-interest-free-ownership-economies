# Stage 1295: Collateral constraint

**Label: PARTIAL** (headline inequality proved as stated, at operator
level, for funding access).

## What is proved

- `borrowingBoundAt χ land = χ * land`; operator bound
  `borrowingBound terms op i` at the Stage 1292 toggle's collateral
  share. Per-operator bound; aggregate bound is the sum
  (`aggregate_borrowing_bound`), stated explicitly — the aggregate
  debt stock does not see the distribution.
- `zero_land_zero_borrowing`, `zero_land_debt_zero`: zero pledgeable
  land gives a zero bound and zero admissible debt.
- Headline R1: `zero_land_investment_r1_zero` — zero land, zero own
  funds, investment zero in R1 at any amount sought and any `χ`.
- Headline R0: `zero_land_investment_r0_positive` — same operator
  invests the full amount sought, positively, when profit-sharing
  subscriptions clear in the Stage 1207 sense (sought in
  `[retained, retained + aggregate saving]`); clearing rate exists by
  `subscription_clearing_exists`, no collateral posted.
- `investment_gap_quantified`: gap is exactly the amount sought.
- `investment_r1_eq_sought_of_bound`: collateral binds only below
  coverage. Monotonicity in `χ` and in land value (feeds Stage 1310).
- `pledgeable_coverage_necessary`: Stage 301 `collateral_necessary`
  transported at collateral `χ * land`.
- `r0_financeable_of_clearing`: Stage 1140 `financeable_iff` at
  cleared subscribed funds.

## NEGATIVE

- `collateral_not_productivity`: identical gross return, own funds
  and amount sought, differing only in land, gives R1 investment
  zero against the full amount sought — allocation by pledgeable
  wealth, not return.
- `r0_access_not_free`: zero aggregate saving and zero retained cash
  clears no positive issue (Stage 1207
  `subscriptions_cannot_exceed_saving`); zero subscribed funds gives
  zero R0 investment. Removing the collateral gate does not remove
  the saving bound.

## Witness (all numbers computed)

Two operators, land `(0, 2)`, own funds `(0, 0)`, sought
`(1/2, 1/2)`, gross return `(3/2, 3/2)`; toggle allowed, rate `3/2`,
cap `1`, `χ = 1/2`. Bounds `(0, 1)`; R1 investment `(0, 1/2)`.
Subscription market: saving `1/2`, retained `0`, sought `1/2`, clears
with subscribed `1/2`; zero-land operator's R0 investment `1/2`;
gap `1/2`. Every headline hypothesis holds at these numbers.

## Supplied vs derived

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Land values | Supplied | No land market exists in the base; pledgeable value is not derived from prices, title or enforcement |
| `χ` | Supplied |  |
| Own funds | Supplied |  |
| Amounts sought | Supplied |  |
| Returns | Supplied |  |
| Subscription market data | Supplied |  |
| Bounds | Derived |  |
| Investment in both arms | Derived |  |
| Gap | Derived |  |
| Monotonicity | Derived |  |
| Aggregation | Derived |  |
| Coverage necessity | Derived |  |
| Receivables | Not collateral | Stage 1252 recognition gap stays unfundable in both arms |

## Not claimed

Land productivity comparisons, welfare ranking (Stage 1299), audit
cost of verifying shared profit (Stage 1301), repeated subscription
rounds, any number about a real economy.

## Risks

Not compiled; CI compiles the integrated library (1292 is itself a draft).
Fix-forward spots: `norm_num` matrix-entry reduction in
`collateral_witness` (including `DebtTermsValid` membership and the
`Fin 1` subscription sum), `simp [min_eq_right …]` closings in the
zero-investment theorems, section-implicit named arguments on the
Stage 1207/301 citations, transitive `FormationLedgerCore` names in
`r0_financeable_of_clearing`, unused-import lint (all four imports
cited by qualified name).

## Backfill pair

- `witness_zero_land_r1_backfill`: headline
  `zero_land_investment_r1_zero` applied by name at the witness
  toggle/operators (operator `0`, positive amount sought).
- `negative_zero_land_r1_without_hland_backfill`: NEGATIVE
  dropping the named hypothesis `hland` on the same witness
  model (operator `1`, land `2`): own funds zero and amount
  sought non-negative kept, R1 investment `1/2`, not zero.
- Additions only; label stays PARTIAL, no weakening or upgrade.
  Not compiled in this round; CI is the verdict.
