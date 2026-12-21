# Stage 1243: ComputeBudgetWalrasConsistency: Walras derived from dated budgets; telescope; priced failure modes

**Status: PARTIAL.** Fixed constitution/access rule and supplied
clearing context, as in Stage 1242; budget consistency is a named
hypothesis whose two inequality clauses are exactly the content of
the Walras inequality once the identity is proved, and their
failure is priced rather than assumed away; the price regime is
price at or above unit cost, with the rent term explicit. Integrated,
compiled in the library; CI compiles the integrated library. Manifest, lakefile
and axiom-log entries follow CI confirmation.

## What is proved

The budget identities existed separately (Stages 1149, 1173,
1174, 1155, B2, 1225, 1223, 1204) and Stage 1242 assembled the
excess-demand map, but no Walras statement for a compute
excess-demand map existed. This stage prices the map: goods
excess at numéraire price one, both compute legs at `p`, funding
at par with a minus sign because Stage 1242 defines the funding
component as investment less funds, so its contribution is saving
plus retained less investment, the excess supply of funds.

- `walrasValue`, `BudgetConsistent` (receipts settled and equal
  to compute sales, retained cash is Stage 1173 `retainedOf`,
  finance-in is saving less goods investment, capex is the
  compute allocation of portfolio funds, expenditure plus saving
  does not exceed factor income plus distributions, resale
  proceeds are absorbed by operating and capital outlays: each
  field own line/type, stated at a date, price, firm quantity,
  dispatch and split because receipts and factor income only
  meet clearing quantities there).
- `walras_identity`: exact decomposition: value equals
  household income excess, less resale-absorption slack, less
  price-over-unit-cost rent on firm compute quantity: from
  household exhaustion (Stage 1172 through Stage 1240), firm
  expenditure `p * C = γ * Y` (Stage 1169 `demand_derived`),
  factor shares (Stage 1167) and the retained-cash definition.
  Supply and portfolio membership enter through the ties, not
  the algebra.
- `walras_inequality`: for every boxed price at or above unit
  cost and every point of the Stage 1242 map whose realising
  selections are budget-consistent, value is non-positive, with
  equality exactly when income and absorption both bind and
  price is unit cost at a realising selection. This is the
  `hwal` hypothesis shape of the set-valued GND engine Stage
  1244 will choose, with price vector `(1, p, p, -1)` in goods
  numéraire, not simplex-normalised; no GND module is imported
  here, one lineage enters at Stage 1244.
- `budget_consistency_telescope`: along a Stage 1237 `Step` path
  with per-date consistency, budget and book persist, so dated
  identities accumulate into Stage 1149 horizon and reserve
  accounting and cumulative solvency (the form Stages 1238/1246
  consume); receipts enter through the settled book only; par
  booking overstates by exactly the receivables change (Stage
  1225); the shared reserve is counted once at system level
  (Stage 1204 `sysBudget_cash`/`sysBudget_reserve`); escrow
  conservation joins operating-phase accounting across release
  (Stage 1223); operator receipts aggregate to spending and
  capex to the investment bill (Stage 1155
  `operator_budget_path`).
- `walras_redundancy_joined`: value zero plus three vanishing
  components forces the fourth, at positive compute price, with
  Stage 1174 `walras_redundancy` and the finite-economy
  `Walras.walras_last_market` form as legs.
- `funding_walras_leg`: funding at par contributes exactly
  saving plus retained less investment; Stage 1216 aggregate
  identity and Stage 1213 secondary-zero legs through Stage
  1242 `funding_component`; Stage 1208 `issue_price_not_funding`
  leg: Walras cannot be satisfied by churn or issue price.
- `walras_not_clearing` (NEGATIVE): nontrivial kernel at every
  price; value zero and value negative at nonzero vectors, while
  clearing has value zero. Necessary, not sufficient; existence
  needs Stage 1244's fixed point.
- `par_accounting_breaks_walras` (NEGATIVE): violating either
  budget clause by `g` makes the value exactly `g`; par
  receivables overstate by exactly the receivables change and
  pass a financeability test settled cash fails by exactly the
  haircut (Stage 1225); escrow counted as cash and reserve
  drives closing cash to minus the escrow balance (Stage 1223
  `escrow_not_reserve`).

- `income_clause_dropped_walras_positive_NEGATIVE` (NEGATIVE):
  dropping the income clause by a positive gap `g` makes the Walras
  value exactly `g`. The non-positive conclusion fails.

## Corrections and adaptations to the design

- The map has four components (Stage 1242 as integrated), not the
  design sketch's three; both compute legs are priced at `p`.
- The funding sign: contribution is saving plus retained less
  investment, i.e. minus Stage 1242's funding component, as the
  design's Stage 1243 theorem 4 states.
- `BudgetConsistent` is stated at a date, price, firm quantity,
  dispatch and split, not on the state alone: receipts and
  factor income only tie to clearing quantities at a selection.
  Its two inequality clauses (income, resale absorption) are
  exactly the inequality's content given the identity; equality
  needs both binding and price equal to unit cost, not merely
  binding household/firm budgets, which best responses already
  exhaust.
- Price regime is price at or above unit cost with explicit
  rent term `(p - unitCost) * C`; below unit cost no Walras
  claim is made.
- No `SetValuedGND` or `ArrowDebreuGeneral` import: the `hwal`
  shape is matched statement-wise, lineage chosen at Stage 1244.
  `FrontierResults` (Mathlib only) supplies the last-market form.

## Assumptions and limits

Supplied: state, price, fixed rule, book, clearing context.
Derived: Walras identity and inequality, telescope, redundancy.
Not claimed: existence, uniqueness, identification or viability
(Stages 1244–1246); that budget consistency holds at an
arbitrary state or selection: deriving the context from the
state is Stage 1244's content; any number about a real economy.

## Risks

Integrated and compiled in the library. Main fix-forward spots:
`obtain` on the setOf form of `excessDemand` and `hpbox.1`
projection through `PriceBox`; `hgc.1.budget` projection through
the Stage 1240 setOf definition; `dsimp only` plus `ring`
reducing the tuple projections in `walras_identity`, and
`linarith` closing the identity over the product atoms;
anonymous-constructor `fun` binders against implicit-quantified
legs in the telescope and funding theorems (precedent in Stages
1225/1242); transcription of the Stage 1216/1213/1208/1225/1223
quantified legs, including conjunction indices into
`haircut_cannot_be_waived` and `escrow_not_reserve`; transitive
name resolution (`NoArbitrageIssue.pstar`, `PrimaryEscrow`
types: both also imported or reachable through direct
imports); unused-import lint if any import resolves only
transitively (all are used by qualified name). Proofs are
otherwise direct citations and elementary arithmetic; no
statement gaps known.

## Backfill witness/NEGATIVE (not compiled)

Check-first found NEGATIVEs but no concrete witness applying a
headline by name, so one pair was added, additions only:
`funding_walras_leg_witness` applies `funding_walras_leg` at a
one-operator, one-input context with zero goods investment,
unit funds, saving `1` and retained cash `2` (par funding
contribution at allocation `0`, Walras-value form at price `1`
on `(1, 2, 3, 4)`); `funding_negative_saving_NEGATIVE` is the
same model dropping the named hypothesis
`hsav : 0 ≤ ctx.savings` (saving `-1`, retained `2`: funding
component vanishes but `Funding` fails). Corrected count: 12
declarations (1 definition, 1 structure, 10 theorems), 12
`#print axioms` lines. Status unchanged; no label upgrade.
These additions were not compiled in this round; the CI
verdict is still owed.
