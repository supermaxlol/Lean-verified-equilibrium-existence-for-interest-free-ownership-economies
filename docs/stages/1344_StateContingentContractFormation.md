# Stage 1344: StateContingentContractFormation

**Status: PARTIAL.** Deepened from the 61-line stub to a full
PARTIAL stage (995 lines, 45 declarations -- 2 structures, 12 defs,
31 theorems -- 45 qualified `#print axioms`, 8 `negative_*`
theorems, no `sorry`/`admit` by text search). Present in `formal/`
and listed as a `lakefile.toml` root. This backfill round verified
the existing witness+NEGATIVE pair by reading only, made no formal
change, and did not compile locally; CI (the integrated library
build) is the compile verdict.

## Gap and what closes it

Per the closure map, 1344 is partial: base 1197 claims, 1222
contingent rights, B1–B3 ESC bridge; gap: rights derived from
recognised states in the canonical transition. In landed 1222
the settled-receipts payoff process is supplied, so formation
from recognition was asserted, not proved. Here the payoff is
derived: `payoffOf pkg s` is B1 `receipts` of the package's
dated book at the supplied transition date `dateOf s`;
`rightOf` is the 1222 `PaymentRight` on that derived payoff,
`claimOf` its 1197 claim, `ledgerOf` the 1217 two-contract
ledger over the same book (the same construction as Stage 1342's
`ledgerOf`, duplicated here rather than imported). The Stage 1317
canonical state and the Stage 1342 recognition package are cited
in prose only (`State`, `Coherent`, `CanonicalStep`;
`RecognitionPackage`, `ledgerOf`, `economic_event_recognition`);
neither is imported by this module, so the canonical-state port
remains open (below).

## What is new here

- `FormationPackage` / `FormationHypotheses`: dated book,
  holder, share, state-to-date map, state prices, gates,
  clearing quantities, dated stocks, budget lines, escrow,
  haircut; hypotheses include payoff non-negativity (real:
  B1 receipts are unclamped and can be negative).
- Derived objects: `payoffOf`, `rightOf`, `claimOf`,
  `rightValueOf`, `haircutValueOf`, `ledgerOf`, `psiOf`,
  `salesOf`.
- `payoff_eq_receipts_and_split`: owed increment at a state's
  transition = derived payoff + receivables change (B1
  `owed_increment_eq`); the right is formed on the settled
  part only.
- Ledger glue: `ledger_owed_eq`, `ledger_settled_eq`,
  `ledger_receivables_eq`, `net_receipts_eq_receipts`
  (operator net ledger receipts = payoff at states dated at
  that transition).
- Cited at the derived right: `obligations_form_claims`
  (1222 `rights_from_obligations`),
  `priced_from_recognised` (1222/1197 covariance form),
  `never_defaults_from_recognised`,
  `span_and_residual_at_package`, `waterfall_formation`,
  `budget_from_recognised` (B2 identity + receivables
  overstatement), `reserve_first_formation` (B3 top-up +
  distributions only from free cash),
  `psi_bounds_and_receipts` and `successor_coherence`
  (1252), `settled_le_owed_at_package` (B1 + 1217).
- `haircut_escrow_bounds` (derived) and headline
  `formation_from_recognised_states` joining derived payoff,
  owed split, ledger identifications, pricing,
  default-freedom, settled ≤ recognised, gate bounds,
  successor coherence, budget identity and haircut bounds at
  one package, date and hypothesis record.

## Supplied vs derived

| Supplied (not derived here) | Derived / cited |
|---|---|
| Metering history and dispute-record path (admission, dispute, settlement outcomes) | Payoff, right, claim, value, ledger from the recognised-state path (new) |
| Contract price and penalty; buyer/operator distinctness | Owed increment = payoff + receivables change (B1, cited) |
| Holder, share, state-to-date map, state prices | Ledger owed/settled/receivables = book legs; net receipts = payoff (glue, new) |
| Gate parameters and `GateValid` | Fraction in `[0,1]`, `= 1` iff perfect gates; clearing receipts split (1252, cited) |
| Clearing quantities, dated stocks, stock–book coherence at the date | Successor history/dispute/escrow coherence (glue, new) |
| Budget lines, escrow, haircut | ESC budget identity; receivables overstatement exact (B2, cited); top-up bounds, distributions only free (B3, cited); haircut bounds (new) |
| Share bounds, payoff non-negativity, positive state prices | Pricing/covariance, default-freedom, zero shortfall, span residual, waterfall (1222/1197, cited) |
| Dispute-record reachability; buyer solvency (settlement read from paid set) | Settled ≤ final ≤ recognised, receivables ≥ 0 (B1/1217, cited) |

## NEGATIVEs

- `negative_right_not_cash_at_package` (1222): positive value
  with zero receipts when settlement does not move.
- `negative_fixed_amount_reintroduces_default` (1222):
  fixing the amount above realised receipts manufactures
  default; contingent shortfall is zero.
- `negative_unrecognised_forms_no_right` (derived): nothing
  ever recognised ⇒ payoff, claim and value exactly zero.
- `negative_unsettled_recognition_forms_no_payoff`
  (derived): unsettled recognition forms zero payoff; the
  owed increment is all receivables growth.
- `negative_recognition_does_not_pin_share_or_price`
  (derived): same book/dates/gates/transition, different
  share, different claim wherever payoff is nonzero — share,
  holder and state prices are formation inputs.
- `negative_unspanned_price_not_unique` (1197): outside the
  span, price `1/2` versus `1/4`, unpinned.
- `negative_duplicate_event_double_counts` (1217):
  identifier discipline is a real hypothesis.
- `negative_payout_before_reserve` (B3): distributing the
  whole operating surplus unfunds replacement.

## Witness

`witnessPackage` over `Fin 2` parties/states, `Fin 1`
register: buyer `0`, operator/holder `1`, price `5`, penalty
`2`, two finished jobs recognised from date `0`, job `0` paid
during date `0`, job `1` during date `1` (reachability at
date `0` proved by explicit steps in `witness_reach`); share
`1/2`, states dated at transitions `0`/`1`, state prices
`3/5`/`2/5`, gates quality `1/2`, audit/attest `1`, clearing
`8 × 2` no false leg, escrow `3`, haircut `1/5`. Every
headline hypothesis holds at date `0`; derived payoff `5` in
both states, claim `5/2` in both, value `5/2`, haircut value
`2`, ledger owed `10`, settled `0`, receivables `10`, gate
fraction `1/2`, clearing receipts `8` on sales `16`.

## Supplied remainders / open gap

- Canonical-state port: the package is not yet a projection
  of the 1317 canonical state, and formation is not yet
  inside `CanonicalStep`; the share-indeterminacy NEGATIVE
  shows the step alone cannot pin share or price.
- Endogenous formation of share, holder and state prices
  (who is offered what, at what price) is market territory
  (1200/1216), not derived from recognition.
- Gate-fraction clearing receipts are not identified with
  same-date book receipts; supplied interface for integrated
  settlement (1346).
- Dispute/appeal/escrow-waterfall resolution of a formed
  right is 1345. Delayed-rights backlog (1222
  `delayed_rights_backlog`) is cited in the base, not
  restated here.

## Not claimed

A contingent right is cash; recognised events occurred;
derived payoff equals true receipts; state prices unique
outside the span; any market clears at the derived value;
any number about a real economy.

## CI risks (integrated library build)

- Definitional unfolding: `priced_from_recognised`,
  `never_defaults_from_recognised`,
  `span_and_residual_at_package` and the two cited
  NEGATIVEs rest on `claimOf`/`payoffOf`/`rightValueOf`
  unfolding to the 1222 forms; `net_receipts_eq_receipts`
  on `ledgerOf` matching `ledger_budget_join`'s constructed
  ledger (as in the 1342 draft); share-NEGATIVE `rfl`s on
  structure-update projections.
- `simpa [ledgerOf, owedDone, owedOutage]` over the
  two-contract map-sum from `ledger_decomposition`;
  `simpa [useContract]` for the duplicate-event NEGATIVE.
- Witness: `simp` evaluation of `countP` over the concrete
  history with Finset membership (`witness_amounts`);
  `norm_num [witnessPackage]` projection unfolding for
  share/escrow/haircut/gates; `Fin.forall_fin_two`;
  record-update definitional equalities in `witness_reach`.
- Section-implicit citations carry named arguments (`P`,
  `S`, `J`, `K`, `H`, `ι`, `adm`/`upholds`/`closed`, `b`,
  `lines`, `c`, `Q`, `g`); a landed signature drift would
  surface here first. `waterfall_rights_form` takes none
  (its section variables do not occur in its statement).
- Imports: `ContingentComputePaymentRights`,
  `ComputeEventRevenueLedger`, `ESCBookBudgetDynamics`,
  `EscFinancedProject`, `EscReplacementAndDistribution` —
  large transitive cone; build time, not correctness, is
  the risk there.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `formation_from_recognised_states_witness` applies the headline at the concrete package. Both payoffs are `5`.

NEGATIVE. Eight named negatives cover cash rights, fixed amounts, recognition, spanning, duplication, and reserve order.

OPEN remainder. Formation hypotheses remain supplied as a package.
