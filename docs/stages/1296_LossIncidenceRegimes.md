# Stage 1296: Loss incidence in the two regimes

**Status: PARTIAL** (incidence legs proved as stated by transport of
Stages 1201/807/361; new content is the regime join and the
concentration comparison).

Module: `formal/LossIncidenceRegimes.lean` (draft
`drafts/1296/LossIncidenceRegimes.lean`), namespace
`LossIncidenceRegimes`, 12 declarations, qualified `#print axioms`
on each.

## Setup

Capital `F + E`: fixed claim face `F` (Stage 1291) plus equity
cushion `E`. Statewise loss `lossOf F E R s = max ((F + E) - R s) 0`.
R0 incidence `r0Incidence` is Stage 1201 `equityIncidence` at owner
shares `w`; R1 incidence `r1Incidence` is Stage 1201
`cappedIncidence` at cap `E` (borrower bearer 0, lender bearer 1).
Quantifier discipline: pathwise legs first, expectation legs derived
from statewise exhaustion under a supplied law, no stationary-law
claim.

## Results

- `r0_pro_rata` (pathwise): shares summing to one split the loss pro
  rata, exhaust it statewise, bear it nonnegatively, and no owner's
  share exceeds the loss — shortfall zero in every state (Stage 807
  `own_shortfall_zero`). No default state in R0.
- `r1_borrower_first_lender_beyond` (pathwise): Stage 1201
  `fixed_claim_incidence_concentrated` at face `F`, cushion `E`:
  exhaustion; lender leg = Stage 807 `shortfall F (R s)`, positive
  exactly on `defaults F R`; borrower leg ≤ `E`; flip point `F / α`
  against an equity share `α`, with the fixed-claim payoff identified
  as Stage 1291 `debtPayoff`.
- `both_exhaust_same_loss` (pathwise, then in expectation): statewise
  totals coincide across arms; expected bearer incidence sums to
  expected loss under every supplied law in each arm (Stage 1201
  `incidence_exhausts`).
- `equal_value_calibration` (in expectation): an ownership share
  `α ∈ [0, 1]` pays the same expected amount as the debt payoff
  (Stage 807 `equal_value`), so incidence profiles are compared at
  equal expected payment.
- `concentration_first_loss` (pathwise): borrower debt incidence
  `min L E` weakly above borrower equity incidence `E / (E + F) * L`,
  lender weakly below outside owners (Stage 361
  `debt_shifts_to_entrepreneur`); strict for `0 < L < E + F`; loss
  at/below cushion all on borrower; loss at/above cushion wipes the
  borrower out exactly.
- `seniority_assigns_not_reduces` (pathwise): Stage 1291 extended
  waterfall exhausts; under shortfall not every leg is paid in full
  and shortfalls sum to the total (Stage 1214
  `priority_not_elimination`).

## NEGATIVE

- `incidence_not_elimination_regimes`: neither arm's total falls
  below the loss in any state; caps summing below the loss are
  incompatible with exhaustion. Debt reallocates, never reduces
  (Stage 1201 `incidence_not_elimination` transported).
- `equal_expected_not_equal_risk_regimes`: flat vs spread profiles
  with equal means are ranked strictly by every strictly concave
  utility; the equal-expected-payment comparison must not be run on
  means alone (Stage 1201 transported).

## Witness (computed)

`F = 3/2`, `E = 1/2`, capital `2`; receipts `![1, 2]` before the
shock, `![1/2, 2]` after; owners `![1/2, 1/2]`. Bad-state loss
`3/2`, good-state loss `0`. R0 bad state: `3/4 + 3/4` pro rata.
R1 bad state: borrower `1/2` (whole cushion), lender shortfall `1`;
bad state is the unique default state; largest bearer `1` (R1)
against `3/4` (R0). Expected loss under the equal law `3/4`, both
arms. Note: the design sketch's lender shortfall `1/2` does not
survive the arithmetic at these numbers — `max (F - R) 0 =
max (3/2 - 1/2) 0 = 1`; the computed value is used.

## Supplied vs derived

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Receipts | Supplied |  |
| Face | Supplied |  |
| Cushion | Supplied |  |
| Shares | Supplied |  |
| Law | Supplied |  |
| Incidence | Derived |  |
| Exhaustion | Derived |  |
| Concentration | Derived |  |
| Equilibrium, rate formation, collateral (1295), welfare ranking (1299) | Not claimed |  |
| Equal-value share | Calibration | Not an equilibrium object |
| Cascades | Not claimed here | Cascades are 1298 |

## Risks

Not compiled (no oleans for the import chain locally; CI is first
compiler, and `DebtContractPrimitive` is itself a draft). Fix-forward
spots: anonymous-constructor projection indices into Stage 1201
bundles (`.2.2.2.2.2.1` etc., checked against the landed statement);
`show` defeq unfoldings of `r0Incidence`/`equityIncidence` in
`r0_pro_rata`; `Finset.sum_mul` direction; matrix-entry `norm_num`
in the witness; `simp [ShockIncidence.defaults]` membership goals;
unused-import lint (all five imports cited by qualified name).

## Backfill pair

- `witness_both_exhaust_backfill`: headline
  `both_exhaust_same_loss` applied by name at face `3/2`,
  cushion `1/2`, receipts `![1/2, 2]`, shares and law
  `![1/2, 1/2]`.
- `negative_both_exhaust_without_hw1_backfill`: NEGATIVE
  dropping the named hypothesis `hw1` (shares sum to one) on
  the same face/cushion/receipts with shares `![1/4, 1/4]`:
  `hw0` kept, bad-state R0 total `3/4`, not the loss `3/2`.
- Additions only; label stays PARTIAL, no weakening or upgrade.
  Declaration count above is now 14. Not compiled in this
  round; CI is the verdict.
