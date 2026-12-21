# Stage 900 — CreditClosesGap (interest-free credit closes the gap)

Status: **PARTIAL** (relabelled from PROVED: the headline leans on a supplied input listed in this line). Credit enters only as added cash. Repayment at face value is assumed. Supplier, risk and interest bearing credit are not modelled.

File: [`formal/CreditClosesGap.lean`](../../formal/CreditClosesGap.lean) (7 audited declarations; imports Mathlib, `CashTransferFormula`). Status: **not compiled in this backfill evidence; no CI verdict**.

Label check (backfill): the formal header carries no PROVED/PARTIAL/NEGATIVE label, so the note label **PARTIAL** above is retained unchanged and flagged as a header/note mismatch; it is not upgraded.

Stage 894 left borrowing to bid open. Here bidders may add an interest-free credit line `B ≥ 0`
to their cash `C`. The credit is repaid at face value, so it changes nothing else in the model.

* `credit_closes`: if `C + B ≥ λγ p*`, the price is `p*` and nobody gains at holders' expense.
* `min_credit_suffices`: the credit `B* = max 0 (λγ p* - C)` is enough.
* `less_credit_fails`: any smaller credit leaves the price strictly below `p*`.
* `credit_shrinks_transfer`: while short, each extra unit of credit lowers the transfer.

So `B*` is the exact credit needed to remove the shortfall transfer.

## Not claimed

Credit that charges interest; who supplies the credit and at what risk.

## Backfill witness and NEGATIVE

`credit_closes_witness` applies `credit_closes` by name at `V0 = 3`, `γ = 1`, `lam = 1 / 2`, `C = 1 / 2`, `B = 1 / 2`. `credit_closes_NEGATIVE` drops the single named hypothesis `hCB` in the same model with `B = 0`, where `less_credit_fails` keeps the price strictly below `pstar`. No existing statement was changed or weakened. Not compiled in this evidence; no CI verdict.
