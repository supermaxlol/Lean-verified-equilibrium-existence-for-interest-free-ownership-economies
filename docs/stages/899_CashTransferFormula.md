# Stage 899 — CashTransferFormula (the size of the cash-shortfall transfer)

Status: **PARTIAL** (relabelled from PROVED: the headline leans on a supplied input listed in this line). Exact transfer formula at supplied cash. The source of cash is not modelled.

File: [`formal/CashTransferFormula.lean`](../../formal/CashTransferFormula.lean) (6 audited declarations; imports Mathlib, `ZeroSumShortfall`). Status: **not compiled in this backfill evidence; no CI verdict**.

Label check (backfill): the formal header carries no PROVED/PARTIAL/NEGATIVE label, so the note label **PARTIAL** above is retained unchanged and flagged as a header/note mismatch; it is not upgraded. Witness and NEGATIVE were already in-file (`transfer_witness_composition`, `transfer_formula_without_shortness_NEGATIVE`); no formal edit in this round, count corrected 4 → 6.

Stage 895 showed a cash shortfall is a pure transfer from holders to buyers. Here we give its
size as a function of the bidders' cash `C`. Write `D = 1 + (1 - λ)γ`.

* `transfer_linear`: when cash is short, the transfer is `D (λγ p* - C) / (1 + γ)`.
  It falls linearly in `C` and reaches zero exactly where cash stops being short.
* `transfer_antitone`: more cash means a smaller transfer.
* `transfer_le_max`: the transfer never exceeds `D λγ p* / (1 + γ)`.
* `max_eq`: that ceiling equals `λγ V₀ / (1 + γ)`, the whole value of the sold units at a zero
  price.

## Not claimed

Any account of where the cash comes from.

## Batch H 600 to 899

transfer_witness_composition applies transfer_linear, transfer_antitone, max_eq and Stage 895 holders_loss_eq_buyer_gain. transfer_formula_without_shortness_NEGATIVE drops cash shortness in the same model and composes Stage 894 cash_enough.
