# Stage 720 — SupplierFee

Status: PARTIAL

File: [`formal/SupplierFee.lean`](../../formal/SupplierFee.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 2 linter warnings, not errors).

C6 remainder: the supplier's own household problem (699's open item).

## Results
1. `g_mono`, `g_le_full`: the supplier's expected log wealth `Σ π_s log(W0 − c + min(n_s, f))` rises with the fee and is capped at the full-pass-through value.
2. `fee_needs`: a log-break-even fee requires `log W0 ≤ Σ π_s log(W0 − c + n_s)`.
3. `fee_exists`: under that condition a fee `f ∈ [0, Σ n]` with expected log wealth exactly `log W0` exists (intermediate value theorem).

## Batch H 600 to 899

fee_witness_composition applies fee_exists and fee_needs in a one-state supplier model. no_acceptable_fee_without_payoff_NEGATIVE drops positive payoff in the same model.

Label aligned to the file header: PARTIAL (this note previously said PROVED; mismatch flagged, no label change in the formal file). Witness/NEGATIVE pair already present from Batch H; no backfill added this round.
