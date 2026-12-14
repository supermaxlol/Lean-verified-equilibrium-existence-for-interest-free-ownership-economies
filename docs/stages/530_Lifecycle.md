# Stage 530: Lifecycle

Status: PROVED

File: [`formal/Lifecycle.lean`](../../formal/Lifecycle.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

The steps inside one period, with escrow.

State within a period: household cash `h`, escrow `e`, firm cash `f`, paid-out expenses `x` (held by suppliers and
workers). Steps:
1. `deposit d`: households move `d i` into escrow.
2. `release`: if the project's condition holds, escrow moves to the firm; otherwise it is refunded.
3. `spend q`: the firm pays expenses `q ≤ f`.
4. `settle r`: revenue `r ≥ 0` arrives from outside and, with what is left in the firm, is paid back to households
   by shares `σ`.

(i) `deposit_conserves`, `release_conserves`, `spend_conserves`: steps 1–3 keep the total `∑h + e + f + x`.
(ii) `settle_total`: step 4 raises the total by exactly the revenue `r`.
(iii) `refund_exact`: if the condition fails, each household gets back exactly what it deposited.
(iv) `nonneg_*`: every step keeps all balances nonnegative under its stated limits.
(v) `cycle_total`: over the whole period the total rises by exactly `r`.

Limits: one project, one escrow, a yes/no condition; the condition's truth comes from outside (see stage 532).
