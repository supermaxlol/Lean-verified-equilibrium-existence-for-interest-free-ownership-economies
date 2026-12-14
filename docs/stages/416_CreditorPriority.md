# Stage 416: several creditors with legal priority

Status: PROVED

File: [`formal/CreditorPriority.lean`](../../formal/CreditorPriority.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 9 clean audits).

## Question
Stage 412 had one trade creditor. With a senior and a junior creditor under absolute
priority, who bears write-offs, and does priority ration the junior?

## Results
- `total_paid`: per state, the two together receive `min R (Ps + Pj)`. Priority reallocates
  payments; it does not change the total.
- `absolute_priority`: the junior receives something only in states where the senior is paid
  in full.
- `split_identity`: senior expected receipts + expected residual = expected capacity.
- `both_funded` / `junior_rationed`: competitive prices for both tranches exist iff
  `cs + cj ≤ E[R]` (taking the senior at its zero-profit price). Priority alone does not ration
  the junior.
- `markups`: each tranche's markup equals its own expected write-off.
- Example: states 12 / 0 with probability 1/2 each, `cs = 2`, `cj = 3`. Then `Ps = 4` and
  `Pj = 6`, with expected write-offs of 2 and 3.

## Not proved
- Legal enforceability of priority.
- More than two classes, or pro-rata sharing within a class.
- Risk-averse creditors, strategic default, renegotiation.
- Debt-like trade credit is modelled here, not ruled out.
