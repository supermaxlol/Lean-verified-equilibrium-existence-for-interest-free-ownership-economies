# Stage 416: several creditors with legal priority

Status: PROVED

File: [`formal/CreditorPriority.lean`](../../formal/CreditorPriority.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 11 declarations with qualified `#print axioms` lines (9 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)).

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

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_both_funded` applies `both_funded` to `πx`/`Rx` with senior cost `2`, junior cost `3` (total `5 ≤ 6`), and `markups` identifies both markups with tranche expected write-offs.
* NEGATIVE: `both_funded_NEGATIVE` drops `hcap : cs + cj ≤ ∑ s, π s * R s` in the same example with costs `2` and `5` (total `7 > 6`): the junior tranche cannot be funded once the senior is paid (`junior_rationed`).
* Composition: The witness composes stage-412 pricing on the residual capacity; that residual composition is the stage's content.
* Hollow test: Both tranche prices are derived; costs and capacities are supplied. Label unchanged: PROVED.
