# The less patient owner's part, with real risk

Module: `CompleteLoopLongShareRisk.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopLongShare.less_patient_vanishes` needs a certain future with financing open. Here the
future may be risky, financing may shut, and votes and levies go on as in the core.

## PROVED

- `compare_after`: at any node, a plan that nothing beats is compared with a plan that differs only
  from that node on. This is the tool for the rest.
- `compare_meals`: the same for meals alone, whatever plan is behind them. Plans with loans use it.
- `spends`: `CompleteLoopDebtOverhang.spends` at any node, not only at the first. A household with a
  best plan uses at least the part `1 - thrift` of all it has there. Here `thrift = (β (1 - δ) ^ (1 - σ)) ^ (1 / σ)`. Wages, shocks and closures
  are allowed.
- `odds_fall`: two owners who never work, of the same curvature, one less patient. At every node where the
  more patient one could save more, what the other saves over what it uses is at most the part
  `(β i / β j) ^ (1 / σ)` of the same number for the more patient one.
- `less_patient_vanishes_risk`: so the less patient owner's claims over the other's fall at a fixed rate along
  **every** history, not only on average. After a date that serves all histories its part of all claims is below any
  given number.
- `equal_patience_keeps`: with equal patience the split between two such owners never moves, after any
  history. So the gap in patience cannot be dropped.
- `risk_witness`: yearly numbers, a cut with chance `1/4` after every history, one worker and three owners.

## What this says

Owners who never work cannot use risk to make up for less patience. They face the same returns, and a risk on
returns moves both plans in the same way.

## Limits

- Labour, the ballot's limits and the voting rule are the same at every node here (`VInf.Plain`).
- Both owners never work. A household with wages that carry a risk of their own may save against it. For
  that household see `CompleteLoopRiskRunsOut`: it comes back to holding no claims, and may earn them back.
- Both have the same curvature. Different curvature is not treated here.
- The more patient owner meets `β (1 - δ) ^ (1 - σ) < 1`.
