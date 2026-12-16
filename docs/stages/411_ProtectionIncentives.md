# Stage 411 (draft): protection pricing, moral hazard, verification

Status: PROVED

File: [`formal/ProtectionIncentives.lean`](../../formal/ProtectionIncentives.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 9 clean audits).

## Model
A member faces a loss `L` with probability `p e`, where effort `e` lowers the probability (`p 1 < p 0`) and costs `κ > 0`. The pool covers a fraction `α` of the loss. Members are risk-neutral, so the model isolates incentives.

## Results
- `full_coverage_moral_hazard`: with full coverage and a contribution that does not depend on effort, shirking is strictly better.
- `effort_iff`, `ic_iff_le_max`, `retained_share_pos`: effort is chosen iff `κ ≤ (p 0 − p 1)(1 − α) L`. Equivalently, `α ≤ α* = 1 − κ/((p 0 − p 1) L)`. The member must keep a strictly positive share of every loss, so these conditions say who bears the retained part of losses.
- `fair_balances`, `pool_balances`: with the contribution `p 1 · α · L`, each member's contribution equals its expected payout, so the pool balances in expectation.
- `verified_effort_iff`, `verified_full_first_best`: when effort is verified and the contribution is priced on it, effort is chosen iff it is efficient, at every coverage including full. Full coverage then gives the first-best cost `p 1 L + κ`.
- Example: `L = 10`, probabilities 3/10 and 1/10, `κ = 1`. Then `α* = 1/2`, and with verification, full coverage and effort coexist.

## Limits
Not modelled:
- risk aversion and optimal partial coverage;
- correlated losses;
- realised-path solvency (that is the accepted `FundedProtection`);
- the cost or feasibility of verification in practice.
