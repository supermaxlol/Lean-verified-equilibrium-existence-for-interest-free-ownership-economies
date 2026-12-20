# Stage 411: protection pricing, moral hazard, verification

Status: PROVED

File: [`formal/ProtectionIncentives.lean`](../../formal/ProtectionIncentives.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 11 declarations with qualified `#print axioms` lines (9 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)).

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

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_ic_iff_le_max` applies `ic_iff_le_max` to `example_risk` at coverage `1/2`, contribution `1/10`: maximal IC coverage `1/2`, effort weakly chosen, retained share `1/2`, fair contribution `1/2`.
* NEGATIVE: `ic_iff_le_max_NEGATIVE` drops the bound `α ≤ maxCoverage R` in the same risk at full coverage `α = 1`: `1 ≤ 1/2` fails and effort is not chosen (`full_coverage_moral_hazard`).
* Composition: Composition is within the stage: the witness uses the IC characterisation plus `example_max_coverage`; no earlier-stage theorem is composed, so cross-stage composition is OPEN.
* Hollow test: Effort choice at the bound is derived from the cost comparison, not supplied. Label unchanged: PROVED.
