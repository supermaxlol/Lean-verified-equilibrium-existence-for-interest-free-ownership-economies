# Stage 319: The Border–Sobel program with repayments chosen

Status: PARTIAL

Lean 4.35 + Mathlib. 15 declarations with qualified `#print axioms` lines (13 previously audited, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; the 2 witness/NEGATIVE declarations below are drafted and pending CI verification).
File: `formal/BorderSobelJoint.lean`. Extends stage 315.

## Results
* `reduce`: in any feasible scheme (repayments ≤ output, truth-telling, lender breaks even after audit cost), the audits can be replaced by stage 315's `astar` at no higher cost. The joint problem reduces to choosing R alone.
* `astar_zero_iff`: a repayment schedule needs no audits iff it is flat.
* `audit_free_iff`: an audit-free feasible scheme exists iff every state's output covers the principal I. Otherwise every feasible scheme has positive expected audit cost.
* `two_state_lower`, `two_state_optimum`: with two states the optimum is solved in closed form:
  - the bottom state repays all its output;
  - the top report is never audited;
  - the bottom report is audited with probability a* = (I − yL)/(pH(yH − yL) − c·pL) ≤ 1;
  - no feasible scheme has lower expected audit cost.
* The audit-rule lemmas are restated from stage 315: `g_nonneg`, `g_le_one`, `pair_iff`, `astar_nonneg`, `astar_le_one`, `ic_iff`, `astar_ic`, `top_no_audit`.

## Honest limits
The closed form covers two states. For general finite S, Border–Sobel's theorem that the optimal repayment rises with output is **not** proved, and neither is existence of an optimum. Maximal penalty and audit commitment are assumed.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage319_witness_two_state_optimum` applies the headline `two_state_optimum` at `pL = pH = 1/2`, `c = 1`, `yL = 0`, `yH = 4`, `I = 1`, so the bottom audit probability is `(1 - 0) / ((1/2)(4 - 0) - 1(1/2)) = 2/3`; the conclusion includes feasibility of that scheme and optimality against every competing scheme.
* NEGATIVE: `stage319_negative_drop_hc` drops the named hypothesis `hc : 0 < c` of `audit_free_iff` in the same two-state model, retaining `π = ![1/2, 1/2]` strictly positive and summing to 1 and `0 ≤ I = 1`, but with `c = 0` and `y = ![0, 2]`: repayments `R = ![0, 2]` with audits `a = ![1, 0]` are feasible at cost 0 because audits are free, yet state 0 has output `0 < I`, so the equivalence fails.
* Hollow test: the witness conclusion is the feasibility-plus-optimality conjunction at the stated values, not a supplied hypothesis; the NEGATIVE exhibits a feasible zero-cost scheme and a state below the principal, so the equivalence itself fails.
* Composition: OPEN. Neither declaration composes the two-state optimum with a general-`S` optimum, existence of an optimum, or monotonicity of optimal repayments. Label unchanged: PARTIAL, with the honest limits above.
