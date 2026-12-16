# Stage 822 — WelfareObjective (the welfare objective, and the test that maximises it)

Status: PROVED

File: [`formal/WelfareObjective.lean`](../../formal/WelfareObjective.lean) (5 theorems; imports ChosenContributions, EvidenceMechanism). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 5 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

Before this stage no welfare objective was specified. It is now stated: the utilitarian sum of members' utilities
(819), with the fund's return `R(σ) = 1 + n(σ)/S*`, `n(σ)` the expected net productive inflow under test `σ`.

## Proved

- **(i) `utility_mono`, `R_mono`.** Each member's utility at its chosen contribution rises with the return, and the
  return rises with `n`.
- **(ii) `every_member_prefers`.** Among the tests that stop false claims, the 821 test `σ*` gives every member at least
  the utility of any other such test: it is Pareto-best, not only utilitarian-best.
- **(iii) `welfare_max`.** So `σ*` maximises the utilitarian sum.
- **(iv) `welfare_equilibrium`.** At `σ*` with `n ≥ 0`, every member also does at least as well as with storage.

## Not claimed

- The objective is stated, not derived; one that weighs the seller or outsiders may choose differently.
- Optimality only within the stated family (test family, fair shares, steady state).
