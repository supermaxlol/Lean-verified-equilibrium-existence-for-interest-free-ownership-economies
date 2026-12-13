# Stage 1082: CoalitionBargaining (coalitions and bargaining)

File: [`formal/CoalitionBargaining.lean`](../../formal/CoalitionBargaining.lean) (4 audited declarations; imports Mathlib, `NashBargaining`, `OwnershipFundCore`, `EquilibriumCore`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `nash_split_best`, `nash_split_unique`: the even split of the surplus above disagreement payoffs is the unique maximiser of the Nash product.
* `nash_split_ir`: each party gets at least its disagreement payoff when the surplus covers both.
* `outside_option_helps`: a better outside option raises a party's share by half the improvement.

**Built on.** Stages 247 (`nash_247`), 863 (`core_efficient_863`, `core_rational_863`), 265 (`not_blocked_265`).

Status: **PROVED**.

## Not claimed

New bargaining results for more than two parties.
