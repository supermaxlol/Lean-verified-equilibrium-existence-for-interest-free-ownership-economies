# Stage 1080: ControlRights (control versus financial rights)

File: [`formal/ControlRights.lean`](../../formal/ControlRights.lean) (4 audited declarations; imports Mathlib, `OwnerControl`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `aligned_iff`: with a positive cash-flow share and no private benefit, the controller acts exactly when value rises.
* `wedge_destroys` (NEGATIVE): when the private benefit exceeds the controller's share of the loss, a value-destroying action is taken.
* `outside_loss`, `no_stake_follows_benefit`: outside holders bear `(1 - s)` of the loss; a controller with no stake follows private benefit alone.

**Built on.** Stage 496 (`share_vote_496`, `no_stake_496`, `majority_496`).

Status: **PROVED**.

## Not claimed

Contracts on the private benefit, or several controllers.
