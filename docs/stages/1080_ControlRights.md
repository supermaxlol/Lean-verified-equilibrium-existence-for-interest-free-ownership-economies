# Stage 1080: ControlRights (control versus financial rights)

File: [`formal/ControlRights.lean`](../../formal/ControlRights.lean) (7 audited declarations; imports Mathlib, `OwnerControl`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `aligned_iff`: with a positive cash-flow share and no private benefit, the controller acts exactly when value rises.
* `wedge_destroys` (NEGATIVE): when `s * (-dV) < b`, the controller's gain is positive. No `dV < 0` is assumed, so value destruction is not concluded.
* `outside_loss`, `no_stake_follows_benefit`: outside holders bear `(1 - s)` of the loss; a controller with no stake follows private benefit alone.

* `aligned_no_stake_composition`: `aligned_iff` composed with Stage 496's `no_stake_496`, applied in the proof (not merely cited); witness at share `1 / 2` and value change `4`; NEGATIVE drops `0 < s` and alignment fails. PARTIAL integration: `share_vote_496` and `majority_496` remain aliases not used in proofs.

**Built on.** Stage 496 (`share_vote_496`, `no_stake_496`, `majority_496`).

Status: **PROVED**.

## Not claimed

Contracts on the private benefit, or several controllers.
