# Stage 1084: UnilateralControl (mechanisms against unilateral control)

File: [`formal/UnilateralControl.lean`](../../formal/UnilateralControl.lean) (3 audited declarations; imports Mathlib, `VotingPower`, `GrantKeepsEveryone`, `ShareFloor`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `no_dictator_of_bound`: if no weight exceeds the quota, no member decides alone.
* `cap_blocks`: a vote cap no larger than the quota times the counted total leaves no member decisive alone.
* `cap_dictator_contrast` (NEGATIVE without the cap): a member above the quota decides alone.

**Built on.** Stages 1081 (`quota_proper_1081`), 904 (`floor_pos_904`, `not_vanish_904`), 781 (`share_floor_781`).

Status: **PROVED**.

## Not claimed

That caps cannot be evaded by splitting holdings among nominees.
