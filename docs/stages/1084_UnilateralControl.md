# Stage 1084: UnilateralControl (mechanisms against unilateral control)

File: [`formal/UnilateralControl.lean`](../../formal/UnilateralControl.lean) (6 audited declarations; imports Mathlib, `VotingPower`, `GrantKeepsEveryone`, `ShareFloor`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

**Results.**

* `no_dictator_of_bound`: if no weight exceeds the quota, no member decides alone.
* `cap_blocks`: a vote cap no larger than the quota times the counted total leaves no member decisive alone.
* `cap_dictator_contrast` (NEGATIVE without the cap): a member above the quota decides alone.

* `cap_quota_composition`: `cap_blocks` composed with Stage 1081's `quota_proper_1081` at the capped weights, applied in the proof; witness weights `![10, 1, 1]` capped at `2`, quota `1/2`; NEGATIVE drops `hq` (quota `1/4`, four weights of `2`) and two disjoint coalitions are both decisive. `floor_pos_904`, `not_vanish_904` and `share_floor_781` remain aliases not used in proofs.

**Built on.** Stages 1081 (`quota_proper_1081`), 904 (`floor_pos_904`, `not_vanish_904`), 781 (`share_floor_781`).

Status: the formal header states no PROVED/PARTIAL label (that caps cannot be evaded by splitting holdings among nominees is not claimed there). Label mismatch flagged: this note previously said **PROVED**, which has no counterpart in the formal header; no label is upgraded or asserted beyond the header. Witness and NEGATIVE were already in-file (`cap_quota_composition_witness`, applying `cap_quota_composition` by name at weights `![10, 1, 1]` capped at `2`, quota `1 / 2`, and `cap_quota_composition_NEGATIVE`, dropping the named hypothesis `hq` (`1 / 2 ≤ q`) at quota `1 / 4` while `hκ`, `hw` and disjointness still hold; `cap_dictator_contrast` is the in-header NEGATIVE without the cap), so this round changed only this note (label alignment; count verified 6).

## Not claimed

That caps cannot be evaded by splitting holdings among nominees.
