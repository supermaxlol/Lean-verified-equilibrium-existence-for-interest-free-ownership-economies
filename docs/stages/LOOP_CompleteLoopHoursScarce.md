# One best split of the levy when compute is scarce

Module: `CompleteLoopHoursScarce.lean`. Label: **PROVED** for the ballot's part. Whole paths with voted splits stay **OPEN**.
Author: Shehzad Ahmed.

`CompleteLoopHoursVote` shows that payoffs over the split of the levy can have two peaks. This module shows that with scarce
compute every household has one best split, and gives the slope that the ballot limit of the votes branch asks for.

| Result | Content |
| --- | --- |
| `best_split`, `bestS_cont` | One best split for every mix of claims and labour, in closed form. It holds neither capital, capacity nor coming prices, and moves continuously with both shares. |
| `gain_sign` | A household gains from a change only if its slope `slopeS` points that way. |
| `ballot_limit_scarce`, `smoothed_votes_settle` | The limit of smoothed votes is unbeaten with chosen hours, and such limits exist at any data. The median household may change along the way. |
| `decider_split`, `bestS_owner` | A household that is decisive alone gets its best split. For an owner without labour it is one number on every path. |
| `binds_of_le`, `slack_of_ge`, `scarce_box`, `demS_scale`, `scarce_lasts` | When compute is scarce, on a box and from date to date. |
| `scarce_witness` | Three households with best splits of one quarter, three quarters and one. |
| `owner_jumps_NEGATIVE` | Drop scarcity at every split. The owner's best split then jumps and no continuous choice exists. |
| `claim_votes_jump_NEGATIVE` | With votes by claims the voted split can jump even under scarcity, where the majority of claims changes hands. |

## Limits

- **OPEN:** the fixed point on the tree, scarcity on primitives, and an economy with no path of voted splits.
- The levy is below labour's share and below capital's and compute's together. The levy by labour share is small enough.
- Claims are not negative. Levy, claims and prices are given at the vote.
