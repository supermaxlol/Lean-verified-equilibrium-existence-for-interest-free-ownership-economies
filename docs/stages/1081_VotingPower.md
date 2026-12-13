# Stage 1081: VotingPower (voting power rules)

File: [`formal/VotingPower.lean`](../../formal/VotingPower.lean) (4 audited declarations; imports Mathlib, `MedianStrategyProof`, `HalfWeightTie`, `ShareWeightedVoting`, `SincereVoting`, `TieRule`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `quota_proper`: with quota at least one half, two disjoint coalitions are never both decisive.
* `single_decisive_iff`: one member decides alone exactly when its weight exceeds the quota.
* `complement_blocks`, `decisive_mono`: a coalition that is not a majority leaves at least half to the rest; adding members keeps a coalition decisive.

**Built on.** Stages 755 (`median_strategyproof_755`), 773 (`tie_needed_773`), 891 (`share_rule_891`), 890 (`rule_frozen_890`), 667 (`lowest_undefeated_667`).

Status: **PROVED**.

## Not claimed

Power indices (Shapley-Shubik, Banzhaf).
