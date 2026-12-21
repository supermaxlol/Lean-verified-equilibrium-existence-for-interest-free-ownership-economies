# Stage 1081: VotingPower (voting power rules)

File: [`formal/VotingPower.lean`](../../formal/VotingPower.lean) (9 audited declarations; imports Mathlib, `MedianStrategyProof`, `HalfWeightTie`, `ShareWeightedVoting`, `SincereVoting`, `TieRule`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

**Results.**

* `quota_proper`: with quota at least one half, two disjoint coalitions are never both decisive.
* `single_decisive_iff`: one member decides alone exactly when its weight exceeds the quota.
* `complement_blocks`, `decisive_mono`: a coalition that is not a majority leaves at least half to the rest; adding members keeps a coalition decisive.

* `quota_tie_composition`: `quota_proper` composed with Stage 773's `tie_needed_773`, applied in the proof (not merely cited); witness at weights `![3, 1, 1]`, quota `1 / 2`; NEGATIVE drops `1 / 2 ≤ q` (quota `1 / 4`) and both singletons are decisive. PARTIAL integration: the Stage 755, 891, 890 and 667 aliases remain not used in proofs.

**Built on.** Stages 755 (`median_strategyproof_755`), 773 (`tie_needed_773`), 891 (`share_rule_891`), 890 (`rule_frozen_890`), 667 (`lowest_undefeated_667`).

Status: the formal header states no PROVED/PARTIAL label (power indices not computed; the composition is labelled PARTIAL integration in-file). Label mismatch flagged: this note previously said **PROVED**, which has no counterpart in the formal header; no label is upgraded or asserted beyond the header. Witness and NEGATIVE were already in-file (`witness_quota_proper`, applying `quota_proper` by name at weights `![3, 1, 1]`, quota `1 / 2`, and `quota_proper_NEGATIVE`, dropping the named hypothesis `hq` at quota `1 / 4` with weights `![2, 2]`; likewise `quota_tie_composition_witness` and `quota_tie_composition_NEGATIVE`), so this round changed only this note (label alignment; count corrected 7 to 9).

## Not claimed

Power indices (Shapley-Shubik, Banzhaf).
