# Complete core with CRRA owners (reversal 6)

Module: `CompleteLoopCRRA.lean`. Label: **PROVED** on the complete core at a constant return.
Author: Shehzad Ahmed.

Reversed choice: log utility only. Each owner has curvature `σ_i > 0` and saves
`s_i = (β_i g^(1-σ_i))^(1/σ_i)` of wealth (Stage 1178 `savingShare`).

| Result | Content |
| --- | --- |
| `crra_owner_choice` | Saving `s` attains the CRRA Bellman value `A* W^(1-σ)/(1-σ)`; no saving fraction in `(0,1)` does better (Stage 768 `T_hom`, `next_Astar`). |
| `crra_loop_closes` | The complete core at saving fractions `s` (`crraPar`): every `CompleteLoopCore` conclusion, unique joint fixed point, `0 < s_i < 1`, log owners keep `β_i`, positive consumption, CRRA optimality, CRRA Euler equation every date. Ownership goes to the largest `s_i`. |
| `crra_witness` | Patience `1/4, 1/2`, curvature `2, 1`, `g = 1`: both save half. |
| `crra_fails_without_kappa_bound` | Drops `β g^(1-σ) < 1`: `s = 1`, consumption zero. |
| `log_rule_breaks_crra_euler_NEGATIVE` | Old choice: the log rule breaks the Euler equation when `σ ≠ 1`, `β g ≠ 1`. |

Not built: CRRA with a changing return (production core).
