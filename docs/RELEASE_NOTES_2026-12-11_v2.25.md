# Release notes: 11 December 2026 (v2.25)

Extends v2.24 (749 modules, 5,212 audited declarations) with Stages 907–918 (12 modules, 63 audited
declarations). No earlier module is changed.

- Modules: 761 (was 749). Audited declarations: 5,275 (was 5,212).
- The new modules build with 0 errors and 0 warnings, no `sorryAx`, and every audited declaration
  depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Why this release

Reviewers of v2.24 pointed out that the joint path of Stage 885 uses the unconstrained saving step:
every household saves the fraction `β` of its wealth, and nothing stops wealth from going negative.
This release imposes the no-borrowing limit `a_t ≥ 0`, derives saving from each household's
problem, and derives the ownership path from those choices. It also settles uniqueness of the
unconstrained resting point for any number of households and any patience.

## What is new

| Area | What is proved | Stages |
|---|---|---|
| Saving with no borrowing | An Euler-inequality test for optimality with the limit imposed (`kkt_bound`, `kkt_optimal`); consuming the grant is optimal when grants grow at least at `β R` (`hand_to_mouth_optimal`), or grow at `γ` with `β R ≤ 1 + γ` (`growing_grant_hand_to_mouth`); wealth above the grant is spent down by an explicit one-date plan (`spend_down_optimal`, `explicit_saving`) | 907, 913, 915 |
| Who holds capital | At a stationary point a capital holder must have `β R = 1` (`stationary_forces_rate`); the most patient household holds all capital and the others consume their grants, each plan optimal (`stationary_ownership`) | 908 |
| The return from production | With output `A K^α`, the stock `K*` with `β R(K*) = 1` exists and is unique (`golden_rule`, `golden_unique`); the stationary state holds at the return set by production (`production_stationary`) | 916, 917 |
| Ownership from constrained choices | The share path under any saving fractions, including zero, keeps the floor (`floor_any_saving`); with one saver it is constant from date 1, the saver above the floor and every other household exactly on it (`single_saver_path`, `saver_share`, `other_share`); joined with the optimal plans in one statement (`constrained_joint_state`) | 909, 910 |
| The unconstrained resting point | Unique for any number of households and any patience (`stationary_unique`), with the closed form `s_i = c B / ((1 + γ) B - (1 + λγ) β_i)`; equal shares at rest exactly when patience is equal (`resting_equal_iff`); more patient, larger share (`strict_patience_order`) | 911, 912 |
| What the limit changes | Every unconstrained resting share is strictly above the floor; under the limit each non-saver sits exactly on it (`constraint_lowers_shares`); the capital holder's welfare is strictly above a hand-to-mouth household's at the same patience (`holder_gap`) | 914, 918 |

## Qualification of v2.24

"The joint path is solved" in v2.24 refers to the unconstrained saving step. With the borrowing
limit, the results are the ones above: the stationary state, the single-saver path and the
one-date spend-down.

## Not claimed

- Convergence of the unconstrained joint path with unequal patience and three or more households
  (uniqueness is now proved).
- Under no borrowing: ties at top patience, several savers with different patience, spend-down
  plans longer than one date, and convergence from arbitrary starting wealth.
- Grants equal to wages from production; depreciation.
- That patience differences are fair or unfair; the model shows the mechanics.
