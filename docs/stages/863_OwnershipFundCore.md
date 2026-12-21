# Stage 863 — OwnershipFundCore (cooperative Core stability, Shapley value, and Contribution-Based Allocation)

Status: PROVED

File: [`formal/OwnershipFundCore.lean`](../../formal/OwnershipFundCore.lean) (9 audited declarations; imports Mathlib; ported and adapted from `PaperLib.GameTheory.{CooperativeCore,ShapleyValue,EquitableAllocation}`, The PaperLib contributors, Apache 2.0 license, with mutual-fund Core bridges). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Formalises multi-member coalition-proof stability (Gillies' Core), efficient symmetric surplus attribution (Shapley value), and minimum-spread Contribution-Based Allocation (CBA) for mutual-protection ownership funds.

## Proved

- **Cooperative Core, Shapley value, and CBA existence** (`nonempty_coreSet_of_isSupermodularGame`, `isEfficient_shapleyValue`, `shapleyValue_eq_of_symmetric`, `exists_isCBAFeasible_iff_coreSet_nonempty`, `exists_isCBAOptimal_of_singleton_nonneg`).
- **Supermodular mutual-fund bridge (`supermodular_fund_core_shapley_cba`)**: proves convex compact nonempty Core (immune to every seceding sub-coalition), efficient Shapley value, and existence of a spread-minimising CBA-optimal core allocation for every grounded supermodular fund game with nonnegative standalone values and positive contribution weights.
- **Sharp governance limit (`majority_blocking_empty_core_limit`)**: without supermodularity, the grounded 3-member majority game has empty Core (`coreSet majorityGame3 = ∅`).

## Not claimed

- Nonempty Core for arbitrary non-supermodular or majority-voting surplus rules.

## Witness and NEGATIVE (backfill)

Added in this backfill round: `supermodular_fund_core_shapley_cba_witness` applies `supermodular_fund_core_shapley_cba` by name at `ι = Fin 3`, additive worth `v S = (S.card : ℝ)`, weights `w = fun _ => 1`; `supermodular_fund_core_shapley_cba_NEGATIVE` is the same three-member framework and weights, retaining groundedness `hg`, weight positivity `hw` and nonnegative standalone values `hsingle`, dropping the single named hypothesis `hsm : IsSupermodularGame v` (`v = majorityGame3`), where Core nonemptiness fails (`coreSet majorityGame3 = ∅`). The pre-existing `majority_blocking_empty_core_limit` already recorded that empty-Core boundary, but no concrete witness applying the bridge headline by name was in-file. Qualified `#print axioms` lines were added for both new declarations (audited count 7 → 9). No existing statement was weakened or changed. **Label mismatch flagged:** the formal header carries no `Status:` label, so the note label **PROVED** cannot be aligned to a formal-header label; it is left unchanged and not upgraded.
