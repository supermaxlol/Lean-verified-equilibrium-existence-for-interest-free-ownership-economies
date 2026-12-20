# Stage 861 — AverageRewardReserveControl (undiscounted average-reward Bellman span contractions for reserve control)

Status: PROVED

File: [`formal/AverageRewardReserveControl.lean`](../../formal/AverageRewardReserveControl.lean) (6 audited declarations; imports Mathlib; ported and adapted from `PaperLib.Control.MarkovDecision.SpanContraction`, The PaperLib contributors, Apache 2.0 license, with undiscounted reserve-control bridges). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Extends Stage 736 (`InfiniteHorizon`, discounted `β < 1` Bellman contractions) to undiscounted (`β = 1`) long-run average-reward reserve management via the Dobrushin / minorization span-seminorm contraction.

## Proved

- **Relative Bellman span-seminorm contraction and fixed-point existence** (`spanSeminorm_relBellmanOp_sub_le`, `exists_relBellmanOp_fixedPt_of_iterates`, `exists_relBellmanOp_fixedPt_of_nullMeasurable`).
- **Sharp non-minorized boundary** (`exists_bool_nonminorized_swap_noncontractive`): explicit 2-state swap kernel failing minorization where the relative Bellman operator is non-contractive.
- **Undiscounted reserve ACOE bridges** (`undiscounted_reserve_acoe_solution`, `two_regime_reserve_acoe_and_boundary`): derive an exact average-cost optimality equation (ACOE) relative value function under uniform kernel minorization and contrast the minorized two-regime contraction against the non-minorized periodic boundary.

## Not claimed

- Average-reward optimality without uniform Doeblin minorization or ergodicity.

## Witness and NEGATIVE (backfill)

Witness and NEGATIVE were already present in the formal file, so no formal change was made in this round, and there is no separate `Witness861` module. `two_regime_reserve_acoe_and_boundary` is the concrete 2-regime witness bundled with its sharp non-minorized boundary, and `exists_bool_nonminorized_swap_noncontractive` / `exists_bool_nonminorized_id_noncontractive` are the NEGATIVE companions (dropping minorization). **Label mismatch flagged:** the formal header carries no `Status:` label, so the note label **PROVED** cannot be aligned to a formal-header label; it is left unchanged and not upgraded.
