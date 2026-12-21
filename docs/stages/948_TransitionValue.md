# Stage 948: TransitionValue (the transition path is optimal)

Status: PROVED

File: [`formal/TransitionValue.lean`](../../formal/TransitionValue.lean) (5 audited declarations; imports Mathlib, `TransitionOptimal`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

* `log_cons`: `log c_t = log ((1 - α β) A) + α log K_t`.
* `value`: discounted log utility along the path converges, to
  `V = a / (1 - β) + α g / (1 - α β)`, where `a = log ((1 - α β) A) + α log K*` and
  `g = log K_0 - log K*`. So the value is affine in `log K_0` with slope `α / (1 - α β)`.
* `optimal`: if another feasible path from the same `K_0` has discounted log utility converging to
  `U'`, then `U' ≤ V`.

Together with Stages 945 and 946: from any starting capital, the reinvestment policy `K_{t+1} =
α β A K_t^α` is optimal for a log-utility planner with full depreciation, clears goods at every
date, and converges to the stationary stock.

## Not claimed

Depreciation below one, several households, and paths whose utility sums do not converge.

## Backfill witness and NEGATIVE

- Check-first: no witness/NEGATIVE was in file. Added `optimal_witness`, applying `optimal` by name at `α = 1/2`, `A = 2`, `β = 1/2`, `K0 = 1`, with the alternative path the transition path itself and `U'` its value from `value`.
- Added `optimal_NEGATIVE`, dropping the single named hypothesis `hβ1` (`β < 1`) in the same model with `β = 2`, constant feasible path `kk = fun _ => 1` and `U' = 0`; the value expression is then `-(1/2) * log 4 < 0`, so `U' ≤ V` fails.
- Audited count 3 → 5, with qualified `#print axioms` lines for both new declarations. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
