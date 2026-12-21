# Stage 947: TransitionOptimal (no feasible path does better, horizon by horizon)

Status: PROVED

File: [`formal/TransitionOptimal.lean`](../../formal/TransitionOptimal.lean) (6 audited declarations; imports Mathlib, `TransitionEuler`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

Stage 946 showed that the transition path meets the Euler equation and transversality. This
stage proves that those conditions are enough to rule out any better path.

Take any other feasible path from the same start: `k'_0 = K_0`, `k'_t > 0`, and consumption
`c'_t = A k'_t^α - k'_{t+1} > 0` at every date.

* `rpow_concave`: `a^α ≤ b^α + α b^(α-1) (a - b)` for `a, b > 0`, `0 ≤ α ≤ 1`.
* `log_diff_le`: `log x - log y ≤ (x - y) / y`.
* `gain_bound`: for every horizon `T`,
  `∑_{t ≤ T} β^t (log c'_t - log c_t) ≤ -β^T (k'_{T+1} - K_{T+1}) / c_T`.
* `gain_le_tail`: so the utility gain of any feasible path is at most `β^T · α β / (1 - α β)`.

The right side is the transversality term of Stage 946 and goes to zero. The proof uses only
concavity of `log` and of `K^α`, and the Euler equation to telescope the sum.

## Not claimed

The limit statement is Stage 948.

## Backfill witness and NEGATIVE

- Check-first: no witness/NEGATIVE was in file. Added `gain_le_tail_witness`, applying `gain_le_tail` by name at `α = 1/2`, `A = 2`, `β = 1/2`, `K0 = 1`, constant feasible path `kk = fun _ => 1`, horizon `T = 0`.
- Added `gain_le_tail_NEGATIVE`, dropping the single named hypothesis `hab` (`α * β < 1`) in the same model with `β = 3`; at `T = 0` the gain is `0` while the tail bound is `-3`, so the conclusion fails.
- Audited count 4 → 6, with qualified `#print axioms` lines for both new declarations. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
