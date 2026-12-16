# Stage 980: RamseySufficient (Euler plus transversality is enough for optimality, with partial depreciation)

Status: PROVED

File: [`formal/RamseySufficient.lean`](../../formal/RamseySufficient.lean) (3 audited declarations; imports Mathlib, `RamseyConcave`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Resources `f(K) = A K^α + (1-δ)K` (Stage 979), log utility, discount `0 < β < 1`. A path of
capital `k` from `K_0` gives consumption `c_t = f(k_t) - k_{t+1}`.

Take a candidate path `k^p` with positive capital and consumption that satisfies the Euler
equation `c^p_{t+1} = β R(k^p_{t+1}) c^p_t`. Take any other path `k` from the same `K_0` with
positive capital and consumption.

* `gain_bound`: the discounted utility gain of `k` over `k^p` up to `T` is at most
  `-β^T (k_{T+1} - k^p_{T+1}) / c^p_T`.
* `gain_le_tail`: so it is at most `β^T k^p_{T+1} / c^p_T`.
* `optimal`: if also `β^T k^p_{T+1} / c^p_T → 0` (transversality) and both utility sums
  converge, no other path does better.

This is the sufficiency half of the Ramsey problem with partial depreciation. Unlike Stage 947
(full depreciation), it does not need a closed-form path.

## Not claimed

That an Euler path with transversality exists from every `K_0`.
