# Stage 826 — RepeatedShocks (the reserve under repeated shocks, path by path)

Status: PROVED

File: [`formal/RepeatedShocks.lean`](../../formal/RepeatedShocks.lean) (6 theorems; imports LossReserve). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 6 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

818 covered one shock to a full buffer. Here claims `L t` arrive at every date with capacity `C`; `x t = L t − C`.
Unused capacity refills the buffer up to `T`, and excess claims are paid from it. The shortfall below `T` follows
`d 0 = 0`, `d (t+1) = max 0 (d t + x t)` (a Lindley recursion).

## Proved

- **(i) `d_nonneg`, `window_le`, `d_form`.** `d t` is the largest total excess over a run of consecutive dates ending
  just before `t` (or 0).
- **(ii) `all_paid_iff`.** With `T ≥ 0`, every date before `N` is paid in full exactly when every run of consecutive
  dates within the first `N` has total excess at most `T`.
- **(iii) `one_date_needed`.** Each date alone needs `x t ≤ T` (the 818 condition); the repeated-shock requirement is
  never weaker.
- **(iv) `least_dynamic_reserve`.** Every date before `N` is paid exactly when `T ≥ d t` for all `t ≤ N`, so the least
  reserve for a claims path is the largest run total: derived from the path.

## Not claimed

- A probability statement over an infinite horizon (for a negative-drift random walk the largest run total is finite
  almost surely, but that is not proved here).
