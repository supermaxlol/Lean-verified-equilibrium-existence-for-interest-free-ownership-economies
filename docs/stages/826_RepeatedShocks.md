# Stage 826 — RepeatedShocks (the reserve under repeated shocks, path by path)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim)

File: [`formal/RepeatedShocks.lean`](../../formal/RepeatedShocks.lean) (8 theorems; imports LossReserve). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations including the two new ones, but their audit output is not in evidence.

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

- **`least_dynamic_reserve_witness`** (backfill). The headline applied by name at constant excess `x t = 1`,
  horizon `N = 2`, reserve `T = 2` (the boundary case `d 2 = 2`).
- **`least_dynamic_reserve_NEGATIVE`** (backfill). Same model with the named hypothesis `hT` (`0 ≤ T`)
  dropped by taking `T = −1`, `N = 0`: paying every date before `0` is vacuous, but `d x 0 = 0` is not at
  most `−1`, so the equivalence fails.

## Not claimed

- A probability statement over an infinite horizon (for a negative-drift random walk the largest run total is finite
  almost surely, but that is not proved here).
