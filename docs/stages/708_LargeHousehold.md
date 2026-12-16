# Stage 708 — LargeHousehold

Status: NEGATIVE

File: [`formal/LargeHousehold.lean`](../../formal/LargeHousehold.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 1 linter warning, not errors).

695's open item: environments reacting to the SIZE of the household's position. Answer: homotheticity FAILS.

## Results
1. `obj_one`, `obj_tenth`: closed forms of the log-utility objective under linear price impact (return 2 − (1−κ)W).
2. `ret_pos`: the return stays positive for W ≤ 1.
3. `no_wealth_free_rate`: no consumption rate is optimal at both W = 1 and W = 1/10 (optimum > 0.55 at W = 1, < 0.55 at W = 1/10).

So 695's scale-free condition is sharp: with price impact, no C(n,e)·U(W) form holds.

## Not claimed / OPEN
- Existence of optimal policies for general size-reactive environments (standard, not formalised).
- Bounds on how far the rate moves when price impact is small.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 715, 726, 735, 736: price impact; optimal policy; log without truncation; infinite horizon.
- Nothing in this note stays OPEN.
