# Stage 650: WindDownFull

Status: PROVED

File: [`formal/WindDownFull.lean`](../../formal/WindDownFull.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx; 2 linter warnings, not errors).

**Question:** After stage 649, do stage 524's tilt and pool layers still hold on the failure payoffs?

**Answer:** Yes. Stage 524 is generic over any `FullCycle.Setup`, and its claims layer already *is* stage 538's wind-down rule.

- `net_rest`, `paid_pay`: 524's `net = max(R − φD, 0)` is 538's `rest`, and `paid = min(R, φD)` is 538's total paid to claimants, with all claims treated as one bucket.
- `failure_zero`: if the gross payoff is at or below the claims, owners get 0 and claimants get the whole payoff.
- `division_delivers`, `divisions_total`: a tilted project is two divisions with separate liability, as 524 itself treats it. Wind each division down with 538's `wind`. Holders are then credited exactly `netA P a s j · u h j`, which is the payoff in 524's pre-pool income.
- `claimants_receive`: claimants receive exactly `paidA`.
- `failure_xpath`: the pool layer acts only on pre-pool income, so 524's accounts and its unique path apply unchanged. With stage 601's storage this extends to joint failure.

**Closes:** the 538/543/552 item "embed failure pricing into 524", and the 524 re-check that 649 left open.

**Not claimed:** voting and filing rules beyond 524's own limits.
