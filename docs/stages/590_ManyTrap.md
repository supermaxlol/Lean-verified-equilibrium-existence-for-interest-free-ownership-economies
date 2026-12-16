# Stage 590: ManyTrap

Status: NEGATIVE

File: [`formal/ManyTrap.lean`](../../formal/ManyTrap.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 10 clean audits, no sorryAx; 1 linter warning, not errors).

Label: **NEGATIVE**, under the assumptions below.

**A persistent lead for n households above the local value, and the n-household bracket.** Power costs
`g(k) = (b k)^r`, mixed payout rule `k_i = lam + (1 − lam) x_i`, `m = n − 1`,
`q(ρ) = (ρ + lam m)/(1 + lam (m − 1) + lam ρ)`.

(i) `exists_trap_ratio`: if `r (1 − lam) > 1 + (n − 1) lam`, there is `ρ > 1` with `ρ ≤ q(ρ)^r`.
(ii) `leader_share`, `follower_le`: if household L holds at least ρ times each other household, then
     `x_L ≥ ρ/(ρ + m)` and `x_k ≤ x_L/ρ` for each other k.
(iii) `trap_condition`: then `g(k_L) ≥ ρ g(k_k)`. The slack is `lam (1 − lam)(ρ − 1)((ρ + m) x_L − ρ) ≥ 0` up to a
      positive factor (identity checked symbolically). The other households need not be equal.
(iv) `trap_invariant`, `power_trap_share`: the lead ratio is kept at every date, so `x_L ≥ ρ/(ρ + m) > 1/n` forever.
(v) `power_not_equalise`, `power_bracket`: some positive start does not equalise above the local value, and
    (stage 589) every start equalises at or below `r (1 − lam) = 1 + lam`.

So for n households the global equalisation boundary lies in `[1 + lam, 1 + (n − 1) lam]` (in units of
`r (1 − lam)`); for n = 2 the ends coincide (587, 588). Numerical check: n = 3, lam = 0.3, r = 2.4, start
with unequal followers: the lead invariant held for 200,000 dates (leader share 0.75 ≥ bound 0.60).

Not claimed: the exact boundary inside the bracket for n ≥ 3 (numerically bistable, 587). OPEN.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 593: bracket for n ≥ 3.
- Nothing in this note stays OPEN.
