# Stage 589: ManyEqualisation

Status: PROVED

File: [`formal/ManyEqualisation.lean`](../../formal/ManyEqualisation.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 21 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

**Equalisation for any number of households below the two-household line.** Under power costs
`g(k) = (b k)^r` and the mixed payout rule `k_i = lam + (1 − lam) x_i`, stages 587 and 588 gave the exact
two-household criterion `r (1 − lam) ≤ 1 + lam`. This stage proves that the same condition is sufficient
for every finite number of households: every share tends to `1/n` from every positive start.

(i) `k_ratio_le`: for any two households with `w_i ≤ w_j` and `ρ = w_j / w_i`,
    `k_j / k_i ≤ (lam + ρ)/(1 + lam ρ)`. The slack is `lam (1 − lam)(ρ − 1)(1 − x_i − x_j)` up to a positive
    factor, so the pair is worst when it holds everything, which is the two-household case.
(ii) `PowerGap`, `step_le`: the pair bound of 587 (strict) or 588 (knife-edge) then cuts the excess ratio of
     any ordered pair by at least `c φ(excess)/(t + 1)` per date.
(iii) `order_iter`, `ratio_tendsto_one`: the dynamic preserves the holdings order, so every ordered pair's
      excess stays nonnegative and tends to 0 (`slow_tendsto` of 588).
(iv) `share_tendsto`, `power_share_tendsto`: every share tends to `1/n`.

Numerical check before writing: the pair bound holds on 200,000 random states (n = 3 to 6, worst slack 0),
and the max/min ratio falls at every date for n = 3, 4, 6 on and just below the line.

Not claimed: the exact boundary for n ≥ 3. It lies at or above `1 + lam` (this stage). Above the local value
`1 + (n − 1) lam` the equal split is locally unstable (linearisation, 485, not proved in Lean here); in between,
a stable leader rest point is found numerically (587).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 593: exact n ≥ 3 boundary.
- Nothing in this note stays OPEN.
