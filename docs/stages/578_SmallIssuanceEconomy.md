# Stage 578: SmallIssuanceEconomy

Status: PROVED

File: [`formal/SmallIssuanceEconomy.lean`](../../formal/SmallIssuanceEconomy.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx; 6 linter warnings, not errors).

Label: **proved**, under the assumptions below.

Uniqueness for small issuance in the stage-364 economy itself (Gap B, small issuance,
both bookkeeping links of stage 573 closed).

(1) `no_zero_near`: if the map has no zero at `e = 0` inside a compact set, it has none for small `e`. This
    removes any need to assume a solution exists at `e = 0`.
(2) Household-to-class merge. Sort the distinct patience values `bh h` increasingly (`Finset.orderIsoOfFin`),
    put `B j` = the `j`-th value, `pc j` = total weight of households with that patience, `nc j` = their number.
    `fiber`/`fiber_card` regroup household sums by class. `isFix_of_zero`, `zero_of_isFix`: a path solves
    stage 565's household system iff its vector is a zero of stage 570's class map `Φ`.
(3) `unique_small_household`: for any households (any patience `bh > 0`, any weights `π ≥ 0` with positive
    total), there is `ē > 0` such that for `0 ≤ e < ē` the household system has at most one solution on
    `0..N`. Proof: if `Φ(·, 0)` has a positive zero, stage 573; otherwise (1) with stage 573's box.
(4) `unique_small_issuance_economy`: in stage 364's economy (`γ > 1`, `g ≥ 0`, `0 ≤ σ ≤ 1`, `b > 0`,
    `x0 ≥ 0` not all zero) there is `c̄ > 0` such that for every issuance coefficient `c ∈ [0, c̄)` any two
    equilibria with positive prices have the same return path `rho (rr γ Q)` on `0..N`. Stage 569's normal
    form has `b̂, π̂` independent of `c` and `ē = (gσ/(1+g)/a)·c`, so (3) applies.

## Witnesses and NEGATIVE

Witness: `unique_small_household_witness`.
Two households have patience `1` and `2`. Weights are `1` and `1`.
The horizon is `2` and `p = 2`.
Every headline hypothesis is checked. The headline is then applied.

Witness: `unique_small_issuance_economy_witness`.
Growth is `1`. The payout share is `1 / 2`. Risk aversion is `2`.
Patience values are `1` and `2`. Initial holdings are `1` and `1`.
The horizon is `2`.
Every headline hypothesis is checked. The headline is then applied.

NEGATIVE: `unique_small_household_NEGATIVE`.
This drops the hypothesis `hp : 1 < p` and sets `p = 1 / 2`.
One household has patience `1` and weight `5 / 2`.
The horizon is `1` and issuance is `0`.
Solutions with `ρ 1 = 4` and `ρ 1 = 1 / 4` both solve the system.
So uniqueness fails.

Limits: the witnesses are uniqueness statements only; no equilibrium or
solution path is exhibited, and no explicit `ē`/`cmax` value is computed.
The NEGATIVE drops `hp` at `p = 1 / 2` in a one-household, horizon-`1`
system; it does not show `hp` is necessary at other parameters.
