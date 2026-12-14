# Stage 578: SmallIssuanceEconomy

Status: PROVED

File: [`formal/SmallIssuanceEconomy.lean`](../../formal/SmallIssuanceEconomy.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 6 linter warnings, not errors).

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
