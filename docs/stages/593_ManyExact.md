# Stage 593: ManyExact — exact equalisation boundary for any n

Status: PROVED

File: [`formal/ManyExact.lean`](../../formal/ManyExact.lean). Status: previously **compiled** (full compile against the repository imports: 0 errors, no sorryAx); with the witness and NEGATIVE below there are now 18 `#print axioms` audits, pending a compile verdict for the two new declarations in this round.

Label: **proved**, under the assumptions below.

**Theorem (`power_exact`).** n ≥ 2 households, power costs g(k) = (b k)^r, payout k_i = lam + (1 − lam) x_i,
m = n − 1, q(ρ) = (ρ + lam m)/(1 + lam(m − 1) + lam ρ). Every share tends to 1/n from every positive start
**iff** q(ρ)^r < ρ for all ρ > 1, i.e. iff r < log ρ / log q(ρ) for all ρ > 1 (`cond_iff_log`).

- Necessity: stage 590 trap (`not_equalise_of_trap`).
- Sufficiency, r < 1: stage 589. r ≥ 1: squeeze on the smallest share. Convexity caps total payouts given a
  share floor ℓ at G(1 − mℓ) + mG(ℓ) (`chord`, `sum_bound`); the floor lifts to just below
  F(ℓ) = G(ℓ)/(G(1 − mℓ) + mG(ℓ)) (`lift`); F(ℓ) > ℓ on [0, 1/n) is exactly q(ρ)^r < ρ at ρ = (1 − mℓ)/ℓ
  (`lt_F`); a supremum argument gives every floor below 1/n (`eventually_all`), hence convergence.

Closes the stage 590/591 bracket: the n-household boundary is inf_{ρ>1} log ρ / log q(ρ). For n = 2 it reproduces
587/588 (infimum (1+lam)/(1−lam) approached as ρ → 1, not attained, so the knife edge equalises).
Numerical check (a short script): squeeze threshold equals the best one-leader trap threshold, e.g.
n=3, lam=0.3: 2.2098; n=4, lam=0.3: 2.4696; n=6, lam=0.5: 5.1264.

## Witness and NEGATIVE

Witness: `power_exact_witness`.
Three households, `b = 1`, `r = 1`, `lam = 1 / 2`; the trap condition
`q(ρ) = (ρ + 1) / (3 / 2 + ρ / 2) < ρ` holds for every `ρ > 1`.
Every headline hypothesis (`hb`, `hr`, `hl0`, `hl1`, `hn`, and the trap
condition) is checked, and `power_exact` is applied by name: every
share tends to `1 / 3` from every positive start.

NEGATIVE: `power_exact_hb_drop_NEGATIVE`.
The same `r`, `lam` and households with `b = 0`, dropping the named
hypothesis `hb : 0 < b`; `hr`, `hl0`, `hl1`, `hn` and the trap
condition are retained.
Every payout is `0`, holdings never move, and from `![3, 1, 1]`
household `0`'s share stays at `3 / 5`, so the equalisation side of
the equivalence fails while the trap side holds.

Limits: the witness sits at `r = 1`, well below the `n = 3`,
`lam = 1 / 2` boundary, so it does not probe the boundary itself; the
NEGATIVE is the degenerate zero-payout case, not a small positive
`b`. Neither declaration changes the exact-boundary statement above.
