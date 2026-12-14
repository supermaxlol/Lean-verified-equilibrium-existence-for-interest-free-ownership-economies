# Stage 593: ManyExact — exact equalisation boundary for any n

Status: PROVED

File: [`formal/ManyExact.lean`](../../formal/ManyExact.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 16 clean audits, no sorryAx).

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
