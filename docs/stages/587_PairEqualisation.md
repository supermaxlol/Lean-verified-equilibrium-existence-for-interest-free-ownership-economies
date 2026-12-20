# Stage 587: PairEqualisation

Status: PROVED

File: [`formal/PairEqualisation.lean`](../../formal/PairEqualisation.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 20 clean audits, no sorryAx; 5 linter warnings, not errors).

Label: **proved**, under the assumptions below.

**The exact equalisation boundary for two households under power costs.** Stage 476's mixed payout rule
keeps the fraction `k_i = lam + (1 − lam) x_i` and pays `g(k) = (b k)^r`. Stage 479 proved equalisation when
`lam (lam^{−r} − 1) < 1`. Stage 485 showed an initial lead can persist (r = 4, lam = 1/10) and left the
exact boundary open, giving the local value `r (1 − lam) = 1 + (n − 1) lam`.

For n = 2 the local value is the global boundary. Write `a = (1 − lam)/(1 + lam)`.

1. **Möbius bound (`mobius_le_rpow`).** For ρ ≥ 1, `(lam + ρ)/(1 + lam ρ) ≤ ρ^a`. The function
   `a log ρ − log(lam + ρ) + log(1 + lam ρ)` vanishes at ρ = 1 and has derivative
   `(1 − lam) lam (ρ − 1)² / ((1 + lam) ρ (lam + ρ)(1 + lam ρ)) ≥ 0`. Checked numerically first:
   200,000 draws, largest violation 1.7e-7 (round-off).
2. **Ratio bound (`ratio_bound`).** With holdings ratio ρ = w_1/w_0 ≥ 1, the contribution ratio is
   `((lam + ρ)/(1 + lam ρ))^r ≤ ρ^{ra} ≤ 1 + r a (ρ − 1)` when `r a ≤ 1` (Bernoulli).
3. **Contraction (`PairBounded`, `ratio_tendsto_one`, `share_tendsto`).** Stage 479's argument, with the
   chord condition replaced by the bound in step 2. That bound only has to hold on the curve
   `k_0 + k_1 = 1 + lam` that two households trace, which is why the n = 2 boundary is sharper than 479's.
4. **Below the boundary (`power_share_tendsto`).** If `r (1 − lam) < 1 + lam`, both shares tend to 1/2 from
   every positive start.
5. **Above the boundary (`exists_trap_ratio`, `power_trap_share`, `power_not_equalise`).** If
   `r (1 − lam) > 1 + lam`, there is ρ > 1 with `ρ ≤ ((lam + ρ)/(1 + lam ρ))^r` (the derivative at ρ = 1 is
   positive). A start with `u_1 ≥ ρ u_0` keeps `x_1 ≥ ρ/(1 + ρ) > 1/2` at every date, by 485's invariant
   argument, so shares do not tend to 1/2.

Not covered here: the knife-edge `r (1 − lam) = 1 + lam`, which is stage 588 (equalisation holds on it).

**n ≥ 3 (tested numerically, not formalised; numerical integration).** The local value is NOT the
global boundary. A leader rest point appears at a lower threshold r_leader < r_local, and it is stable.
Between the two thresholds the dynamics are bistable: a near-uniform start converges to 1/n, and a start
with a lead converges to the leader share. Examples of the leader share: n = 3, lam = 0.4: 0.654;
n = 4, lam = 0.4: 0.754; n = 6, lam = 0.2: 0.788; n = 10, lam = 0.1: 0.824; n = 3, lam = 0.8: 0.726.
So for n ≥ 3 the global equalisation boundary is r_leader (OPEN in closed form).

## Witness and NEGATIVE

Witness: `power_share_tendsto_witness`.
Mixed payout weight `lam = 1 / 2`, cost scale `b = 1`, cost exponent
`r = 1` (below the boundary: `1 / 2 < 3 / 2`), start `![1, 2]`.
Every hypothesis of `power_share_tendsto` is checked, and the headline
is applied by name; both shares tend to `1 / 2`.

NEGATIVE: `power_share_tendsto_hcond_drop_NEGATIVE`.
The same `b = 1` and `lam = 1 / 2` with `r = 4`, dropping the named
hypothesis `hcond : r * (1 - lam) < 1 + lam` (`2 > 3 / 2`); `hb`,
`hr`, `hl0` and `hl1` are retained.
By `power_not_equalise` some positive start has larger share not
tending to `1 / 2`.

Limits: the knife-edge `r (1 - lam) = 1 + lam` is not covered here
(stage 588), and the `n ≥ 3` boundary above stays OPEN in closed form.
