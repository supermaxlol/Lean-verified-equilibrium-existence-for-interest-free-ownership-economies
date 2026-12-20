# Stage 518: ExactClaims

Status: PARTIAL

File: [`formal/ExactClaims.lean`](../../formal/ExactClaims.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 8 clean audits, no sorryAx).

Label: **PARTIAL**, under the assumptions below.

When honest claims are optimal, exactly.

A member with loss `l` files `l + d`; others file `O`; the fund is `P`; what is left is refunded equally among `N`.
An audit occurs with probability `a` and costs `F d`. Stage 513 showed `1 ≤ a F` is enough.

(i) `profitable`: if `a F < g` and filing too much is worth `g` per unit up to `D > 0`, some `d ∈ (0, D]` is
    strictly better than honesty.
(ii) `insolvent_iff`: in a state where claims already reach the fund, honesty is optimal exactly when
     `P O / (O + l)² ≤ a F`.
(iii) `slack_necessary`: where the fund has money left, honesty needs `1 − 1/N ≤ a F`.
(iv) `solvent_truthful`: there, `1 − 1/N ≤ a F` and `O / P ≤ a F` are enough.
(v) `solvent_iff`: there, if `O / P ≤ 1 − 1/N`, honesty is optimal exactly when `1 − 1/N ≤ a F`.
(vi) `robust_iff`: honesty is optimal whatever the fund and the others' claims exactly when `1 ≤ a F`.
     So the condition of stage 513 cannot be weakened if it must hold in every state.

Limits: between (iii) and (iv) the exact condition in a solvent state is not found when `O / P > 1 − 1/N`; the
results are for one state known to the member when filing. Audit probability and fine do not depend on the claim.

## Witness/NEGATIVE backfill
- `profitable_witness`: `a = 1/2`, `F = 0`, `g = 1`, `x = 10`, `D = 1`, so `a * F = 0 < g`; every hypothesis checked and `profitable` applied.
- `profitable_NEGATIVE`: same `a`/`g`/`x`/`D`, named hypothesis `hlt` (`a * F < g`) dropped at `F = 4` (`a * F = 2 > g`); all other hypotheses hold and the conclusion fails by stage 500's `honest_optimal_iff`.
- Composition: `profitable` rests on `honest_optimal_iff` and log-concavity (`log_conv`); `robust_iff` composes `profitable` with stage 513's `truthful`. The solvent-state gap when `O / P > 1 − 1/N` remains OPEN, as above; label stays PARTIAL.
