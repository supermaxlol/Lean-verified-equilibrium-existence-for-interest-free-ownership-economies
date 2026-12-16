# Stage 420: correlated losses and the limits of pooling

Status: PROVED

File: [`formal/CorrelatedPool.lean`](../../formal/CorrelatedPool.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 9 clean audits).

## Results
Setup: n members, loss variance σ² each, pairwise correlation ρ ∈ [0, 1].
- `cov_diag`, `cov_off`: the covariance matrix used.
- `var_total`: the variance of total claims is n σ² (1 + (n − 1) ρ).
- `share_eq`: each member's share of the variance is σ² (1 + (n − 1) ρ) / n.
- `independent`: with ρ = 0 the share is σ²/n.
- `floor`: the share is at least ρσ² for every pool size.
- `perfect`: with ρ = 1 the share is σ² whatever the pool size.
- `share_antitone`: the share does not rise with pool size.
- Example: σ² = 1, ρ = 1/4, n = 100 gives a share of 103/400. No pool goes below 1/4.

## Not claimed
- This is variance only, not ruin probabilities.
- Correlated risk needs reserves or capital beyond pooling. Nothing here says it can be
  eliminated.
- Other correlation structures, tail dependence, and actual loss data are open.
