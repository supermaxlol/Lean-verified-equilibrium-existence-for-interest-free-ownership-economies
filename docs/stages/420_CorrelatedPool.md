# Stage 420: correlated losses and the limits of pooling

Status: PROVED

File: [`formal/CorrelatedPool.lean`](../../formal/CorrelatedPool.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 11 declarations with qualified `#print axioms` lines (9 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)).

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

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_share_antitone` applies `floor` and `share_antitone` at `100` members, `σ2 = 1`, `ρ = 1/4`: share `103/400`, above the floor `1/4`, below the `10`-member share, with boundary cases `1/100` at `ρ = 0` and `1` at `ρ = 1`.
* NEGATIVE: `floor_NEGATIVE` drops `hρ1 : ρ ≤ 1` in the same model with `ρ = 2`: share `199/100 < 2 = ρ·σ2`, so the floor fails outside the correlation range.
* Composition: Composition is within the stage (share formula, floor, antitonicity, boundary cases); cross-stage composition is OPEN.
* Hollow test: The floor and antitonicity are derived from the variance formula. Label unchanged: PROVED.
