# Stage 927: ClosedLoop (production, wages, saving, ownership and reinvestment in one stationary state)

Status: PROVED

File: [`formal/ClosedLoop.lean`](../../formal/ClosedLoop.lean) (3 audited declarations; imports Mathlib, `ConstrainedJointState`, `DepreciationWage`). Status: **compiled** for the original declarations (0 errors, 0 warnings, standard axioms only, no sorryAx); the backfill witness and NEGATIVE below are added but not yet compiled.

This stage puts the stationary pieces on one statement, with nothing about prices or incomes
supplied from outside. Fix technology `Y = A K^α`, wear `δ ≥ 0` (economically `δ ≤ 1`; see Stage 922), patience `β_i`, and an issuance
rule `(γ, λ)`. Let `i0` be the most patient household.

`closed_loop`: at `K = K*_δ` (Stage 922), with gross return `R = 1 - δ + α A K^(α - 1)` and every
grant equal to the wage share `w(K) / n` (Stage 921),

* every household's plan is optimal under the no-borrowing limit, and the plans hold `K`
  (Stage 908);
* the ownership path built from these saving choices is stationary from date one, from any
  starting distribution in which `i0` holds a positive share; `i0` holds
  `((1 + λ γ) + (1 - λ) γ / n) / (1 + γ)` and every other household holds the floor
  `(1 - λ) γ / n / (1 + γ)` (Stages 909 and 910);
* total consumption is output less replacement, `A K^α - δ K` (Stage 923);
* what is not consumed replaces the worn capital exactly: next date's stock
  `(1 - δ) K + (Y - C)` equals `K`.

So production pays the wages, the wages are the grants, the grants and the return set saving,
saving sets ownership, and the output that is not consumed rebuilds the capital stock. Every
part of the loop is derived inside the model at the stationary state.

Wages and issuance are kept apart: wages are paid from output, issuance only allocates ownership
claims, and neither creates resources. The resource identities above hold at the stationary state.

Backfill (not yet compiled): `witness_closed_loop` applies `closed_loop` at `α = 1 / 2`, `A = 1`, `δ = 0`, `γ = 1`, `lam = 1 / 2`, two households with patience `1 / 2`, starting shares `![1, 0]`; `closed_loop_NEGATIVE` drops the named hypothesis `hi0` (`0 < s0 i0`) with starting shares `![0, 1]`, where after one date the holder has only the grant part `1 / 8`, not the stationary `7 / 8`.

## Not claimed

Resource accounting and convergence on paths that start away from this state, ties at the top patience (Stage 919
and Stage 930), and labour supply chosen by households.
