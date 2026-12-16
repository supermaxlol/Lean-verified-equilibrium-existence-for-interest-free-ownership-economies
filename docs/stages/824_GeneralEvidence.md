# Stage 824 — GeneralEvidence (the best test exists for any continuous evidence technology)

Status: PROVED

File: [`formal/GeneralEvidence.lean`](../../formal/GeneralEvidence.lean) (5 theorems; imports WelfareObjective). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 5 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

821 used a linear test family. Here `α` and `β` are any continuous functions of `σ ∈ [0, 1]`; no monotonicity is
assumed.

## Proved

- **(i) `ic_on`.** False claims do not pay at `σ` exactly when `α(σ)(B + k) ≤ k`.
- **(ii) `feasible_compact`, `one_mem`.** These tests form a compact set, nonempty when the strictest test stops false
  claims.
- **(iii) `best_exists`.** The 804 floor numerator has a maximiser `σ*` on that set.
- **(iv) `general_equilibrium`.** At `σ*` false claims do not pay, every member's utility and the utilitarian sum are
  at least their values under any other test that stops false claims, and accepted honest claims are `(1 − β(σ*)) m`.

## Not claimed

- Uniqueness of `σ*` or a formula for it (821 gives one for the linear family).
