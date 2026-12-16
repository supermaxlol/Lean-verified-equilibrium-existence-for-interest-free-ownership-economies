# Stage 845 — MultiFundUnique (when the several-fund returns are unique)

Status: PROVED

File: [`formal/MultiFundUnique.lean`](../../formal/MultiFundUnique.lean) (5 audited declarations; imports MultiFund). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, standard axioms only, no sorryAx)

## Proved

- **`tau_lip`, `Sf_lip`**: for returns of at least one, contributions are Lipschitz in returns with explicit
  constants `L_f`.
- **`returns_unique`**: if `n_f L_f < m_f²` in every fund, two return vectors with `R ≥ 1` that are fulfilled in
  every fund are equal.
- **`multi_fund_unique`**: under the conditions of Stage 834 and this one, there is exactly one fulfilled return
  vector, and every household's split is optimal at it.

## Not claimed

- The condition is sufficient; it is not shown to be necessary.
- It holds when inflows are small; with `n = 0` the return is `R = 1`.
