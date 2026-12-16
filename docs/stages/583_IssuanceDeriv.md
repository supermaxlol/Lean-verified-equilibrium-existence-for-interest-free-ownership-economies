# Stage 583: IssuanceDeriv

Status: PARTIAL

File: [`formal/IssuanceDeriv.lean`](../../formal/IssuanceDeriv.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 1 linter warning, not errors).

Label: **PARTIAL** (a reduction theorem).

Stage 580 needs the price-Jacobian to be injective at every positive zero. This stage computes that
Jacobian at every issuance level `e` (`deriv_formula_e`) as the explicit linear map `Lin`. It shows
that a trivial kernel of the system `v₀ = 0`, `Lin x v t = 0` (`1 ≤ t ≤ N`) gives injectivity
(`inj_of_kernel`), and that Gap B on `[0, ē]` follows (`unique_of_kernel`). Gap B for a given
horizon is now a statement about one finite linear system.
