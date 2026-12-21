# Stage 583: IssuanceDeriv

Status: PARTIAL

File: [`formal/IssuanceDeriv.lean`](../../formal/IssuanceDeriv.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 1 linter warning, not errors).

Label: **PARTIAL** (a reduction theorem).

Stage 580 needs the price-Jacobian to be injective at every positive zero. This stage computes that
Jacobian at every issuance level `e` (`deriv_formula_e`) as the explicit linear map `Lin`. It shows
that a trivial kernel of the system `v₀ = 0`, `Lin x v t = 0` (`1 ≤ t ≤ N`) gives injectivity
(`inj_of_kernel`), and that Gap B on `[0, ē]` follows (`unique_of_kernel`). Gap B for a given
horizon is now a statement about one finite linear system.

## Witness and NEGATIVE

Witness: `unique_of_kernel_witness`.
One class, patience `1`, weight `5 / 2`, one household, horizon `1`,
`p = 2`, issuance interval `[0, 1]`.
Every headline hypothesis is checked, including `hker`: at horizon `1`
the transfer sum in `Φ` (and in `Lin`) is empty, so neither depends on
`e` (`phi_one_e`), and stage 570's `FrechetLink.frechet_link` at
`e = 0`, together with `deriv_formula_e`, gives the kernel statement.
The headline `unique_of_kernel` is then applied by name.

NEGATIVE: `unique_of_kernel_hp_drop_NEGATIVE`.
The same model with `p = 1 / 2`, dropping the named hypothesis
`hp : 1 < p`; the elementary hypotheses `hN`, `hB`, `hπ`, `hπp`, `hn`
and `hē` are retained (`hker` is not asserted for this instance).
At `e = 0` both `![1, 4]` and `![1, 1 / 4]` are positive zeros, so
uniqueness fails.

Limits: the witness discharges `hker` only in this horizon-`1` case,
where `e` does not enter `Φ`. It does not discharge `hker` for horizon
at least `2`, and the label stays **PARTIAL** as a reduction theorem;
stages 584 and 586 later prove the kernel statement at horizon `3`
and at every horizon.
