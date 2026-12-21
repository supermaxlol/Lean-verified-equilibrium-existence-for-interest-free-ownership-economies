# Stage 584: HorizonThree

File: [`formal/HorizonThree.lean`](../../formal/HorizonThree.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

Label: **PROVED.**

Gap B at horizon `N = 3`, for every issuance level `e ∈ [0, ē]`, any number of household classes, any
patience profile (`B_j > 0`), and `π ≥ 0` with `∑π > 0`. There is no nondegeneracy hypothesis
(contrast 580) and no uniform-patience hypothesis (contrast 581).

Argument. Stage 583 reduces the claim to the kernel of `Lin` at positive zeros. Write
`u_t = v_t/x_t`. Each class's tail sums satisfy `T_v(t) − T_v(t+1) = (T_x(t) − T_x(t+1)) u_t`. Using
the equilibrium equation for its own date, each row becomes a 3×3 scalar system:
- `α₁u₁ − PY(u₂−u₁) − PV u₃ = 0`
- `H₁u₁ + H₂(u₂−u₁) + K(u₂−u₃) = 0`
- `G u₁ + C₂₁(u₂−u₁) + C₃₂(u₃−u₂) = 0`

The coefficients are explicit weighted sums with fixed signs: `α₁, H₁, H₂, K, G, C₂₁, C₃₂ > 0`,
`PY, PV ≥ 0`, `PV ≤ P₁ ≤ K`, `H₁ + P₁ ≤ α₁`. Those signs force `u = 0` (`scal`). The row identities
were also checked symbolically (sympy). This is the Lean version of the paper proof.

Scope: horizon three only. Gap B for general `N` stays OPEN (the obvious induction
step fails off-equilibrium).

## Witness and NEGATIVE

Witness: `unique_N3_witness`.
One class, patience `1`, weight `9 / 4 + √2`, one household, `p = 2`,
issuance interval `[0, 1]`, horizon `3`.
Every headline hypothesis is checked, and `unique_N3` is applied by
name.

NEGATIVE: `unique_N3_hp_drop_NEGATIVE`.
The same model with `p = 1 / 2`, dropping the named hypothesis
`hp : 1 < p`; `hB`, `hπ`, `hπp`, `hn` and `hē` are retained.
At issuance `e = 1` both `![1, 6 + 4√2, 1, 1]` and
`![1, 1 / 16, (3 - 2√2) / 32, (3 - 2√2) / 32]` are positive zeros
(`phi_NEGATIVE_left`, `phi_NEGATIVE_right`), so uniqueness fails.

Limits: the witness has one household class, so it does not exercise a
heterogeneous patience profile. The headline itself is horizon `3`
only; the general-`N` statement left OPEN above was later closed by
stage 586.
