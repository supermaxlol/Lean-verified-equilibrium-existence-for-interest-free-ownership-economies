# Stage 580: IssuanceContinuation

Status: PARTIAL

Scope check: the Lean header now says PARTIAL (21 Dec relabel): the headline result rests on an open nondegeneracy hypothesis. The claims below are limited to what the Lean states.


File: [`formal/IssuanceContinuation.lean`](../../formal/IssuanceContinuation.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx).

Label: **PARTIAL**, under the assumptions below.

Gap B for every issuance level, reduced to a pointwise linear condition.

Stage 573 gives uniqueness for small issuance only. Here it is continued to any interval `[0, ē]`,
under one extra hypothesis that is checked point by point: at every positive equilibrium with
`e ∈ [0, ē]` the Jacobian of the system in the price variables is injective (nondegenerate).

(1) `bound_of_inj`, `local_unique_at`: an injective `x`-derivative gives local uniqueness at any
    zero `(x₀, e₀)`, not only at `e = 0` (stage 564 (i), moved to a general point).
(2) `persist`: an injective `x`-derivative also makes the zero persist. Apply the inverse function
    theorem (`map_nhds_eq_of_surj`) to `G(x, e) = (Φ(x, e), e)`. In finite dimensions an injective
    `E → E` map is surjective, so `G'` is onto, and every `e` near `e₀` has a zero near `x₀`.
(3) `unique_all`: let `e*` be the least issuance level with two distinct zeros. Zeros at levels
    tending to `e*` have limits (compact box). The limits are distinct, by (1), so `e*` itself has
    two zeros, and `e* > 0`. By (2) both persist slightly below `e*`, in disjoint balls, which
    contradicts minimality. Hence at most one zero at every level in `[0, ē]`.
(4) `box_gen`, `unique_all_model`: for stage 570's class map, stage 573's box works on any
    `[0, ē]`. So if `∂Φ/∂x` is injective at every positive zero with `0 ≤ e ≤ ē`, the positive
    solution is unique for every `e ∈ [0, ē]`.

What stays open: the nondegeneracy hypothesis itself. Numerically (working notes,
150 cases, γ ∈ [1.2, 50]) the Jacobian is `pI − M` with spectral radius of `M` below `0.986 p`,
so it is invertible at every equilibrium found. That is evidence, not a proof.

The nondegeneracy hypothesis is OPEN.

## Witness and NEGATIVE

Witness: `unique_all_model_witness`.
One class, patience `1`, weight `5 / 2`, one household, horizon `1`,
`p = 2`, issuance interval `[0, 1]`.
Every headline hypothesis is checked, including `hnd`: at horizon `1`
the transfer sum in `Φ` is empty, so `Φ` does not depend on `e`
(`Φ_one_e`), and stage 570's `FrechetLink.frechet_link` at `e = 0`
gives the lower bound that makes the derivative injective.
The headline `unique_all_model` is then applied by name.

NEGATIVE: `unique_all_model_hp_drop_NEGATIVE`.
The same model with `p = 1 / 2`, dropping the named hypothesis
`hp : 1 < p`; the elementary hypotheses `hN`, `hB`, `hπ`, `hπp`, `hn`
and `hē` are retained (`hnd` is not asserted for this instance).
At `e = 0` both `![1, 4]` and `![1, 1 / 4]` are positive zeros, so
uniqueness fails.

Limits: the witness discharges `hnd` only in this horizon-`1` case,
where `e` does not enter `Φ`. It does not discharge `hnd` for horizon
at least `2`, and the label stays **PARTIAL** as a conditional theorem;
stage 586 later proves Gap B for every `N` without this hypothesis.
The abstract headline `unique_all` is not separately witnessed.
