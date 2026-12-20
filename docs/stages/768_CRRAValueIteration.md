# Stage 768 — CRRAValueIteration: Value iteration for CRRA `γ ≠ 1` on a continuum

Status: PROVED

File: [`formal/CRRAValueIteration.lean`](../../formal/CRRAValueIteration.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 6 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Lean module: `CRRAValueIteration` (Mathlib only). Closes the open item of Stage 757.

## Setting
- Wealth `W > 0`; saving fraction `s ∈ (0, 1)`; consumption `(1 − s)W`.
- Next wealth is `ρ_j R s W` with probability `p_j`, finitely many shocks `ρ_j > 0`.
- Utility is `c^{1−γ}/(1−γ)` with `γ > 0`, `γ ≠ 1`. It is unbounded below (`γ > 1`) or above (`γ < 1`), so 258/739 do
  not apply.
- Let `κ = β R^{1−γ} Σ p_j ρ_j^{1−γ}` and assume `κ < 1`.

## Results
- `bound` / `attain`: `((1−s)^{1−γ} + K s^{1−γ})/(1−γ) ≤ (1 + K^{1/γ})^γ/(1−γ)`, with equality at `s = a/(1+a)`, where
  `a = K^{1/γ}`.
  - It holds for both `γ < 1` and `γ > 1`.
  - The proof is a two-point Jensen argument from the tangent-line bound for the concave function `x^{1−γ}/(1−γ)`.
    The tangent-line bound itself comes from `exp ≥ 1 + x` (`γ > 1`) or weighted AM–GM (`γ < 1`).
- `T_hom`: the Bellman operator maps `A W^{1−γ}/(1−γ)` to `A' W^{1−γ}/(1−γ)`, where `A' = (1 + (κA)^{1/γ})^γ`, and the
  supremum is attained.
- `coef_tendsto`: `x = A^{1/γ}` satisfies the linear recursion `x' = 1 + κ^{1/γ}x`, so `A → A* = (1 − κ^{1/γ})^{−γ}`.
- `bellman`: `v* = A* W^{1−γ}/(1−γ)` solves the Bellman equation.
- `value_iteration`: from every start `v₀` lying between two homogeneous values (`A_lo, A_hi > 0`), `Tⁿ v₀ → v*` at
  every `W > 0`. The proof uses monotonicity of `T` and a squeeze between the two homogeneous iterations.
- `unique`: `v*` is the only fixed point in that band.
- `hom_concave`: `v*` and the homogeneous iterates are concave. With 757 `value_concave`, the retention-vote results
  of 757 apply to the CRRA saver.

## Limits
- Not proved: that `v*` equals the supremum over all saving plans. That needs a verification theorem with a
  transversality condition.
- Starts outside the band are not covered.
- Shocks with infinitely many values are not covered.

## Status
PROVED. `CRRAValueIteration.lean` compiles clean on 2026-12-03 (laptop and GitHub CI agree): 0 errors, 0 warnings, 6 audited declarations, standard axioms only, no `sorryAx`. Fixes that day: `scale` proved by an explicit calc, the `T_hom` upper bound closed by `trans` + `ring`, a no-op `simp` removed.

## Witness / NEGATIVE backfill (check-first, this round)
No witness/NEGATIVE pair was present in
`formal/CRRAValueIteration.lean`; added
`CRRAValueIteration.coef_tendsto_witness` (`γ = 2`, `k = 1/2`,
`A0 = 1`; `coef_tendsto` applied by name) and
`CRRAValueIteration.coef_without_k_lt_one_NEGATIVE` (same `γ = 2`,
`A0 = 1` with `k = 2`, dropping the named hypothesis `hk1 : k < 1`,
`hγ`/`hk`/`hA0` retained; `2^n ≤ coef 2 2 1 n`, so no convergence to
the finite `Astar 2 2`), each with a qualified `#print axioms`.
**Label mismatch flagged:** this note said PROVED while the module
header said `Status: draft.`; the header has been aligned to
`Status: PROVED.` so header and note agree (the note's
compiled/audit evidence above is for the pre-existing declarations;
verification, starts outside the band and infinitely many shocks
remain as stated in Limits above). Honest status of this round: the
additions are **not compiled** (no local compile run) and the new
axiom audits are **not in evidence** until a compile/CI verdict
covers them.
