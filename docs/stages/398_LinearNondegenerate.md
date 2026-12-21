# Stage 398: the linearised no-issuance path equation has only the zero solution

Status: PARTIAL

Lean 4.35 + Mathlib. 3 audited declarations, `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/LinearNondegenerate.lean`](../../formal/LinearNondegenerate.lean).

## What is proved

`lin_kernel_zero`: fix a no-issuance equilibrium path `ρ` (stage 397's `IsFix`) with any patience
profile, any weights and `0 < κ < 1`. If a perturbation `X` with `X_0 = 0` satisfies the linear
equation

  `κ⁻¹ ρ_t^{κ⁻¹} X_t = ρ_t · dG_t(X)`  for `1 ≤ t ≤ N`,

where `dG` is the explicit linear map defined in the file, then `X_t = 0` at every date.

## How

The linear equation has the same backward secant structure as stage 397 (`RecS`), with forcing
built from `dG`. Grouping households by patience value and applying `core_general` (sign
alternation plus Laguerre's rule, stage 397a) gives `X = 0`.

## Limits (stated honestly)

* This is the **nondegeneracy step only**, a step toward uniqueness with small issuance (Gap B).
* It does not prove that `dG` is the derivative of the equilibrium map. The implicit-function
  step, the compactness step and any explicit small-issuance threshold are not formalised.
* Uniqueness with positive issuance and different patience therefore remains open in Lean.

Four tests (fix brief section 1). Witness: `witness_lin_kernel_zero`
checks every hypothesis at horizon `N = 1` for weights
`π = ![1, 5 / 8]`, patience `b = ![1, 4]`, `κ = 1 / 2` and the constant
fixed point `ρ = 1` (since `G = 1 / 2 + (5 / 8) * (4 / 5) = 1`), and
applies `lin_kernel_zero` to an arbitrary direction `X`. NEGATIVE:
`lin_kernel_zero_NEGATIVE` drops the named hypothesis `hκ1 : κ < 1`
with `κ = 20 / 7` on the same weights, patience and fixed point; the
direction with `X 0 = 0`, `X 1 = 1` then solves the linearised
equation (both sides are `7 / 20`), so the kernel is nonzero.
Composition: the file imports `PathUniquenessGeneral` and the headline
composes its sign-propagation core; the witness fixed point is
verified here. Hollow: vanishing of the arbitrary direction is
derived by the headline, not supplied; that `dG` is the derivative
remains open as stated above.
