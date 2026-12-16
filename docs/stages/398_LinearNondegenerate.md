# Stage 398: the linearised no-issuance path equation has only the zero solution

Status: PARTIAL

Lean 4.35 + Mathlib. 1 audited declaration, `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/LinearNondegenerate.lean`](../../formal/LinearNondegenerate.lean).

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
