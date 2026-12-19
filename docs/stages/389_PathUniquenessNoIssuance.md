# Stage 389: path uniqueness at every horizon without issuance (one patience level, or γ < 2)

Status: PARTIAL

Scope check: Title says gamma < 2, but Lean covers only 1 < gamma < 2. The claims below are limited to what the Lean states.


Lean 4.35 + Mathlib. 9 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/PathUniquenessNoIssuance.lean`](../../formal/PathUniquenessNoIssuance.lean).

## What is proved

* `eq_to_fix`: with no issuance (`g = 0`) every equilibrium of the stage 364 model with positive
  returns satisfies `ρ_t = G_t(ρ)^((γ−1)/γ)`, `ρ_t` the product of transformed returns.
* `unique_noissuance`: `g = 0`, `1 < γ < 2`, any households: any two equilibria with positive
  returns coincide at **every horizon**.
* `unique_noissuance_common`: the same for **every γ > 1** when all households share one patience.

## How

Extreme ratios `M, m` of two solutions over dates; the fixed-point equation forces `M = m = 1`.

## Limits (stated honestly)

`g = 0` only (issuance: stage 392). Heterogeneous patience with `γ ≥ 2`: stages 393–394, in a region.
Uniqueness only; existence is stage 364. Positive returns are assumed of both equilibria.
