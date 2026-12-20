# Stage 395: strict potentials for Debreu's consumers (bounded Lipschitz excess demand)

Status: PARTIAL

Lean 4.35 + Mathlib. 9 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/StrictPotentials.lean`](../../formal/StrictPotentials.lean). Imports `DebreuAssembly` (stage 353) and `StrictRationalisation` (stage 391).

## What is proved

`strict_debreu_assembly`: a Walras excess demand that is **bounded and Lipschitz** on the price
cap is, at every price of the cap, the sum of `n` trades, each the **unique** maximiser of a
continuous, **strictly concave, strictly monotone** utility. This strengthens stage 353 (concave,
strictly monotone, uniqueness not proved).

## How

`strict_weight`: Debreu's weight `A p_k + Z_k` has Afriat inequalities that are strict for
`p ≠ q`; `perturb_strict` keeps half the margin; stage 391 turns these into strict utilities.

## Limits (stated honestly)

Bounded Lipschitz excess demand only. Debreu (1974) needs only continuity; strict SMD for merely
continuous excess demand remains open. `ν > 0` required; constants are not sharp.

Four tests (fix brief section 1). Witness:
`witness_strict_debreu_assembly` checks every hypothesis for two goods
with `K = 20`, `σ = 4 / 5`, `μ = 1 / 40`, cap coordinates in
`[1 / 2, 4 / 5]` (containing `![3 / 5, 4 / 5]`), `ν = 1 / 100`, zero
excess demand, `A = 10000`, `M = Lz = 0`, `δ0 = 1 / 2`, and applies
`strict_debreu_assembly`. NEGATIVE: `strict_debreu_assembly_NEGATIVE`
drops the named hypothesis
`hW : ∀ p ∈ capSet n ε β, WeightPkReduction.dot p (z p) = 0` with
constant excess demand `z p = ![1, 0]` and bound `M = 1`; every other
hypothesis holds, but Walras' law fails at `p = ![3 / 5, 4 / 5]` and
the trades there sum to `16 / 25` in coordinate `0`, not `1`, so the
decomposition conclusion fails. Composition: the file imports
`DebreuAssembly` and stage 391, and the headline composes
`strict_rationalisation` with Debreu's trade; the witness data are
restated here. Hollow: the utilities, their strict concavity and
monotonicity, unique maximality and the decomposition are derived by
the headline.
