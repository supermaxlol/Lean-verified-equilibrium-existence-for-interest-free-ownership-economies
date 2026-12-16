# Stage 395: strict potentials for Debreu's consumers (bounded Lipschitz excess demand)

Status: PARTIAL

Lean 4.35 + Mathlib. 7 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/StrictPotentials.lean`](../../formal/StrictPotentials.lean). Imports `DebreuAssembly` (stage 353) and `StrictRationalisation` (stage 391).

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
