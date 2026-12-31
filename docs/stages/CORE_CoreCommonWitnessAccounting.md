# Common-witness accounting obstruction and incompatibility

Module: `formal/CoreCommonWitnessAccounting.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

This module formalises the accounting obstruction between the original physical-capital complete-loop equilibrium and the secondary-claims equilibrium.

## Main results

- `complete_stands_force_unit_price`: if the same physical-capital path and household holdings satisfy both clearing equations, then the market value of outgoing claims equals physical capital at every node. Since capital is positive under `Stands`, the secondary-market claim price is exactly one at every node.
- `complete_stands_incompatible_NEGATIVE`: in the parameter region covered by `CoreUnifiedFlagship.flagship_price_one_impossible_NEGATIVE`, no common tuple can satisfy both `Complete` and `Stands` while sharing the same capital path and household claim plans. The proof combines the two clearing identities with the existing high-initial-capital unit-price impossibility theorem.

## Interpretation

The result distinguishes physical capital from market capitalisation. The original complete-loop clearing identity is `z n 0 = ∑ j, a j n`. The secondary-claims market clears value, `v n = ∑ j, a j n`. Requiring both for the same plans forces `v n = z n 0`, and therefore a unit claim price. The flagship counterexample rules out that price throughout the stated high-capital parameter region.

## Scope boundaries

This is a same-tuple incompatibility result, not a general non-existence theorem for either economy. It does not rule out two distinct equilibrium tuples, an explicit mapping that preserves the distinction between physical capital and market value, or a reformulated self-governing model with secondary claims as primitives. A unified secondary-claims governance equilibrium remains open.

The negative theorem retains the hypotheses of the underlying flagship result: a regular productive network, positive sector coefficients, steady growth satisfying `GrowOK`, a household with positive initial ownership and the stated patience condition, and initial capital above the derived threshold. No claim is made outside that parameter region.

## Verification

Both audited declarations are checked using only `propext`, `Classical.choice`, and `Quot.sound`.
