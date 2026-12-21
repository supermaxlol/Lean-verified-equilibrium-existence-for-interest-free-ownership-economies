# Stage 282 — Heterogeneous risk attitudes: shifted linear sharing

Status: PARTIAL

Scope check: Reading calls the shifted arrangement efficient, but no efficiency theorem is proved and shares are not derived from budgets. The claims below are limited to what the Lean states.


Lean 4.35 + Mathlib. 7 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

Setting: finite states, common beliefs, aggregate output `Y s > 0`. Households differ in a shift `a` of a common-slope (HARA-type) felicity whose marginal utility depends on `y + a`.

- `hara_optimal`: at prices `π s * M (Y s + A)`, the bundle "share `w` of `Y + A` less the shift `a`" is optimal.
- `hara_clears`: these bundles use exactly output.
- `linear_rule`: such a bundle is a share of output plus a state-independent payment, `w * (y + A) - a = w * y + (w * A - a)`.
- `side_payments_cancel`: the payments sum to zero across households.
- `ownership_fails_heterogeneous`: if marginal utilities are `y ^ a` and `y ^ b` and both households optimally hold pure shares at common prices, and output differs between two states, then `a = b`.

Reading: pure constant-share ownership is the equilibrium only with a common risk attitude. With heterogeneous shifts, the efficient arrangement is still a share of output plus riskless transfers that net to zero.

Limits: the full Wilson (1968) converse, that linear sharing is efficient only within the common-slope class, is not proved. The failure result covers power utilities with different exponents, not arbitrary preferences.

Four tests for the headline `ownership_fails_heterogeneous`:
`witness_ownership_fails_heterogeneous` constructs log utility for both
households (exponents a = b = -1), probabilities 1/2, 1/2, prices
![1/4, 1/8], output 2, 4 and shares 1/2, with optimality proved from the
log supergradient inequality, then applies the headline.
`ownership_fails_heterogeneous_NEGATIVE` drops the named hypothesis
`hopt₂` (the second household optimally holds a pure share): with second
felicity -(1 / c) (exponent -2) the bundle ![6/5, 8/5] of the same cost is
strictly better than the half share, every other hypothesis holds, and the
exponents differ. Composition with earlier stages remains OPEN: the
stage-276 first-order condition is inlined and this module does not import
the stage-276 module. Hollow test: equality of exponents is derived
through that first-order condition, not supplied. The four tests here
cover the headline only; `linear_rule` remains an algebraic identity and
the PARTIAL label above stands. No statement changed.
