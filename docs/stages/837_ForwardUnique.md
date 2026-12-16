# Stage 837 — ForwardUnique (uniqueness of the forward-looking equilibrium without a contraction)

Status: **PROVED**. Uniqueness is conditional on monotonicity and strict subhomogeneity, or antitonicity in one state. Those properties are not shown for the Stage 788 map in general.

File: [`formal/ForwardUnique.lean`](../../formal/ForwardUnique.lean) (4 theorems; imports ForwardFormation). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 4 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

795 proves the forward-looking equilibrium unique when `V ↦ C(holdings(V))` is a contraction. Here two conditions of
a different kind give uniqueness without a Lipschitz constant below one.

## Proved

**`fixed_unique_concave`, `forward_unique_concave`** (several states). Suppose `Φ(V) = C(holdings(V))` is monotone (a
higher continuation value in every state does not lower the cycle's payout in any state) and strictly
sub-homogeneous on positive values (`λ Φ(V) < Φ(λV)` in every state for `0 < λ < 1`, as with concave payouts). Then
there is at most one forward-looking equilibrium with positive continuation values, and its price and holdings are
unique. The proof is the Krasnoselskii argument: the largest `μ` with `μV ≤ W` must be at least one.

**`fixed_unique_anti`, `forward_unique_anti`** (one state). If `Φ` is antitone (a higher value lowers the payout, for
example through dilution of a per-unit payout), the equilibrium is unique.

## Not claimed

- That the 788 cycle's `Φ` has either property in general. Without one of these conditions or 795's contraction,
  uniqueness is not proved.
- Antitone uniqueness with several states (an antitone map on a box can have many fixed points).
