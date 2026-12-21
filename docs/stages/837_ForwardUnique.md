# Stage 837 — ForwardUnique (uniqueness of the forward-looking equilibrium without a contraction)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim, and no label is upgraded). Uniqueness is conditional on monotonicity and strict subhomogeneity, or antitonicity in one state. Those properties are not shown for the Stage 788 map in general.

File: [`formal/ForwardUnique.lean`](../../formal/ForwardUnique.lean) (6 theorems; imports ForwardFormation). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations, but their audit output is not in evidence.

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

## Witness and NEGATIVE (backfill)

The formal file carried no witness/NEGATIVE pair and there is no separate `Witness837` module, so an in-file pair was added. `fixed_unique_concave_witness` applies `fixed_unique_concave` by name at two states with `Φ V s = (V s + 1) / 2`, monotone and strictly sub-homogeneous. `fixed_unique_concave_NEGATIVE` takes the identity map on the same two states, dropping the single named hypothesis `hsub` (strict sub-homogeneity, while `hmono` still holds); the constant values `1` and `2` are then distinct positive fixed points.
