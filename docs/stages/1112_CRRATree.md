# Stage 1112: CRRATree (the ownership tree with CRRA households)

File: [`formal/CRRATree.lean`](../../formal/CRRATree.lean) (9 audited declarations; imports `LucasTree`, `BellmanContraction`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Optimality updates are conditional. Risk aversion not equal to one and transversality where required remain.

**Results.**

* `ratio_exists`: there is exactly one price-dividend ratio `q` with `q s = ∑ M s s' (q s' + 1)`, `M s s' = β π s s' (Y s' / Y s)^{1-γ}`, and value iteration converges to it from any start (Stage 258's Blackwell theorem).
* `ratio_nonneg`: the ratio is nonnegative.
* `crra_euler`: the tree price `p s = q s Y s` satisfies the CRRA Euler equation `p s Y s^{-γ} = β ∑ π s s' Y s'^{-γ} (p s' + Y s')`.
* `every_holder_euler`: a household holding a constant share `θ > 0` and consuming `θ Y s` meets its own Euler equation at these prices. The share cancels, so one price serves every household.
* `log_case`: at `γ = 1` the ratio is Stage 286's constant `β / (1 - β)`.
* `crra_clears`: constant shares summing to one consume exactly output (Stage 286).

* `no_ratio_without_discount_NEGATIVE` (NEGATIVE): without the row bound below one, the pricing operator can have no fixed point.

**Built on.** Stage 258 (`blackwell_fixed_point`), Stage 286 (`tree_clears`, and the log price it recovers).


## Not claimed

Optimality of holding the share against every plan for `γ ≠ 1`: only the Euler equation is shown (Stage 286 has the Bellman inequality for log). Households with different `γ`. The row-sum condition `∑ M s s' ≤ b < 1` is assumed, not derived.

Update (Stage 1114): holding the share is now PROVED optimal for every `γ ≠ 1`. The value is `(1 + q s)^γ W^{1-γ}/(1-γ)`; no plan beats it (for `γ > 1`, among plans meeting transversality), and holding attains it.
