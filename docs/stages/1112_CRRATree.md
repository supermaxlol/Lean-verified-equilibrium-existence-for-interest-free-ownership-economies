# Stage 1112: CRRATree (the ownership tree with CRRA households)

File: [`formal/CRRATree.lean`](../../formal/CRRATree.lean) (11 audited declarations; imports `LucasTree`, `BellmanContraction`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. Optimality updates are conditional. Risk aversion not equal to one and transversality where required remain. Label note: the formal header states no explicit PROVED/PARTIAL label; this note's PARTIAL label is retained and not upgraded (see the Stage 1114 update below).

**Results.**

* `ratio_exists`: there is exactly one price-dividend ratio `q` with `q s = ∑ M s s' (q s' + 1)`, `M s s' = β π s s' (Y s' / Y s)^{1-γ}`, and value iteration converges to it from any start (Stage 258's Blackwell theorem).
* `ratio_nonneg`: the ratio is nonnegative.
* `crra_euler`: the tree price `p s = q s Y s` satisfies the CRRA Euler equation `p s Y s^{-γ} = β ∑ π s s' Y s'^{-γ} (p s' + Y s')`.
* `every_holder_euler`: a household holding a constant share `θ > 0` and consuming `θ Y s` meets its own Euler equation at these prices. The share cancels, so one price serves every household.
* `log_case`: at `γ = 1` the ratio is Stage 286's constant `β / (1 - β)`.
* `crra_clears`: constant shares summing to one consume exactly output (Stage 286).

* `no_ratio_without_discount_NEGATIVE` (NEGATIVE): without the row bound below one, the pricing operator can have no fixed point.
* `ratio_exists_witness`: witness applying `ratio_exists` by name on `Unit` at `β = b = 1 / 2`, `γ = 2`, `π = Y = 1` (the row of `M` sums to `1 / 2`), giving the unique ratio reached by value iteration; `ratio_exists_NEGATIVE_dropping_hrow` (NEGATIVE) is the same one-state model at `β = 1`, dropping the single named hypothesis `hrow` (rows of `M` sum to at most `b`): the row sums to `1`, the operator sends `q` to `q + 1`, and no fixed point exists. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 258 (`blackwell_fixed_point`), Stage 286 (`tree_clears`, and the log price it recovers).


## Not claimed

Optimality of holding the share against every plan for `γ ≠ 1`: only the Euler equation is shown (Stage 286 has the Bellman inequality for log). Households with different `γ`. The row-sum condition `∑ M s s' ≤ b < 1` is assumed, not derived.

Update (Stage 1114): holding the share is now PROVED optimal for every `γ ≠ 1`. The value is `(1 + q s)^γ W^{1-γ}/(1-γ)`; no plan beats it (for `γ > 1`, among plans meeting transversality), and holding attains it.
