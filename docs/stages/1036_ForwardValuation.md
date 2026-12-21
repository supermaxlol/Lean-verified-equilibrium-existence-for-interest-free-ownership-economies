# Stage 1036: ForwardValuation (forward valuation by contraction, beyond Stage 795)

File: [`formal/ForwardValuation.lean`](../../formal/ForwardValuation.lean) (22 audited declarations; imports Mathlib). Backfill status: **not compiled** in this round; no CI verdict in evidence for the added declarations.

Stage 795 priced a unit by the discounted value of its later payouts. There the payouts depend on
the holdings that buyers choose, so the value is a fixed point of `V ↦ C(holdings(V))`. Existence
needed Brouwer and 399's cost-demand condition on a whole box (`forward_exists`). Uniqueness needed
a contraction hypothesis on `C ∘ holdings` (`forward_unique`). This stage treats a dividend stream
that does not depend on holdings. Then neither condition is needed: the valuation operator itself
is a contraction.

**Setting.** A dividend sequence `d : ℕ → ℝ`, bounded but of any sign, and `0 ≤ β < 1`. The value
`v_t` at date `t` satisfies `v_t = d_t + β v_{t+1}` (`Solves`). On bounded sequences (`ℕ →ᵇ ℝ`,
sup metric) this is the fixed-point problem of `T v = d + β · (shift v)` (`T`, `T_apply`).

**Contraction and the forward value.**

* `T_dist`, `contracting`: `dist (T v) (T w) ≤ β dist v w`.
* `value`, `value_fixed`, `value_unique`: by Banach's theorem the forward value exists and is the
  only bounded fixed point. `tendsto_iterate`: iteration from any bounded start converges.
  `iterate_rate`: the error after `n` steps is at most `dist v₀ (T v₀) βⁿ / (1 - β)`.
* `dsum`: `Σ_k β^k d_{t+k}`, the same form as Stage 795's `pv` with payouts that do not depend on
  holdings. `dsum_summable`, `dsum_abs_le`: it converges and `|dsum t| ≤ D / (1 - β)` when
  `|d| ≤ D`. `dsum_solves`: it solves the recursion.
* `value_eq`: the forward value is the discounted sum at every date.
* `exists_unique_bounded`: on plain sequences, the discounted sum is a bounded solution, and
  every bounded solution equals it.
* `dsum_mem`: with `0 ≤ d ≤ D` the value lies in `[0, D / (1 - β)]`, Stage 795's box.

**Boundary.**

* `unroll`: any solution satisfies `v_t = Σ_{k<n} β^k d_{t+k} + β^n v_{t+n}`.
* `beta_one_no_bounded` (**NEGATIVE**): `β = 1`, `d = 1`: no bounded solution.
* `beta_ge_one_not_unique` (**NEGATIVE**): `β ≥ 1`, `d = 0`: `0` and `(1/β)^t` are both bounded
  solutions.
* `unbounded_no_bounded` (**NEGATIVE**): `0 < β < 1`, `d_t = (1/β)^t`: no bounded solution.
  `unbounded_not_summable`: the discounted sum diverges.
* `bubble_solves`, `bubble_unbounded`: for `0 < β < 1`, adding `c (1/β)^t` to a solution gives
  another solution, unbounded when `c ≠ 0`. Uniqueness holds only among bounded sequences. Stage
  1037 rules such terms out by transversality.

**Backfill.** `witness_1036` applies `exists_unique_bounded` by name at `β = 1/2`, constant
dividend `d = 1`, bound `D = 1`. `negative_1036_drop_hβ1` drops the named hypothesis
`hβ1 : β < 1` at `β = 1` (with `hβ0` still holding): no bounded solution exists. Qualified
`#print axioms` added for both; not compiled, no CI verdict in evidence. Label aligned with
the formal header (**PROVED**, boundary **NEGATIVE**); no mismatch, no upgrade.

Status: **PROVED** for the claims above. The boundary results are **NEGATIVE**.

## Not claimed

Payouts that depend on holdings. That is Stage 795's setting, and its conditions are still needed
there. Stochastic dividends and state-dependent discounting. The module does not import Stage
795's `ForwardFormation` (its dependency chain is not in the local build); `dsum` is written in the
same form as its `pv`.
