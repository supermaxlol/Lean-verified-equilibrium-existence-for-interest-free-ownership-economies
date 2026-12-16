# Stage 1114: CRRATreeBellman (holding the CRRA tree is optimal)

File: [`formal/CRRATreeBellman.lean`](../../formal/CRRATreeBellman.lean) (10 audited declarations; imports `CRRATree`, `CRRAValueIteration`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PROVED**. Risk aversion not equal to one. Positive ratio and transversality where required remain.

**Results.**

* `K_eq`: the effective weight on saving `K s = β ∑ π s s' (1 + q s')^γ R s s'^{1-γ}` equals `q s ^ γ`. This is Stage 1112's pricing equation in another form.
* `bellman_le`, `bellman_eq`: with `V s W = (1 + q s)^γ W^{1-γ}/(1-γ)`, no saving fraction beats `V` in the one-period Bellman equation for any `γ ≠ 1`, and saving `q s / (1 + q s)` attains it.
* `holding_attains`: that fraction is exactly holding the share. The household consumes `θ Y s` and keeps `θ` in every next state.
* `val_le`, `util_le`: for every history-dependent plan, every horizon and every state, utility plus the discounted terminal `V` is at most `V`. For `γ < 1` every plan's `n`-period utility is at most `V`.
* `split`, `limit_le`: for any `γ ≠ 1`, a plan meeting transversality has limiting utility at most `V`.
* `hold_attains`: the holding plan meets transversality and its utility converges to `V`. Its terminal part is `M^n (1 + q)`, which shrinks like `b^n`.
* `ratio_pos`: the price-dividend ratio is positive in any state with a positive transition weight.
* So `V` is the value of the holder's problem and holding the share is optimal: for `γ < 1` against every plan, for `γ > 1` against every plan meeting transversality.

* `K_eq_needs_fixed_point_NEGATIVE` (NEGATIVE): without the pricing fixed point, the effective weight `K` need not equal `q ^ γ`.

**Built on.** Stage 1112 (`T`, `M`, `Hyp`), Stage 768 (`bound`, `attain`), Stage 769 (`val_le`, `limit_le`, `greedy_attains`, extended to Markov states), Stage 286 (the log case).


## Not claimed

For `γ > 1`, plans that violate transversality, as in Stage 769. The ratio is assumed positive in every state. Households with different `γ`.
