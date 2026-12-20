# Stage 344: Debreu's consumer with weight `p_k`, rationalised with explicit Afriat numbers

Status: PROVED

Lean 4.35 + Mathlib. 33 declarations with qualified `#print axioms` lines (31 previously audited, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; the 2 witness/NEGATIVE declarations below are drafted and pending CI verification). The file contains stages 336 and 339 verbatim, plus the combination below.

## Result
- `weight_pk_explicit`: let `P` be a nonempty set of unit prices with coordinates in `[ε, β]` and `β² ≤ 1 − ε²`. Then the trade `p_k (e_k − p_k p)` is a maximiser on every budget `{y | p·y ≤ 0}`, `p ∈ P`, of one continuous, concave, strictly monotone utility. The Afriat numbers are explicit:
  - `V q = F(q_k)` and `λ q = L(q_k)`, with `L a = a√(1 − a²) e^{−K arccos a}` and `F a = ∫₀^{arccos a} (sin t cos t)² e^{−Kt} dt`;
  - `K = 7/σ` with `σ = 2ε√(1 − ε²)`;
  - `σ/2 · e^{−Kπ/2} ≤ λ ≤ 1`.

## Meaning
This settles the pure weight `A p_k` on `S_ε`, the case that the stage-334 Lipschitz route cannot reach (its relative Lipschitz constant is `≈ 1/p_k`).

## Limits
- Maximiser, not shown unique.
- Only the pure weight; Debreu's `Z_k + A p_k` needs the margin of stage 342, which is not proved.
- The constants are far from sharp.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage344_witness_weight_pk_explicit` applies the headline `weight_pk_explicit` to a concrete two-good instance (single unit price `![3/5, 4/5]`, `ε = 1/2`, `β = 4/5`, `k = 0`) and concludes the continuous, concave, strictly monotone utility maximised by the weight-`p_k` trade on the budget.
* NEGATIVE: `stage344_negative_drop_hP` drops the named hypothesis `hP : ∀ q ∈ P, ∑ s, q s ^ 2 = 1` in the same model with the single price `![1/2, 1/2]`, whose coordinates lie in `[ε, β]` while `∑ s, q s ^ 2 = 1/2`: the retained hypotheses hold, `hP` fails, and the conclusion's budget component would require `1/8 = 0`.
* Hollow test: the witness conclusion is the utility and its maximising property at the stated values, not a supplied hypothesis or unfolded definition; the NEGATIVE computes the budget value of the trade at the stated values and shows that component itself fails.
* Composition: OPEN. The module is Mathlib-only and repeats stages 336 and 339 internally, so composition with earlier stages as separate modules is not claimed. Label unchanged: PROVED for the pure weight `p_k`, with the limits above.
