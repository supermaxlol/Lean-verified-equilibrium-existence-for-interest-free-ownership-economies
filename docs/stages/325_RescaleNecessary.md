# Stage 325: The rescaling in stage 323 is necessary

Status: NEGATIVE

Lean 4.35 + Mathlib. 11 declarations with qualified `#print axioms` lines (9 previously audited, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; the 2 witness/NEGATIVE declarations below are drafted and pending CI verification).

## Results
- `excess_lower`: if every consumer's consumption is nonnegative, aggregate excess demand in good `i` is at least `-(∑ₖ eₖᵢ)`, minus the total endowment of `i`.
- `not_realizable`: an excess-demand vector below that bound in some good is not the aggregate excess demand of any nonnegative allocation.
- `scale_bound`: if `λ z` is realized and `zᵢ < 0`, then `λ ≤ (∑ₖ eₖᵢ) / (-zᵢ)`.
- `zbad` and its lemmas (`zbad_walras`, `zbad_homogeneous`, `zbad_continuousOn`): the field "sell `M` of good `i`, buy its value in good `j`" satisfies Walras' law at every positive price, is homogeneous of degree zero, and is continuous on the positive orthant.
- `rescale_necessary`: for every endowment profile and any two distinct goods, there is a continuous, degree-zero homogeneous field satisfying Walras' law that no nonnegative allocation realizes exactly at any price.
- `scale_forced`: for that field with size `M > 0`, any scale at which it is realized is at most `(∑ₖ eₖᵢ) / M`.

## Reading
Stage 323 realizes a positive multiple of an arbitrary Walras-law field from arbitrary endowments. This stage shows the multiple cannot be dropped. The obstruction is elementary: with nonnegative consumption, households can sell at most what they own. So a field asking for more net sales of a good than the economy's total endowment cannot be met, and the admissible scale shrinks in proportion.

## Limits
- The counterexample field is unbounded in `M`. For a bounded field, a fixed scale works whenever its bound sits below the endowments. That is the rescaling in stage 323 read in reverse, and it is not restated here.
- Nonnegative consumption is the only constraint used. Other consumption sets give other bounds.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage325_witness_rescale_necessary` applies the headlines `rescale_necessary` and `scale_bound` to a concrete one-consumer, two-good instance (endowments identically `1`, goods `0 ≠ 1`): some continuous, degree-zero homogeneous Walras field is realized by no nonnegative allocation at any price, and `z = ![−2, −2]` realized at scale `λ = 1/2` by zero consumption meets the scale bound with equality.
* NEGATIVE: `stage325_negative_drop_hzi` drops the named hypothesis `hzi : z i < 0` of `scale_bound` in the same one-consumer model (one good, endowment `1`, consumption `21` realizing `λz` with `λ = 10`, `z = 2`): nonnegative consumption and exact realization hold, but the conclusion `10 ≤ −1/2` fails, so the sign hypothesis is necessary — only net sales are bounded by endowments.
* Hollow test: the witness conclusions are the existential unrealizable field with its three regularity properties and the tight scale bound, not supplied hypotheses, structure fields, or unfolded definitions; the NEGATIVE conclusion is a genuine failure of the scale bound, not a restated assumption.
* Composition: OPEN. The witness is not composed with stage 323's `mantel_any_endow` (a different module; this file imports only Mathlib) to show its `λ` respects this bound. Label unchanged: NEGATIVE, with the limits above.
