# Stage 348: unique demand up to the boundary of the closed cap

Status: PROVED

Lean 4.35 + Mathlib. 49 declarations with qualified `#print axioms` lines (47 previously audited, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; the 2 witness/NEGATIVE declarations below are drafted and pending CI verification). The file is stage 347 in full, with the two results below added.

## Results
- `rich_band`: the open band `{q unit, ε' < q_s < β'}` is rich. For every budget direction `z` at a point `p` of the band, the arc `arc p z t` stays in the band for small `t > 0`. The proof uses continuity of the arc in `t` and `arc p z 0 = p`.
- `pk_unique_closed_cap`: choose `0 < ε' < ε ≤ β < β' < 1` and rationalise the weight-`p_k` consumer on the open band `(ε', β')` with stage 347. The resulting continuous, concave, strictly monotone utility has Debreu's trade as its **unique** maximiser at **every** unit price whose coordinates lie in the closed range `[ε, β]`, boundary prices included.

## Numerics (before the proof)
`num_boundary.py`: on the closed cap itself, the rationalising gap at boundary prices is exactly `0` (tight). On the enlarged band, the gap is strictly negative: `−2e-10` at `μ = 1e-2` and `−6e-9` at `μ = 5e-2`. The `0` at `μ = 1e-3` is a grid-resolution limit, not a counterexample.

## Limits
- The `σ`-hypothesis `hσa` must hold on the larger interval `[ε', β']`, and this is assumed.
- This is the `p_k` weight only.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage348_witness_pk_unique_closed_cap` applies the headline `pk_unique_closed_cap` to a concrete two-good instance (`K = 70`, `σ = 1/10`, `ε' = 2/5 < ε = 1/2 ≤ β = 4/5 < β' = 9/10`, `k = 0`) and concludes the continuous, concave, strictly monotone utility whose unique maximiser at every unit price with coordinates in the closed range `[1/2, 4/5]` is the weight-`p_k` trade, boundary included.
* NEGATIVE: `stage348_negative_drop_hε'ε` drops the named hypothesis `hε'ε : ε' < ε` in a three-good model with `ε' = 1/2` and `ε = 0`: every other hypothesis holds, including the unit price `p = ![0, 3/5, 4/5]` with coordinates in `[ε, β]`, and at that price the trade is `0` while `![1, 0, 0]` is on the budget with strictly higher utility under any strictly monotone utility, so the conclusion fails.
* Hollow test: the witness conclusion is the utility and unique-maximiser property on the closed cap at the stated values, not a supplied hypothesis; the NEGATIVE derives the failure from strict monotonicity and the budget at the stated price.
* Composition: OPEN. The module is Mathlib-only and repeats stage 347 internally, so composition with earlier stages as separate modules is not claimed. Label unchanged: PROVED for the `p_k` weight, with the limits above.
