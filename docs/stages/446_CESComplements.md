# Stage 446: CES equilibrium existence for gross complements (0 ≤ σ ≤ 1)

Status: PROVED

File: [`formal/CESComplements.lean`](../../formal/CESComplements.lean). Status: **proved** (2 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 4 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

## Idea
- For `σ ≤ 1` the exponent `1 − σ` is non-negative, so on the price box the CES denominator is bounded by `D = Σ a_k hi_k^(1−σ)`. This bound does not depend on the low price `ε`.
- With `ε ≤ 1`, demand for an issue at price `ε` is at least `W a_j / D`.
- That exceeds supply `θ_j ε` once `ε ≤ W a_j / (D θ_j)`.
- Continuity and the spending bound are as in stage 431, so the stage-414 existence theorem applies.

## Results
- `ces_exists_complements`: an equilibrium exists for `0 ≤ σ ≤ 1`.
- `ces_exists_all`: together with stage 431, an equilibrium exists for every `σ ≥ 0`.

## Open
Uniqueness for `σ < 1`. The gross-substitutes property behind stage 429 fails for complements, so that argument does not carry over.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage446_witness_ces_exists_all` applies `ces_exists_all` to two issues, `θ = ![1,2]`, `K = ![3,4]`, wealth `12`, complements elasticity `σ = 1/2`, weights `![1,3]`: an equilibrium exists.
* NEGATIVE: `stage446_negative_drop_wealth_pos` drops `hW` (`0 < W`) in the same model with `W = -12`, `σ = 1/2`: demand for issue `0` is negative while supply is positive, so no equilibrium exists.
* Hollow test: the witness conclusion is existence of equilibrium prices in the complements regime, and the NEGATIVE is non-existence in the same system; neither restates a hypothesis.
* Composition: OPEN. Uniqueness for `σ < 1` remains open, and the witness does not compose existence with any uniqueness or household-optimality statement. Label unchanged: PROVED.
