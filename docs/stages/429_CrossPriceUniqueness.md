# Stage 429: uniqueness with cross-price effects

Status: PROVED

File: [`formal/CrossPriceUniqueness.lean`](../../formal/CrossPriceUniqueness.lean). Status: **proved** (5 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 7 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

## Results
- `no_rise`, `cross_unique`: the stage-414 multi-issue equilibrium is unique when demand for
  each issue may depend on all issue prices, provided
  - `GrossSubst`: raising another issue's price does not lower demand for `j`;
  - `ScaleSpend`: scaling all prices up by `r > 1` does not raise spending on any issue.
  Proof: at the issue with the largest price ratio `r = q'_j / q_j > 1`, spending at `q'` is at
  most spending at `q`, while issue proceeds `q · min(θq, K)` are strictly increasing (421).
- `ces_grossSubst`, `ces_scale`, `ces_unique`: CES demand across issues,
  `D_j(q) = W a_j q_j^(−σ) / Σ_k a_k q_k^(1−σ)`, satisfies both conditions for every `σ ≥ 1`,
  so its equilibrium is unique. For `σ > 1` demand for each issue depends on every price.

## Limits
- Existence for CES is not proved here.
- Gross complements (`σ < 1`) are not covered.
- Without the scale condition uniqueness fails (425 `flat_demand_two_equilibria`).

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage429_witness_ces_unique` applies `ces_unique` to two issues, `θ = ![1,2]`, `K = ![3,4]`, CES wealth `12`, `σ = 2`, weights `![1,3]`: any two equilibria have equal prices.
* NEGATIVE: `stage429_negative_drop_scale_spend` drops `hsc` (`ScaleSpend`) of `cross_unique` in the two-issue model with `θ = K = ![1,1]`: flat demand satisfies `GrossSubst` yet has equilibria at `![1,1]` and `![2,2]`.
* Hollow test: the witness conclusion is price uniqueness for the CES system, and the NEGATIVE exhibits two distinct equilibria satisfying the remaining condition; neither is a supplied hypothesis.
* Composition: OPEN. The witness does not compose CES uniqueness with CES existence (stage 431) inside this file, and the NEGATIVE does not show `ScaleSpend` is necessary for every demand system. Label unchanged: PROVED.
