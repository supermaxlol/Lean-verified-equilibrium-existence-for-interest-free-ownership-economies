# Stage 357: the long-run distribution, wealth-dependent access, growth, and forward-looking saving

Status: PARTIAL

Lean 4.35 + Mathlib. 29 declarations with qualified `#print axioms` lines (27 previously audited, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; the 2 witness/NEGATIVE declarations below are drafted and pending CI verification). Source: [`formal/LongRunOwnership.lean`](../../formal/LongRunOwnership.lean).

Builds on the stage-356 issuance equilibrium (definitions restated here so the file stands alone).

* Long-run distribution (`stationary_exists`, `stationary_fixed`, `stationary_unique`,
  `fixed_form`): with full access and any `σ > 0`, there is exactly one long-run distribution.
  It has the closed form `x h = g σ c / (1 + g − l s h)`, where `l` solves `∑ x h = 1`.
* Its properties: every share is at least `g σ c / (1 + g)` (`stationary_floor`); more patient
  households hold strictly more (`stationary_monotone`, `stationary_l_pos`); with a common saving
  rate it is the equal distribution (`common_stationary`); the return is `l / (1 + g (1 − σ))`
  (`stationary_return`).
* Wealth-dependent access (`above`, `pathA`): only households holding at least `θ` take part in
  the pro rata part. `trapped`: below the threshold, a household whose saving rate is at most `κ`
  times the lowest stays below forever when `κ θ + g σ c ≤ (1 + g) θ`; `trapped_decay`: with no
  equal part it is diluted geometrically. `escape`: when `θ < g σ c / (1 + g − lo/hi)`, every
  household eventually holds more than `θ` for good. `common_dichotomy`: with a common saving rate
  the line is exactly `σ c` against `θ`.
* Growth (`growth_gap`, `growth_gap_lower`, `common_no_cost`, `pro_rata_growth_limit`): the
  aggregate saving rate falls short of the highest by at most the spread of patience times the
  share not held by the most patient, and by at least the gap to the second-highest times that
  share. Under pro rata issuance it tends to the highest rate; with equal patience the issuance
  rule costs no growth.
* Forward-looking CRRA saving (`fut`, `fsave`, `fut_recursion`, `recursion_unique`,
  `fut_compare`, `save_ratio`, `forward_takes_all`): the Euler-and-budget recursion
  `u t = b r t (1 + u (t + 1))` (with `b = β ^ (1/γ)`, `r t = R (t+1) ^ ((1−γ)/γ)`) has exactly
  one bounded solution, the discounted sum `fut`. A less patient household's sum is at most
  `b k / b h` times the more patient one's, at every date and along any bounded return path, so
  its saving rate is at most a fixed fraction `ρ < 1` of the other's. Under pro rata issuance the
  most patient household therefore takes everything, along any return path with
  `0 < r t ≤ rhi`, `b h rhi < 1`, including an equilibrium one.

Limits: saving is characterised by the Euler equation and budget, not derived from a utility
maximisation proof; existence of a perfect-foresight equilibrium path with forward-looking saving
is not proved (the result holds on any such path); convergence to the long-run distribution is
not proved; access and patience are exogenous.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage357_witness_stationary_exists` applies the headline `stationary_exists` to a concrete two-household instance (`g = 1`, `σ = 1/2`, `c = 1/2`, saving rates `s = ![1/4, 1/2]`) and concludes the existence of the multiplier `l ≥ 0` with all denominators `1 + g - l * s h` positive and `F g σ c s l = 1`, giving the long-run distribution.
* NEGATIVE: `stage357_negative_drop_hσ` drops the named hypothesis `hσ : 0 < σ` in the same model with `σ = 0`, so there is no equal part of issuance: every other hypothesis holds, and the conclusion fails since every candidate stationary share is then `0`, so `F g σ c s l = 0 ≠ 1` for every `l`.
* Hollow test: the witness conclusion is the existence of the multiplier and the normalisation `F g σ c s l = 1` at the stated values, not a supplied hypothesis; the NEGATIVE evaluates `F` at `σ = 0`.
* Composition: OPEN. The module is Mathlib-only, the stage-356 definitions are restated, and convergence to the long-run distribution is not proved. Label unchanged: PARTIAL, with the limits above.
