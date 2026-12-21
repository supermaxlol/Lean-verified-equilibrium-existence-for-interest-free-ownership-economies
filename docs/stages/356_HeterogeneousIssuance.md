# Stage 356: the issuance equilibrium with different patience and unequal access

Status: PROVED

Lean 4.35 + Mathlib. 27 declarations with qualified `#print axioms` lines (25 previously audited, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; the 2 witness/NEGATIVE declarations below are drafted and pending CI verification).

Stage 263 assumed that every household has the same patience, the same saving rate and the same
access to new units. This stage drops all three inside the same equilibrium. Household `h` saves
the fraction `s t h` of its wealth in period `t`; only households in an access set `A` take part in
the pro rata part of issuance; a fraction `σ` of new units is issued equally (`c = 1/N` each) to every
household.

## Results
- **Equilibrium** (`aggregate_demand`, `clearing_unique`, `clearing_exists`, `equilibrium_return`):
  the units market clears exactly at `Q = B D / (1 − B)`, where `B = ∑ s h x h` is the wealth-weighted
  saving rate, and the gross return on ownership is `1 / B`. `B` lies between the lowest and highest
  saving rates (`B_ge`, `B_le`).
- **Shares come from clearing** (`units_share`): household `h` ends the period with unit share
  `s h x h / B`. Its consumption share equals its wealth share exactly when its saving rate equals
  the aggregate one (`consumption_share_iff`).
- **Consistency** (`reduces_to_common`): with a common saving rate and full access, the step is
  exactly stage 263's issuance rule.
- **Well defined** (`step_sum`, `path_pos_sum`): shares stay positive and sum to one.
- **Floor** (`floor_every_step`): every household, with or without access, holds at least
  `g σ c / (1 + g)` after every period.
- **Patience concentrates** (`pro_rata_closed`, `ratio_bound`, `ratio_vanishes`,
  `most_patient_takes_all`): under pro rata issuance with full access, shares are
  `P_n(h) x0 h / ∑ P_n(k) x0 k` with `P_n(h) = ∏ s t h`. If every other household's saving rate stays
  below a fixed fraction `ρ k < 1` of household `h`'s, then `h`'s share tends to one.
- **For log utility** (`log_takes_all`, saving rate `β h`) and **CRRA with a common `γ`**
  (`crra_ratio`, `crra_takes_all`, saving-rate ratio `(β k / β h)^(1/γ)` at every return), the most
  patient household takes everything along any positive return path.
- **Exclusion dilutes** (`excluded_step`, `excluded_dilution`): a household outside `A` receives only
  the equal part. With `σ = 0` its share is at most `(κ / (1 + g))^n` of its start, where its saving rate
  is at most `κ` times the lowest rate.
- **Equal issuance protects the excluded** (`excluded_floor`, `excluded_floor_eventually`,
  `common_rate_level`): with `σ > 0`, an excluded household's share eventually exceeds any level below
  `g σ c / (1 + g − lo/hi)`; with a common saving rate that level is `σ c = σ / N`.

## Reading
Concentration in this model comes from exactly the differences that stage 263 assumed away.
Different patience under pro rata issuance concentrates ownership on the most patient household,
and exclusion from new units dilutes a household towards zero. A universal equal part of issuance
gives every household a floor in every period.

## Limits
- Saving rates are taken as given paths. For log utility `s = β` is the optimal rule (stages 258, 264);
  for CRRA the stationary rate is used, not the full transition-path optimum.
- Access is a fixed set `A`; why some households lack access is not modelled.
- Patience and access are exogenous. Welfare, control and growth effects of the issuance rule are not
  part of this release.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage356_witness_most_patient_takes_all` applies the headline `most_patient_takes_all` to a concrete two-household instance (`g = 1`, `c = 1/2`, saving rates `![1/4, 1/2]` at every date, `x0 = ![1/2, 1/2]`, most patient household `h = 1`, ratios `ρ = ![1/2, 0]`) and concludes household `1`'s share under pro rata issuance tends to `1`.
* NEGATIVE: `stage356_negative_drop_hr` drops the named hypothesis `hr : ∀ k, k ≠ h → ∀ t, s t k ≤ ρ k * s t h` in the same model with equal saving rates `![1/2, 1/2]` at every date: every other hypothesis holds, `hr` fails at `k = 0`, and by the closed form `pro_rata_closed` household `1`'s share is `1/2` at every date, so the conclusion fails.
* Hollow test: the witness conclusion is the convergence of the share to `1` at the stated values, not a supplied hypothesis; the NEGATIVE computes the share at every date from the closed form.
* Composition: OPEN. The module is Mathlib-only, saving rates are taken as given paths, and access and patience are exogenous. Label unchanged: PROVED, with the limits above.
