# Stage 516: MixedCrra

Status: PROVED

File: [`formal/MixedCrra.lean`](../../formal/MixedCrra.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 12 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Households with any constant relative risk aversion together.

Household `h` has relative risk aversion `1 + δ_h` with `δ_h > −1`: above one for `δ_h > 0` (stage 504), log for
`δ_h = 0` (stage 490), below one for `δ_h < 0` (stage 512). All three kinds may be present at once, with different beliefs.
`Val` is the log certainty equivalent, defined at zero wealth when `δ_h < 0`.

(i) `grad_any`: one gradient bound for all `δ > −1`, with a gap that vanishes only at equal state wealth.
(ii) `bound_all`, `mixed_optimal`: portfolios satisfying the Kuhn–Tucker conditions are best among affordable
     portfolios. For `δ < 0` this includes portfolios worth nothing in some states.
(iii) `programme`, `interior`: the programme has a maximiser, and every household's state wealth there is positive.
(iv) `mixed_exists`: an equilibrium exists.
(v) `mixed_unique`: state wealth, capacities and prices of financed projects are unique.

Limits: one period. Risk neutrality (`δ = −1`) and utilities outside the constant relative risk aversion class
are not covered.

Witness/NEGATIVE (fix pass): `mixed_exists_witness` (`δ = ![−1/2, 1]`, payoff `2`); `mixed_exists_hcov_drop_NEGATIVE` drops `hcov` with `hpay` retained — uncovered state wealth is `0`, so no `CEq` exists. Axiom audits for both added.
