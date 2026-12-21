# Stage 660: saving that foresees later transfers, for any CRRA δ > −1

Status: PARTIAL

Scope check: Says it removes 517's limit, but the step exists only given assumed continuity of savings in A. The claims below are limited to what the Lean states.


File: [`formal/ForeseenTransfers.lean`](../../formal/ForeseenTransfers.lean). Axiom audits: 5 qualified `#print axioms` (`ForeseenTransfers.L_concave`, `ForeseenTransfers.opt_exists`, `ForeseenTransfers.saving_unique`, `ForeseenTransfers.step_exists_witness`, `ForeseenTransfers.step_exists_hσY_drop_NEGATIVE`); `evidence/axioms/ForeseenTransfers.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first three, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Stage 517 gets the closed form c = y/(1+γ) because the log certainty equivalent `Val` is log-homogeneous in wealth. A foreseen lump-sum transfer τ_s > 0 next period breaks this: wealth becomes R z + τ, which is no longer proportional to saving. This stage removes 517's limit "later transfers are not foreseen".

- **(i) `rpow_convex_neg`, `M_concave`, `L_concave`, `Llog_concave`.**
  - The CRRA certainty equivalent M(w) = (Σ π w^ρ)^{1/ρ}, with ρ = −δ < 1 and ρ ≠ 0, is concave on positive wealth vectors.
  - Proof: M is homogeneous of degree one and its upper level set {M ≥ 1} is convex. The second fact uses that w^ρ is concave for 0 < ρ < 1 and convex for ρ < 0.
  - So L = log M is concave. The log case (δ = 0) is concave directly.
- **(ii) `opt_exists`, `saving_unique`.** These hold for any concave L that is continuous on positive vectors, with a foreseen τ > 0:
  - V(z) = log(y − q·z) + γ L(R z + τ) has an optimal portfolio, by the compact reduction of stage 654;
  - every optimal portfolio has the same saving q·z, by strict concavity of log.
- **(iii) `step_exists`.** If these unique savings are continuous in the anticipated aggregate (stage 651 `cont_of_unique`), the anticipated aggregate equals the realised one for some A, by stage 654 `cycle_fixed`.

Not claimed:
- uniqueness of the portfolio itself (only saving is unique);
- uniqueness of the step;
- continuity of the transfer in A, which is a hypothesis, as in 654.

The remaining 517 limits are "other utilities" and an elasticity of substitution between consumption now and wealth later other than one.

Limits (actual): `opt_exists` assumes the later-wealth value `L` is continuous on positive vectors, `0 ≤ γ`, positive income and prices, nonnegative returns and a strictly positive foreseen transfer; `saving_unique` additionally assumes `L` concave. `step_exists` assumes the saving rules are continuous in the anticipated aggregate, nonnegative on `Icc 0 Y`, and total saving at most `Y` there; continuity of optimal saving/transfer in `A` is a hypothesis (via 651), not derived, and uniqueness of the portfolio and of the step are not claimed.

## Witness and NEGATIVE

Added in this round (none was present), for the headline leg `step_exists`. `step_exists_witness`: one household (`Fin 1`), bound `Y = 1`, saving rule `σ A = 1 - A` continuous and nonnegative on `Icc 0 1` with total at most `Y`; headline applied by name. `step_exists_hσY_drop_NEGATIVE`: same household and bound, `hY`, `hσ` and `hσ0` retained, named hypothesis `hσY` dropped via `σ A = 2`; no `A ∈ Icc 0 1` equals total saving `2`. This instantiates leg (iii) only; it does not derive the continuity-in-`A` input from `opt_exists`/`saving_unique`.
