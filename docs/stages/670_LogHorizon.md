# Stage 670: saving with a long horizon (510's limit "utility looks one period ahead")

Status: PARTIAL (aligned to the `formal/LogHorizon.lean` file header, which says PARTIAL; this note previously said PROVED — label mismatch flagged)

File: [`formal/LogHorizon.lean`](../../formal/LogHorizon.lean). Axiom audits: 5 qualified `#print axioms` (`LogHorizon.plan_bound`, `LogHorizon.policy_value`, `LogHorizon.rate_limit`, `LogHorizon.policy_value_witness`, `LogHorizon.policy_value_hβ_drop_NEGATIVE`); `evidence/axioms/LogHorizon.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile verdict was obtained in the backfill round.

Stages 509, 510 and 517 value consumption now plus the log certainty equivalent of next period's wealth. Here the household plans over n periods with discount factor β > 0. A plan chooses consumption and a portfolio z ≥ 0 at every history and wealth level, subject to c + q·z ≤ W. Final wealth is valued by log. Prices, payoffs and state probabilities are the same each period (i.i.d. states). ℓ is the best expected log return per unit spent, attained by z* (from 536/660/666).

- **(i) `split`, `step_bound`, `step_attained`.** The one-period problem log c + γ·E log(R·z) has value (1+γ) log W + K(γ). It is reached by c = W/(1+γ) with the rest held in z*.
- **(ii) `plan_bound`.** Every feasible plan over n periods has value at most a_n·log W + b_n, where:
  - a_n = 1 + β + … + βⁿ;
  - b_{n+1} = β·b_n + K(β·a_n).
- **(iii) `policy_value`.** The plan "consume W/(1 + β·a_n) and hold the rest in z*" is feasible and reaches the bound, so it is optimal.
- **(iv) `rate_limit`.** For β < 1, the consumption rate tends to 1 − β as the horizon grows.

**Consequence:** a household that looks n periods ahead behaves exactly like the one-period household of 509/510/517 with γ = β·a_n. Its portfolio is the same z*; only the consumption rate changes. The infinite-horizon limit is γ = β/(1−β). So for log utility with i.i.d. states, looking one period ahead loses no generality, and 510's cycle carries over with γ replaced by β·a_n.

**Not claimed:** infinite-horizon optimality as a separate theorem (only the limit of the finite-horizon rates); time-varying prices or Markov states; other utilities.

Update (Stage 1116): infinite-horizon optimality of the rate `1 - β` is now a separate theorem, for any deterministic positive return path.

Limits (actual): `policy_value` assumes `β > 0` (`hβ`), probabilities summing to one, and a supplied portfolio `zs ≥ 0` with `cost q zs = 1`, positive return in every state and `L π R zs = ℓ`; that `ℓ` bounds every portfolio's expected log return is the separate hypothesis of `plan_bound`/`step_bound`, not proved here. The horizon is finite, states are i.i.d. and utility is log; infinite-horizon optimality is not claimed by this stage (only the `rate_limit` limit, with stage 1116 separate as noted above).

## Witness and NEGATIVE

`policy_value_witness`: one state and one issue (`Fin 1`), `π = R = q = 1`, `ℓ = 0`, `zs = 1`, `β = 1/2`; `policy_value` applied by name. `policy_value_hβ_drop_NEGATIVE`: same market and portfolio with `β = 0`; `hπ1`, `hzs`, `hq`, `hrs` and `hLs` retained, `hβ` dropped, and the policy saves nothing so its portfolio costs `0`, violating feasibility's positive-cost requirement.
