# Stage 671: long-horizon log saving with time-varying prices and dependent states (670's open items)

Status: PARTIAL

File: [`formal/LogHorizonHist.lean`](../../formal/LogHorizonHist.lean). Axiom audits: 4 qualified `#print axioms` (`LogHorizonHist.plan_bound`, `LogHorizonHist.policy_value`, `LogHorizonHist.plan_bound_policy_value_witness`, `LogHorizonHist.policy_value_hrs_drop_NEGATIVE`); `evidence/axioms/LogHorizonHist.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first two, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

This is stage 670 with every input allowed to depend on the history of past states: probabilities, payoffs, prices, and the best log return per unit spent with its portfolio z*. That covers time-varying prices (the history length is the date), Markov states, and any other dependence that does not react to the household's own plan.

- **(i) `plan_bound`.** Every feasible plan over n periods is worth at most a_n·log W + b_n(h). Here a_n is the same as in 670, and b_{n+1}(h) = β·Σ_s π_h(s)·b_n(s::h) + K(ℓ_h, β·a_n).
- **(ii) `policy_value`.** The plan "consume W/(1 + β·a_n) and hold the rest in z*(h)" is feasible and reaches the bound, so it is optimal.

**Consequence:** the consumption rate does not depend on prices, payoffs or beliefs, so 670's limit 1 − β applies unchanged. Only the portfolio follows the current environment.

**Not claimed:** environments that react to the household's own plan; other utilities.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 695, 708: reacting environments (695/708); other utilities OPEN.
- Whatever the list does not cover stays OPEN.

Limits (actual): `plan_bound` assumes nonnegative probabilities summing to one at every history, the supplied bound `hbound` (`L (π h) (R h) z ≤ ℓ h + log (cost (q h) z)` for every nonnegative portfolio with positive cost and payoffs), `β > 0` and a feasible plan; `policy_value` assumes the supplied attaining portfolio `zs` with `cost (q h) (zs h) = 1`, positive payoffs (`hrs`) and `L (π h) (R h) (zs h) = ℓ h` at every history. The existence of `ℓ`/`zs` is not proved here, the environment is exogenous (prices, payoffs and probabilities may depend on history but not on the household's own plan), utility is log, and the horizon `n` is finite (the `1 − β` rate limit is stage 670's, not reproved here).

## Witness and NEGATIVE

Added in this round (none was present), for the headlines `plan_bound` and `policy_value`. `plan_bound_policy_value_witness`: one state and one issue (`Fin 1`), `π = R = q = z* = 1`, `ℓ = 0`, `β = 1 / 2`; both headlines applied by name, so the policy is feasible, attains the bound and is bounded by it. `policy_value_hrs_drop_NEGATIVE`: same state, issue, `π`, `q`, `ℓ`, `z*` and `β`, with `hπ1`, `hzs`, `hq`, `hLs` and `hβ` retained, named hypothesis `hrs` dropped via `R = 0`; every portfolio pays `0`, so the policy is not feasible. The singleton model checks non-vacuity and the necessity of `hrs`; with constant `π`, `R` and `q` it does not exercise genuine history dependence.
