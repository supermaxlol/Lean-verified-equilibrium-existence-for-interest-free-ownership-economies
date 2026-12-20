# Stage 1042: UncertainChoice (consumption, saving and labour under uncertainty)

File: [`formal/UncertainChoice.lean`](../../formal/UncertainChoice.lean) (11 audited declarations; imports Mathlib, `StochasticEconomy`, `StochasticOpt`, `LogShock`, `LogShockUnboundedR`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

A log household consumes `c` from wealth `W` and owns the rest, which returns `R s` in state `s`.

**Results.**

* `log_saving_optimal`: consuming `W / (1 + β)` is optimal whatever the returns.
* `risk_irrelevant_log`: the log saving rate does not depend on the return distribution.
* `risk_value`: the value moves by `β` times the change in `E[log R]`.

**Built on.** Stage 730 (`finite_horizon_730`), Stage 746 (`log_shock_746`), Stage 850 (`log_shock_any_R_850`).

Status: **PARTIAL. PROVED for log utility; precautionary saving for other CRRA utility and labour that reacts to future risk are OPEN**.

## Not claimed

Saving under CRRA utility other than log.


Update (Stage 1111): precautionary saving for other CRRA utility is now PROVED for return risk. The saving rate is `κ^{1/γ}`; for `γ > 1` risk raises it, for `γ < 1` risk lowers it. Labour that reacts to future risk stays OPEN.

Alias composition (fix-brief round): `log_saving_policy_composition` applies Stage 730's `finite_horizon_730` and `log_saving_optimal` in one proof, with `log_saving_policy_composition_witness` (one state/action/shock, `β = 1`, `W = 2`) and `log_saving_policy_composition_NEGATIVE` (dropping `hβ`: `β = -2` makes the candidate consumption worse). `log_shock_746` and `log_shock_any_R_850` remain aliases not used in proofs. Labour reacting to future risk remains OPEN; status unchanged (PARTIAL).
