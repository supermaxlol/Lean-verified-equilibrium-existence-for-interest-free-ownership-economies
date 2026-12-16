# Stage 1111: CRRAPrecaution (precautionary saving for every CRRA level)

File: [`formal/CRRAPrecaution.lean`](../../formal/CRRAPrecaution.lean) (9 audited declarations; imports `CRRAVerification`, `UncertainChoice`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PROVED**. Finite return risk comparison only. Labour income risk and infinite support are not covered.

**Results.**

* `sstar_eq`: the optimal saving rate of Stage 769 is `s* = κ^{1/γ}`, with `κ = β R^{1-γ} E[ρ^{1-γ}]`.
* `sstar_strictMono`: the saving rate rises strictly with `κ`.
* `moment_ge`, `moment_le`: for `γ > 1`, `E[ρ^{1-γ}] ≥ (E ρ)^{1-γ}`; for `γ < 1` the reverse. The proof is Stage 768's tangent bound `key`.
* `precautionary`: for `γ > 1`, the household saves at least as much facing the risky return as facing the sure return with the same mean.
* `risk_lowers_saving`: for `γ < 1`, it saves at most as much.
* `log_neutral`: at log utility the saving rate does not depend on risk (Stage 1042).
* `saving_continuous_R`: the saving rate is a continuous function of the sure return `R > 0`, through `κ` alone.

* `precautionary_needs_gamma_NEGATIVE` (NEGATIVE): at `γ = 1 / 2`, risk lowers saving. The precautionary inequality for `γ > 1` fails.

**Built on.** Stage 768 (`kap`, `Astar`, `key`, `pow_root`, `kap_pos`), Stage 769 (`sstar`), Stage 1042 (`risk_irrelevant_log`).


## Not claimed

Labour that reacts to future risk. Risk to labour income (only the return is risky). Strict inequalities. The comparison for shock distributions with infinitely many values.
