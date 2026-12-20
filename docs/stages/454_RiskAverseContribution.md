# Stage 454: risk-averse contributors

Status: PROVED

File: [`formal/RiskAverseContribution.lean`](../../formal/RiskAverseContribution.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits).

## Setup
This extends stage 452.
- The return per unit contributed has mean `θ` and variance `s`.
- A contributor keeps the fraction `α` of the return and has mean-variance preferences with risk aversion `γ`. Write `v = γs`.
- Its payoff is `θαc − κc²/2 − vα²c²/2`.

## Results
- `ra_best_response`, `ra_best_unique`: the unique best contribution is `c* = θα/(κ + vα²)`. Any other contribution loses exactly `(κ + vα²)(c − c*)²/2`.
- `risk_lowers`: `c*` is at most the risk-neutral level `θα/κ` from stage 452.
- `ra_mono_of_low_risk`: if `v ≤ κ`, `c*` strictly increases in `α` on `[0,1]`. In that case stage 452's conclusion (more pro rata, more contribution) still holds.
- `ra_nonmono_example` (counterexample): take `θ = κ = 1`, `v = 4` and two households.
  - Equal split (`α = 1/2`) gives `c* = 1/4`.
  - Full pro rata (`α = 1`) gives `c* = 1/5`.
  - With high risk aversion, giving contributors more of the return also gives them more of its risk, and contribution falls. Sharing risk can raise contribution.

The ranking of distribution rules by the contributions they bring in therefore depends on risk aversion and return variance. Those are empirical quantities, so the choice of rule is not settled by the mathematics alone.

## Open
- Preferences beyond mean-variance.
- Contributions that pay off at later dates.

Four tests: `ra_best_unique_witness` applies `ra_best_unique` and `risk_lowers` at `θ=2`, `κ=1`, `v=3`, `α=1/2`, where the best contribution is `4/7`, below the risk-neutral `1`. `risk_lowers_NEGATIVE` keeps `θ, κ, α` and drops the named hypothesis `hv` (`0 ≤ v`) with `v=-3`: the best contribution `4` exceeds the risk-neutral level. Composition: the risk-neutral comparison is stage 452's contribution `θα/κ`. Hollow: `4/7` and `4` are computed values on opposite sides of `1`, not restated hypotheses.
