# Stage 527: CostlyScale

Status: PROVED

Scope check: no_investment only shows scale never rises; bounded totals are not stated in this file. The claims below are limited to what the Lean states.


File: [`formal/CostlyScale.lean`](../../formal/CostlyScale.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Scale that costs savings.

In stage 523 additions to scale were free. Here a fraction `σ` of total savings `A` is spent on scale, which adds
`κ σ A`; projects are financed from the rest, `(1 − σ) S`.

(i) `uses`: savings are split exactly between scale and projects.
(ii) `cstep_exists`, `cstep_good`, `cstep_unique`, `cpath_exists_unique`: exactly one path.
(iii) `costly_grow`: if `g > 1`, `g ≤ (1 − σ) β₀ lo` and `g ≤ 1 − dep + κ σ / (1 − σ)`, savings and scale grow
      without bound. Spending more on scale helps the second condition and hurts the first.
(iv) `costly_shrink`: if `b (1 − σ) + w κ σ ≤ ρ` and `b M + w (1 − dep) ≤ ρ w` with `ρ < 1`, both vanish.
(v) `no_investment`: with `σ = 0` and `dep ≥ 0` scale never rises, so totals stay bounded when `b < 1`.

Limits: `σ` is a fixed rule, not chosen by firms or voted; a gap remains between (iii) and (iv).
