# Stage 511: ExactGrowth

Status: PROVED

File: [`formal/ExactGrowth.lean`](../../formal/ExactGrowth.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 10 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

The exact long-run growth rate.

Setting of stage 498 (scale follows total savings, assumed) with any number of projects, start-up costs and
capacity limits, when households share beliefs `π` and the saving rate `β`. Shares of surplus and savings may differ.

(i) `unit_exists`: an equilibrium `q0, X0` of one household with unit savings.
(ii) `prop_eqm`: at savings `S` every household holding `S_h X0` is an equilibrium, with the same prices.
(iii) `total_exact`: total savings grow by exactly `rate s = β (W X0 s + σ0)`, where `σ0` is the unit surplus,
      whatever the distribution of savings and the pooling rate.
(iv) `path_exact`: `Σ S_T = Σ S_0 ∏_{t<T} rate (ω_t)`.
(v) `long_run`: if the time average of `log rate` converges, that limit is the long-run growth rate;
    `frequency`: with state frequencies `f`, it is `Σ_s f_s log rate s`.
(vi) `long_run_grows`, `long_run_shrinks`: a positive rate sends totals to infinity, a negative one to zero.

Limits: with different beliefs or saving rates the factor depends on the distribution and no exact rate is
claimed. Scale following savings is an assumption. State frequencies are given, not derived.
