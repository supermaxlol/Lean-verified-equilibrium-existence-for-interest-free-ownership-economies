# Stage 511: ExactGrowth

Status: PARTIAL. Gap: scale following savings is assumed.

File: [`formal/ExactGrowth.lean`](../../formal/ExactGrowth.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 12 clean audits, no sorryAx).

Label: **partial**. Gap: scale following savings is assumed.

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

## Witness/NEGATIVE backfill
- `long_run_grows_witness`: totals `A T = 2 ^ T` from constant factor `r = 2`; average of `log r` is `log 2 > 0`, every hypothesis checked and `long_run_grows` applied.
- `long_run_grows_NEGATIVE`: totals `A T = (1 / 2) ^ T` from `r = 1 / 2`; named hypothesis `hg0` (`0 < g`) dropped since `g = log (1 / 2) < 0`, all other hypotheses hold, and growth to infinity fails as `A T ≤ 1`.
- Composition: `cycle_rate` composes `path_exact`, `rate_pos`, `frequency` and `long_run`; the witness/NEGATIVE pair exercises the `long_run_grows` step of that chain. Scale following savings, common beliefs/saving rate and given frequencies remain assumptions, as above.
