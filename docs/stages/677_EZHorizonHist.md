# Stage 677: long-horizon Epstein–Zin saving with time-varying prices and dependent states (676's open item)

Status: PARTIAL

File: [`formal/EZHorizonHist.lean`](../../formal/EZHorizonHist.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 2 linter warnings, not errors).

- **(i) `dated_value`.** Prices, payoffs and the certainty equivalent may change by date. With m_n the best certainty equivalent per unit spent when n periods are left:
  - A_{n+1} = (1 + (β·A_n·m_n^ρ)^ψ)^(1−ρ);
  - 676's bound and explicit plan hold at every date.
- **(ii) `Mt_hom`.** When the next period's value coefficient depends on the state, the continuation is a certainty equivalent G of state wealths weighted by the state coefficients a_s > 0. If G is homogeneous of degree one and payoffs are nonnegative, z ↦ G(a·Rz) is homogeneous of degree one.
- **(iii) `hist_step`, `hist_attained`.** At every history, the step is therefore 676's problem with this certainty equivalent. Both the bound and the explicit plan hold.

**Consequence:**
- Portfolio separation and a wealth-independent consumption rate survive time-varying prices and dependent states, for any elasticity and any homogeneous risk attitude.
- Unlike log (671), the consumption rate now depends on the environment, through m and the continuation coefficients.

**Not claimed:**
- Existence of the best portfolio for the weighted certainty equivalent (from 660/668 when G is continuous).
- A separate history-by-history plan theorem; the step is applied history by history, as in 671.
- Environments that react to the household's own plan.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 693, 694, 695: best portfolio; history-by-history plan; reacting environments.
- Nothing in this note stays OPEN.
