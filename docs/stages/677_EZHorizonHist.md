# Stage 677: long-horizon Epstein–Zin saving with time-varying prices and dependent states (676's open item)

Status: PARTIAL

File: [`formal/EZHorizonHist.lean`](../../formal/EZHorizonHist.lean). Axiom audits: 5 qualified `#print axioms` (`EZHorizonHist.dated_value`, `EZHorizonHist.Mt_hom`, `EZHorizonHist.hist_attained`, `EZHorizonHist.dated_value_witness`, `EZHorizonHist.dated_value_hbound_drop_NEGATIVE`); `evidence/axioms/EZHorizonHist.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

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

Limits (actual): `dated_value` assumes `ρ < 1`, `ρ ≠ 0`, `β > 0`, `y > 0`, and at every date `n`: `m n > 0`, homogeneity `hhom` of `M n`, the bound `hbound : M n z ≤ m n · q n · z` for nonnegative `z`, and a supplied attaining portfolio `zs n` (`hzs`, `hq`, `hMs`); existence of `zs n` and of `m n` is not proved here. `Mt_hom` assumes `G` homogeneous (`hG`), `a ≥ 0` (`ha`) and `R ≥ 0` (`hR`); `hist_step`/`hist_attained` are the one-step bound and attainment at a history, not a history-by-history plan theorem, and environments reacting to the household's own plan are not covered.

## Witness and NEGATIVE

`dated_value_witness`: two assets, `ρ = -1`, `β = y = 1`, `m = fun _ => 1`, `q = fun _ _ => 1`, `zs = fun _ => ![1, 0]`, `n = 0`, `M = fun _ z => z 0 + z 1`; `dated_value` applied by name. `dated_value_hbound_drop_NEGATIVE`: same parameters, prices and portfolio with `M = fun _ z => z 0 + 2 * z 1`; homogeneity, `hzs`, `hq`, `hMs` retained at every date, `hbound` dropped (it fails at date `0`, `z = ![0, 1]`), and affordable `c = 1 / 2`, `z = ![0, 1 / 2]` gives value `-3` against the bound `-4`.
