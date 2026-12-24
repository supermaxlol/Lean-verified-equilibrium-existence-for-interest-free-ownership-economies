# B4: ESC's i.i.d. shock law and OWRV's trajectory measure

Module: `CompleteLoopTrajLaw.lean`. Label: **PROVED** for finite i.i.d. shocks, with a
**NEGATIVE** for history-dependent shocks. Author: Shehzad Ahmed.

| Result | Content |
| --- | --- |
| `evalHist_const_prod` | With a constant law, OWRV's backward recursion on a product of date-wise functions is the product of their expectations. |
| `trajLaw_const_eq_infinitePi` | On a finite alphabet, OWRV's `trajLaw` with a constant law equals `Measure.infinitePi` of the one-step law (via Mathlib `eq_infinitePi` and OWRV `trajLaw_prefix_integral`). |
| `infinitePi_eq_trajLaw` | Every i.i.d. law on a finite alphabet, the form ESC's share laws (Stages 613-615) use, is OWRV's trajectory measure of its point masses. |
| `b4_witness` | Two equally likely shocks. |
| `persistent_shocks_NEGATIVE` | First shock uniform, later shocks repeat it: the cylinder `{ω 0 = 0, ω 1 = 1}` has probability 0 under `trajLaw`, 1/4 under the product of the first-step law. ESC's 613-615 laws do not apply to OWRV's reactive environments. |

## Assumptions

### `trajLaw_const_eq_infinitePi`

#### Primitives

- Shock index type is finite, nonempty and measurable [Ω].
- The disturbance probability for each shock is given [p].
- Every shock probability is nonnegative [hp0].
- Shock probabilities sum to one [hp1].

### `infinitePi_eq_trajLaw`

#### Primitives

- Shock index type is finite, nonempty and measurable [Ω].
- The shock law measure is given [ν].
- The shock law is a probability measure [[IsProbabilityMeasure ν]].
