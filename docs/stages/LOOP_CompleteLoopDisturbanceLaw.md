# B3: ESC's disturbances as OWRV observations

Module: `CompleteLoopDisturbanceLaw.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

Stage 1862's eight disturbances are a finite alphabet. Any history-dependent law on it gives
OWRV's trajectory measure on disturbance paths.

| Result | Content |
| --- | --- |
| `institution_survives_forever` | For every law, the institution stays in K_I and in the OWRV kernel at every date with probability one. |
| `never_drawn` | A law that never draws a disturbance gives probability one to paths that never contain it. |
| `chain_survives_forever` | For every law with no mass on cost surges, the whole milestone chain (`CompleteLoopChain`, production witness) holds with probability one. |
| `always_surge_NEGATIVE` | The law that always draws a cost surge gives the chain probability zero. |

For i.i.d. laws these are statements in ESC's product measure too (`CompleteLoopTrajLaw`).
OWRV's general survival theorem needs a hidden changing regime, candidate post-change laws, a
prior floor and Chernoff separation `β < 1`. ESC's disturbances have no hidden regime, and the
maintenance action survives every disturbance without detection, so those hypotheses are not
used.

## Assumptions

### `institution_survives_forever`

#### Primitives

- The history dependent disturbance law gives a probability for each disturbance after each history [P].
- After every history, the law gives nonnegative probability to every disturbance [hP0].
- After every history, the law probabilities sum to one [hP1].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].

### `chain_survives_forever`

#### Primitives

- The history dependent disturbance law gives a probability for each disturbance after each history [P].
- After every history, the law gives nonnegative probability to every disturbance [hP0].
- After every history, the law probabilities sum to one [hP1].

#### Supplied, not derived

- At every history, the law gives cost surge probability zero, `∀ h, P h Disturbance.costSurge = 0` [hc].
