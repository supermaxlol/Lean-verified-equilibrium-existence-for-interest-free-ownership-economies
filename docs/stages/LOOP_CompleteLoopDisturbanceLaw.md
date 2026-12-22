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
