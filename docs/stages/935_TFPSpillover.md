# Stage 935: TFPSpillover (better technology raises wages, not the return)

Status: PROVED

File: [`formal/TFPSpillover.lean`](../../formal/TFPSpillover.lean) (3 audited declarations; imports Mathlib, `ProductionHolder`, `WageGrant`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Compare two stationary economies (Stages 917 and 921) that differ only in productivity `A`.

* `kstar_mono_A`: higher `A` gives a strictly larger capital stock `K*`.
* `wage_mono_A`: higher `A` gives a strictly higher wage `(1 - α) A K*^α`.
* `return_same`: the gross return `R*` is the same in both. It is pinned by patience,
  `b R* = 1`, whatever the technology.

So in the stationary state a gain in productivity goes to wages and to a larger stock of
capital. It does not raise the rate the holder earns.

## Not claimed

The path from one technology to the other.
