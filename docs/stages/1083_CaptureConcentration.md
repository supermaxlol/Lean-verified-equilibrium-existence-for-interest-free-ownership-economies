# Stage 1083: CaptureConcentration (capture and concentration)

File: [`formal/CaptureConcentration.lean`](../../formal/CaptureConcentration.lean) (4 audited declarations; imports Mathlib, `PowerConcentration`, `NoGrantConcentration`, `UnequalSaveTakeover`, `ControlInheritance`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `herfindahl_ge`, `herfindahl_le_max`, `herfindahl_le_one`: the Herfindahl index lies between `1 / n` and the largest share.
* `majority_floor`: a majority holder forces the index above `1 / 4`.

**Built on.** Stages 481 (`leader_takes_481`), 903 (`less_patient_vanish_903`), 956 (`top_takes_all_956`), 359 (`majority_dissolves_359`, `pro_rata_persists_359`).

Status: **PROVED**.

## Not claimed

That a high index means capture of decisions.
