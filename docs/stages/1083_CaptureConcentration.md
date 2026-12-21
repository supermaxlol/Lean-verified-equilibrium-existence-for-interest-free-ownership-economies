# Stage 1083: CaptureConcentration (capture and concentration)

File: [`formal/CaptureConcentration.lean`](../../formal/CaptureConcentration.lean) (9 audited declarations; imports Mathlib, `PowerConcentration`, `NoGrantConcentration`, `UnequalSaveTakeover`, `ControlInheritance`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

**Results.**

* `herfindahl_ge`, `herfindahl_le_max`, `herfindahl_le_one`: the Herfindahl index lies between `1 / n` and the largest share.
* `majority_floor`: a majority holder forces the index above `1 / 4`.
* `witness_herfindahl`: `herfindahl_ge` and `herfindahl_le_one` applied by name at shares `![3 / 4, 1 / 4]` (index `5 / 8`); `herfindahl_le_one_NEGATIVE` drops `hs` (shares sum to one) at shares `![2, 0]` (index `4 > 1`).

* `herfindahl_persists_composition`: `herfindahl_ge` composed with Stage 359's `pro_rata_persists_359`, applied in the proof (not merely cited); witness at shares `![3 / 4, 1 / 4]`; NEGATIVE drops `1 + g ≠ 0` (`g = -1`) and one step sends the share to `0`. PARTIAL integration: the Stage 481, 903, 956 and `majority_dissolves_359` aliases remain not used in proofs.

**Built on.** Stages 481 (`leader_takes_481`), 903 (`less_patient_vanish_903`), 956 (`top_takes_all_956`), 359 (`majority_dissolves_359`, `pro_rata_persists_359`).

Status: the formal header states no PROVED/PARTIAL label (that a high index means capture of decisions is not claimed there; the composition is labelled PARTIAL integration in-file). Label mismatch flagged: this note previously said **PROVED**, which has no counterpart in the formal header; no label is upgraded or asserted beyond the header. Witness and NEGATIVE were already in-file (`witness_herfindahl`, applying `herfindahl_ge` and `herfindahl_le_one` by name at shares `![3 / 4, 1 / 4]`, and `herfindahl_le_one_NEGATIVE`, dropping the named hypothesis `hs` (shares sum to one) at shares `![2, 0]`; likewise `herfindahl_persists_composition_witness` and `herfindahl_persists_composition_NEGATIVE`, the latter dropping `hg`), so this round changed only this note (label alignment; count corrected 7 to 9).

## Not claimed

That a high index means capture of decisions.
