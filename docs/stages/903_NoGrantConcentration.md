# Stage 903 — NoGrantConcentration (without the grant, the less patient vanish)

Status: NEGATIVE

File: [`formal/NoGrantConcentration.lean`](../../formal/NoGrantConcentration.lean) (7 audited declarations; imports Mathlib, `GrantSaving`). Status: **not compiled in this backfill evidence; no CI verdict**.

Label check (backfill): the formal header carries no PROVED/PARTIAL/NEGATIVE label, so the note label **NEGATIVE** above is retained unchanged and flagged as a header/note mismatch; it is not upgraded.

This is the benchmark the equal grant is measured against. Set `λ = 1`, so all new units go pro
rata and there is no equal grant. Then the joint path is pure saving.

* `jointStep_noGrant`: with `λ = 1` a date is just the saving step.
* `ratio_identity`: `s_t(j) β_i^t s₀(i) = s_t(i) β_j^t s₀(j)`. The ratio of two shares grows by
  `β_j / β_i` every date.
* `less_patient_vanishes`: if `β_i < β_j` and `s₀(j) > 0`, household `i`'s share goes to zero,
  at least as fast as `(β_i/β_j)^t`.

Stage 904 shows the equal grant stops this.

## Not claimed

That patience differences are fair or unfair; the model only shows the mechanics.

## Backfill witness and NEGATIVE

`less_patient_vanishes_witness` applies `less_patient_vanishes` by name at `Fin 2`, `γ = 1`, patience `1 / 2` against `1`, equal initial shares `1 / 2`. `less_patient_vanishes_NEGATIVE` drops the single named hypothesis `hb` in the same model with equal patience `1 / 2` for both households, where household `0`'s share stays `1 / 2` and does not tend to zero. No existing statement was changed or weakened. Not compiled in this evidence; no CI verdict.
