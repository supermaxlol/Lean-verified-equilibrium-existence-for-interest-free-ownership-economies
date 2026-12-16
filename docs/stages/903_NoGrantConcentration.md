# Stage 903 — NoGrantConcentration (without the grant, the less patient vanish)

Status: NEGATIVE

File: [`formal/NoGrantConcentration.lean`](../../formal/NoGrantConcentration.lean) (5 audited declarations; imports Mathlib, `GrantSaving`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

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
