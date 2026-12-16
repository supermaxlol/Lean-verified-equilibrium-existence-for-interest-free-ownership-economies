# Stage 909: ConstrainedShares (the share path under no-borrowing saving)

Status: PROVED

File: [`formal/ConstrainedShares.lean`](../../formal/ConstrainedShares.lean) (14 audited declarations; imports Mathlib, `VotedOwnership`, `GrantSaving`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Shares move by saving fractions `κ_t` (which may be zero) and then by issuance.

* `unconstrained_is_special`: with `κ = β` every date, this is Stage 885's joint path.
* `pathK_simplex`, `pathK_nonneg`: shares stay a distribution while some household saves.
* `floor_any_saving`: every share is at least the floor `(1 - λ) γ / n / (1 + γ)` from date 1,
  whatever the saving.
* `hand_to_mouth_exact`: a household that saves nothing holds exactly the floor next date.
* `single_saver_path`, `single_saver_stationary`: with one saver the share path is constant from
  date 1.
* `saver_share`, `other_share`: the saver holds `((1 + λγ) + (1 - λ)γ/n) / (1 + γ)`; every other
  household holds the floor.

## Not claimed

Several savers with different saving fractions.
