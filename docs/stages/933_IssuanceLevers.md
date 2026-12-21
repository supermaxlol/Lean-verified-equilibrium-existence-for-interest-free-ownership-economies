# Stage 933: IssuanceLevers (what the issuance rule controls)

Status: PROVED

File: [`formal/IssuanceLevers.lean`](../../formal/IssuanceLevers.lean) (7 audited declarations; imports Mathlib, `ConstrainedShares`). Witness and NEGATIVE were already in file; this check edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

In the single-saver state of Stages 909 and 910, each non-saver holds the floor
`f = (1 - λ) γ / n / (1 + γ)` and the saver holds the rest. This stage records how the two
levers of the rule, the pro-rata fraction `λ` and the issuance rate `γ`, move that split.

* `saver_eq`: the saver holds exactly `1 - (n - 1) f`.
* `floor_anti_lam`: a larger pro-rata fraction `λ` gives a strictly smaller floor (`γ > 0`).
* `floor_mono_gamma`: a larger issuance rate `γ` gives a strictly larger floor (`λ < 1`).
* `floor_zero_iff`: the floor is zero exactly when `λ = 1` or `γ = 0` (with `γ ≥ 0`).

So the distribution of ownership at rest is a policy choice inside the rule. The rule does not
change who holds the capital (Stage 908). It changes how much of the ownership the others keep.

## Not claimed

Which `(λ, γ)` an economy should choose, or how voting picks it (Stage 882).

## Batch H audit

Witness: `floor_levers_witness` applies both lever results at four
households. NEGATIVE: `floor_anti_lam_NEGATIVE` drops `0 < γ` and the
floor does not fall. Composition: `other_share_floor_composition` shows
the floor is the Stage 909 non-saver share at the same issuance parameters,
so the formula is no longer detached from the model. Hollow test: the
arithmetic headline is now tied to Stage 909. Label unchanged: PROVED.

## Backfill check

- Witness `floor_levers_witness` and NEGATIVE `floor_anti_lam_NEGATIVE` were already in file; no formal change made. Audited count checked: 7, matching the seven qualified `#print axioms` lines.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
