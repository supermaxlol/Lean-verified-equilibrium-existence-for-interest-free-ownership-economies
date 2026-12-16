# Stage 933: IssuanceLevers (what the issuance rule controls)

Status: PROVED

File: [`formal/IssuanceLevers.lean`](../../formal/IssuanceLevers.lean) (4 audited declarations; imports Mathlib). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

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
