# Stage 292 — The Mantel utilities of stage 262 are not continuous

Status: NEGATIVE

Lean 4.35 + Mathlib. 5 new audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. (The file inlines stages 256, 262 and 287.)

- `util_unaffordable`: a net trade that is non-negative and positive somewhere is affordable at no strictly positive price, so its utility is `0`, the top value.
- `util_zero_neg`: the zero trade has strictly negative utility.
- `util_not_continuous`: each Mantel utility is discontinuous at the zero trade (the trades `ε eᵢ` tend to zero but keep utility `0`).

Reading: this settles the continuity question for the construction used in stages 262 and 287. The answer is negative: those utilities are monotone and quasi-concave but cannot be continuous. The classical Sonnenschein–Mantel–Debreu theorem with continuous, monotone, convex preferences therefore needs a different construction (Mantel 1974, Debreu 1974), which is not formalised here.

Limits: the discontinuity is shown at the zero trade; the classical continuous version remains open in this program.

Four tests: `util_not_continuous_witness` constructs two goods, agent 0, trade ![1, 0] with utility 0 and the zero trade with strictly negative utility, then applies `util_unaffordable`, `util_zero_neg` and `util_not_continuous`. The headline was already a real NEGATIVE; `util_not_continuous_NEGATIVE` names the mechanism in one statement (every small positive trade epsilon e_0 keeps utility 0, the zero trade does not, continuity fails) and packages the three headlines without a new claim. Composition: stages 256, 262 and 287 are inlined, not imported, so composition with earlier stages remains OPEN. Hollow: discontinuity is derived from the utility values, not supplied. No statement changed.
