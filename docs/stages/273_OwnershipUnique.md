# Stage 273 — At the ownership prices every optimal bundle is a share of output

Status: PROVED

Lean 4.35 / Mathlib, 3 audited declarations, `[propext, Classical.choice, Quot.sound]`, no
errors, no warnings. The stage-270 source is inlined.

- `optimal_is_share` — under the strict hypotheses of stage 270, if a strictly positive
  bundle is optimal in the budget set of an endowment `ω` at prices `π s * m (Y s)`, it
  equals `w * Y s` in every state, `w` being the value of `ω` relative to the value of
  output.

Reading: at these prices the equilibrium allocation is unique and is a division of
ownership.

Limits: uniqueness of the allocation at the given prices only. Uniqueness of the
equilibrium prices is not proved here.

Four tests: `witness_optimal_is_share` constructs log utility with
probabilities 1/2, 1/2, output 2, 4, share 1/2 and bundle and endowment
![1, 2] satisfying every hypothesis, including optimality, then applies
the headline. `optimal_is_share_NEGATIVE` drops the named hypothesis
`hsg` (strict supergradient): with linear felicity, bundle and endowment
![3/2, 1] and w = 5/12 every other hypothesis holds, including optimality,
but the bundle is not the share bundle. Composition with earlier stages
remains OPEN: the stage-270 source is inlined and this module does not
import the stage-270 module. Hollow test: the conclusion is derived from
strict optimality, not supplied as a hypothesis or field. No statement
changed.
