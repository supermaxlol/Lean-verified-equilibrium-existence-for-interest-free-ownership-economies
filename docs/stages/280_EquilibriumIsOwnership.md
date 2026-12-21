# Stage 280 — Every interior equilibrium is a division of ownership

Status: PROVED

Lean 4.35 / Mathlib, 3 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. The stage-268, 270 and 275 sources are
inlined.

Setting: stage 275 (common felicity with positive homogeneous marginal utility and the
strict supergradient inequality), with ANY strictly positive prices `p`.

- `equilibrium_is_ownership` — if a strictly positive allocation `x` uses exactly
  output and each `x i` is optimal among strictly positive bundles costing no more than
  itself at `p`, then there are shares `w i > 0` summing to one with
  `x i s = w i * Y s`.

Reading: stage 268 exhibited one equilibrium in which households hold shares. This shows
there is no other kind: with stage 276 the allocation is a division of ownership and the
prices are the ownership prices up to scale.

Limits: common felicity and common beliefs (see stage 282 for what fails otherwise);
interior allocations; one date, finitely many states.

Four tests: `witness_equilibrium_is_ownership` constructs log utility,
probabilities 1/2, 1/2, output 2, 4, prices ![1/4, 1/8] and the half-share
allocation ![![1, 2], ![1, 2]], with optimality from the inlined stage-268
share optimality, then applies the headline.
`equilibrium_is_ownership_NEGATIVE` drops the named hypothesis `hsum`
(the allocation uses exactly output): each household holding all of output,
![![2, 4], ![2, 4]], is optimal at these prices and satisfies every other
hypothesis, but no shares summing to one give this allocation. Composition
with earlier stages remains OPEN: the stage-268, 270 and 275 sources are
inlined and this module does not import those stage modules. Hollow test:
the shares are derived through the inlined efficient-allocation theorem,
not supplied. No statement changed.
