# One link between the core, the viability library and the formula

Module: `CoreThreeRepos.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Three repositories speak of what can go on for ever: this one, `OpenWorldRecursiveViabilityLib` and
`endogenous-reproduction-formula`. The library is used at the commit pinned in `lakefile.toml`. The formula is used as a
word for word copy of its one file (`CORE_EndogenousReproductionFormula.md`). Neither of the two is changed.

## Results

- `iter_iff`, `kernelR_iff` (**PROVED**): read as a system of the library, the formula's iterates are the library's.
- `three_agree` (**PROVED**): for the core, these say the same of a start. It is in the formula's kernel at some floor above
  zero. It is in the library's kernel at some floor above zero. It can last (`CoreStartsThatLast.CanLast`).
- `core_is_the_formula` (**PROVED**): along every sequence of shocks the vote equilibrium with no last date is
  `S(t+1) = T(S(t), Γ(S(t)))`, and all its states are in the formula's kernel at one floor.
- `state_rule_lasts` (**PROVED**): one `Γ` that reads only the state of the loop keeps every start of the kernel in it.

## NEGATIVE

- `kernels_differ_NEGATIVE`: the two kernels are not one by definition. With a decision that is a choice among all numbers, a state
  can survive every finite number of dates and still not last. So `three_agree` needs a proof about the core.

## Limits

- In `core_is_the_formula` the state holds what has happened so far, and `Γ` reads it. Whether there is an equilibrium whose
  decisions read only the state of the loop is **OPEN**. `state_rule_lasts` is about what is possible, not about what people choose.
- The formula's fourth leg, coordination, is read as "every decision kept the limits". That is a choice of reading.
- The formula's own joint model is not used. Nothing here bears on its data or on its reading of living things.
