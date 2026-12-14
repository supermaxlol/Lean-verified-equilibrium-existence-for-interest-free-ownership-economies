# Stage 405: an exact two-household instance

Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 4 clean audits `[propext, Classical.choice, Quot.sound]`). Source: [`formal/IntegratedExample.lean`](../../formal/IntegratedExample.lean).

## What is proved
Two CRRA buyers (cash 16 and 20) and plan cap 6 / cost 7 / reserve 5. Equilibrium: price 2, 3 units each. A loss of 8 is realised.
* Good state: owners bear 3 in total (0.5 per unit), there is no write-off, and each household starts the next period with 11/2.
* Bad state: owners bear 0, 3 is written off, and each household starts with 1.

`example_cycle` (theorem): in either realised state, for any later loss, reserve, output and pool sequence, there are date resources `e` with `e 0` equal to the computed first-date resources, an ownership-market equilibrium at every date, and every household's resources strictly positive at every date. Obtained from the integrated theorem of stage 404.
## Limits
The evidence predicates are set to `True` because this is a test fixture.
