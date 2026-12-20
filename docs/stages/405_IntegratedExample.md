# Stage 405: an exact two-household instance

Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 6 declarations with qualified `#print axioms` lines (4 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)). Source: [`formal/IntegratedExample.lean`](../../formal/IntegratedExample.lean).

## What is proved
Two CRRA buyers (cash 16 and 20) and plan cap 6 / cost 7 / reserve 5. Equilibrium: price 2, 3 units each. A loss of 8 is realised.
* Good state: owners bear 3 in total (0.5 per unit), there is no write-off, and each household starts the next period with 11/2.
* Bad state: owners bear 0, 3 is written off, and each household starts with 1.

`example_cycle` (theorem): in either realised state, for any later loss, reserve, output and pool sequence, there are date resources `e` with `e 0` equal to the computed first-date resources, an ownership-market equilibrium at every date, and every household's resources strictly positive at every date. Obtained from the integrated theorem of stage 404.
## Limits
The evidence predicates are set to `True` because this is a test fixture.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_integrated_cycle` applies `integrated_cycle` to this stage's exact example (cap `6`, cost `7`, reserve `5`, cash `16`/`20`, price `2`, `3` units each, loss `8` in the good state), together with the good-state numbers `firstLoss = 3`, `firstWriteOff = 0`, starting resources `11/2`.
* NEGATIVE: `integrated_cycle_NEGATIVE` drops `hb : ∀ st, bufferNeeded (flows st) ≤ P.buffer` on the same example with flows `[-100]`: buffer needed `100 > 5`, and the operating account holding exactly `5` is not cash-safe for that flow, so the execution conclusion fails. (`example_cycle`'s `hR` is not used: its stated conclusion does not mention the pool, so dropping `hR` alone would not falsify it.)
* Composition: The witness composes the stage-404 headline with this stage's `formation`, `flows_buffer` and `good_state_numbers` fixtures.
* Hollow test: Execution and cycle are derived from the supplied formation equilibrium and `True` evidence fixture. Label unchanged: PROVED for the example as stated.
