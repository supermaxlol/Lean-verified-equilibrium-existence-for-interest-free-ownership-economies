# Production on the infinite tree: the conditions for no last date

Module: `CompleteLoopTreeRangeInfinite.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `run_emb`, `lowK_emb`, `cut_data`: floors, chances and switches on a cut (finite) tree are those of the infinite
  tree.
- `dat_run_succ`, `run_sum_bdd`: if `G ≥ 1` and the next node is closed with chance at most `q` after every
  history, the mean of `G ^ run` over a date grows by at most the factor `q G + (1-q)/G`, plus one.
- `wageLow_util`: utility at a node's wage floor grows at most like `G ^ run` with `G = (1-δ)^{1-σ}`.
- `prod_ihyp`: the infinite-tree conditions `IHyp` hold under `ClosureRare`, i.e. `β_j (q G_j + (1-q)/G_j) < 1` for
  every household.
- `infinite_conditions`, `infinite_from_plain`: one band `[m, M]` serves every law of shocks, levy and switch; for
  every last date `T` and every bound on the utility floor there is an equilibrium of the cut economy in the band.

## What is assumed

- Production primitives (`Prim`, or `Plain` in `infinite_from_plain`), compute rent paid to the owners of capital
  (`RentHyp`), depreciation strictly between zero and one, some labour for every household, curvature above one.
- `IChance`: after every history the chance the next node is closed is at most `q`, with `0 ≤ q ≤ 1` — a bound
  after each history, not only on average.
- `ILevy`: the levy is at most a share of output at every capital level.
- `ClosureRare`: patience outweighs how fast bad luck compounds (above).

## What fails

No NEGATIVE in this file. The witness and NEGATIVE are in
`CompleteLoopTreeRangeInfiniteWitness`.

## Where it stops

- This file gives the conditions and the finite equilibria. The equilibrium with no last date is the limit theorem
  of `CompleteLoopTreeInfinite`; the two are composed in a file of their own, not here.
- `ClosureRare` is a sufficient condition, using that output falls at most in proportion to capital; with output
  like `K^α` it could be weaker.
- A fixed amount of goods as levy does not fit, since the floors go to zero along ever longer runs of closures.