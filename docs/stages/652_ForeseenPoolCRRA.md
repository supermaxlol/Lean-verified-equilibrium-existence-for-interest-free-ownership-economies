# Stage 652: ForeseenPoolCRRA

Status: PARTIAL (aligned to the `formal/ForeseenPoolCRRA.lean` file header). The equilibrium graph, closed graph and compact range are supplied. Constructing that graph from Stage 524 primitives remains OPEN.

File: [`formal/ForeseenPoolCRRA.lean`](../../formal/ForeseenPoolCRRA.lean). Axiom audits: 3 qualified `#print axioms` (`ForeseenPoolCRRA.foreseen_pool_of_supplied_equilibrium_graph`, `ForeseenPoolCRRA.foreseen_pool_of_supplied_equilibrium_graph_witness`, `ForeseenPoolCRRA.foreseen_pool_hU_drop_NEGATIVE`); `evidence/axioms/ForeseenPoolCRRA.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Question (524 limits; 554 OPEN):** In stage 524, can households foresee the pooling rate when they buy, if their beliefs and risk aversions differ?

**Answer:** Yes. `foreseen_pool_of_supplied_equilibrium_graph` gives an anticipated rate τ ∈ [0, 1] that is an equal-weight median of the favourite rates of households who anticipate τ. With single-peaked values, no other rate beats it in a one-household-one-vote majority (stage 494). So the rate households anticipate when they buy is the rate they then vote for.

The two inputs stage 554 left open are now covered:
- **Strict concavity** of each household's value in its chosen rate, for every δ > −1: stage 585, used through 645's `holder_strict`. This needs the household's pre-pool income to differ from the mean in some state it thinks possible.
- **Continuity** in the anticipated rate: stage 651, which derives it from a unique equilibrium, a closed equilibrium set and a compact range.

**Not claimed:**
- Uniqueness of the foreseen rate.
- Households whose income equals the mean in every state they think possible are indifferent; they are excluded by `hdiff`.
- The 516 closed-graph and compact-range conditions are checked on paper only (see 651).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 653, 658, 667, 722, 724, 729: foreseen rate is undefeated (653), tie rule (667), 516 closed-graph/compact conditions (B3); uniqueness generic only.
- Whatever the list does not cover stays OPEN.

Limits (actual): the equilibrium graph is supplied, not constructed: the headline assumes the closed equilibrium set (`hE`), uniqueness (`hU`), compact range (`hK`, `hfK`), the mean identity (`hmean`), unit weights (`hone`), positive own incomes (`hA`) and a differing believed state (`hdiff`), on top of `hδ` and `hπ`. Uniqueness of the foreseen rate is not claimed.

## Witness and NEGATIVE

`foreseen_pool_of_supplied_equilibrium_graph_witness`: two households and two states (`Fin 2`), `δ = 0`, beliefs concentrated on the own state, constant supplied graph `jumpF 0` (own income `1` in the believed state, `3` in the other, mean `2`, weights `1`); the headline is applied by name. `foreseen_pool_hU_drop_NEGATIVE`: the same incomes with the regime jumping at `τ = 1 / 2` (`jumpF`) and `Eq` constantly true; `hδ`, `hπ`, `hE`, `hK`, `hfK`, `hmean`, `hone`, `hA` and `hdiff` are retained, the named hypothesis `hU` is dropped, and the conclusion fails because both favourites jump from `1` to `0` at `1 / 2`, so no anticipated rate is a median of them. The witness graph is constant in `τ`: it does not construct the graph from stage-524/516 primitives.
