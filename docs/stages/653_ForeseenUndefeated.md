# Stage 653: ForeseenUndefeated

Status: PARTIAL (aligned to the `formal/ForeseenUndefeated.lean` file header; this note previously said PROVED — label mismatch flagged)

File: [`formal/ForeseenUndefeated.lean`](../../formal/ForeseenUndefeated.lean). Axiom audits: 5 qualified `#print axioms` (`ForeseenUndefeated.concave_between`, `ForeseenUndefeated.median_undefeated`, `ForeseenUndefeated.foreseen_cundef`, `ForeseenUndefeated.foreseen_cundef_witness`, `ForeseenUndefeated.foreseen_cundef_hpk_drop_NEGATIVE`); `evidence/axioms/ForeseenUndefeated.txt` records only `propext`, `Classical.choice`, `Quot.sound` for `median_undefeated` and `foreseen_cundef`, no `sorryAx`. The `concave_between`, witness and NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Question:** Is the foreseen rate from stage 652 one of the rates that stage 524's own pool vote can return?

**Answer:** Yes. `median_undefeated`: under concave values, any weighted median of the favourites is undefeated, not only a median that is itself a favourite (which is what 494's `condorcet` covers). Take any rival rate `x`. The households whose favourite lies on the other side of the median from `x` hold at least half the weight, and they weakly prefer the median (`concave_between`). So `foreseen_cundef` gives: the 652 rate satisfies 524's `CUndef` at the incomes it induces.

**Limit:** 524's `csel` is an arbitrary fixed choice among the undefeated rates. If several rates are undefeated (an even split), `csel` may pick a different one. Adding one rule, "among undefeated rates, keep the anticipated one", makes the anticipated rate the voted rate.

Limits (actual): `foreseen_cundef` assumes `hδ`, `hπ`, positive incomes (`hy`, `hy'`), nonnegative weights (`hw`), favourites in `[0, 1]` (`hfav`) that are peaks of the value (`hpk`), and the two median inequalities (`hlo`, `hhi`) at the anticipated rate `τ ∈ [0, 1]` (`hτ`). It shows the foreseen rate is undefeated (`CUndef`); that 524's `csel` returns it needs the extra selection rule stated above, which is not formalised here.

## Witness and NEGATIVE

`foreseen_cundef_witness`: one household and one state (`Fin 1`), `δ = 0`, `π = 1`, own income `1`, pooled income `2`, weight `1`, favourite and rate `1`; `foreseen_cundef` applied by name. `foreseen_cundef_hpk_drop_NEGATIVE`: the same model with incomes swapped (`y = 2`, `y' = 1`); `hδ`, `hπ`, `hy`, `hy'`, `hw`, `hfav`, `hτ`, `hlo` and `hhi` are retained, the named hypothesis `hpk` is dropped (the value `log (2 - t)` peaks at `0`, not at the favourite `1`), and `1` is not undefeated since the rival `0` defeats it. The witness is a single household: it does not exhibit a genuine weighted median across households.
