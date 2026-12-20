# Stage 654: ForeseenSurplus

Status: PARTIAL (aligned to the `formal/ForeseenSurplus.lean` file header)

File: [`formal/ForeseenSurplus.lean`](../../formal/ForeseenSurplus.lean). Axiom audits: 5 qualified `#print axioms` (`ForeseenSurplus.opt_exists`, `ForeseenSurplus.opt_unique`, `ForeseenSurplus.cycle_fixed`, `ForeseenSurplus.cycle_fixed_witness`, `ForeseenSurplus.cycle_fixed_hσY_drop_NEGATIVE`); `evidence/axioms/ForeseenSurplus.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Question (510 limit):** In stage 510 a household saves foreseeing next period's pooled portfolio income, but not its share of next period's founders' surplus. Does the cycle still work when the surplus is foreseen too?

**Model:** Next period, with aggregate savings `A`, saving `x` yields `a_t(A)·x + c_t(A)` in state `t`. Here `a` is the pooled, kept return per unit saved. `c ≥ 0` is the pooled share of others' savings plus `ς_h` times next period's surplus. The household maximises `log(y − x) + γ Σ π_t log(a_t x + c_t)` over `x ∈ [0, y)`.

**Results:**
- (i) `opt_exists`: an optimal saving exists. The value falls to −∞ near `y`, so the search reduces to a compact interval.
- (ii) `opt_unique`: the optimal saving is unique, because `log(y − x)` is strictly concave and the rest is concave.
- (iii) `cycle_fixed`: suppose each household's optimal saving is continuous in the anticipated aggregate `A ∈ [0, Y]`. Stage 651's `cont_of_unique` gives this from (ii) when `a` and `c` are continuous in `A`. Then some anticipated aggregate equals the aggregate actually saved (intermediate value theorem). So the 510 step exists with the surplus foreseen.

**Not claimed:**
- Uniqueness of the step. 510's `wstep_unique` relies on the closed form that holds without surplus.
- Continuity of next period's surplus in `A` is a hypothesis. It follows from 651 where next period's equilibrium is unique, but that is on paper only.
- Positivity of the aggregate saved (`A > 0`, which 510's `Good` needs) is not derived here.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 655, 656: positivity (655); uniqueness under monotone ratio (656).
- Whatever the list does not cover stays OPEN.

Limits (actual): `opt_exists`/`opt_unique` assume `hγ`, `hπ`, `ha`, `hc` and `hy`; `cycle_fixed` assumes each household's optimal saving `σ h` is continuous in the anticipated aggregate (`hσ`), nonnegative (`hσ0`) and aggregates to at most `Y` (`hσY`, with `hY`). Continuity of `σ` in `A` — in particular continuity of next period's surplus in `A` — is a hypothesis here, not derived from `opt_unique` plus stage 651 in Lean; uniqueness of the step and positivity of `A` are not claimed in this stage.

## Witness and NEGATIVE

`cycle_fixed_witness`: one household (`Fin 1`), `Y = 1`, constant saving rule `σ = fun _ _ => 1 / 2`; `cycle_fixed` applied by name. `cycle_fixed_hσY_drop_NEGATIVE`: the same constant rule raised to `2`; `hY`, `hσ` and `hσ0` are retained, the named hypothesis `hσY` is dropped, and no anticipated aggregate in `[0, 1]` equals the aggregate saved. The witness saving rule is constant: it is not derived from the value `V`, so `opt_exists`/`opt_unique` are not instantiated by it.
