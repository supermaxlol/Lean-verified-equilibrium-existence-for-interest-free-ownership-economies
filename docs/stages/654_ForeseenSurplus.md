# Stage 654: ForeseenSurplus

Status: PARTIAL

File: [`formal/ForeseenSurplus.lean`](../../formal/ForeseenSurplus.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 2 linter warnings, not errors).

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
