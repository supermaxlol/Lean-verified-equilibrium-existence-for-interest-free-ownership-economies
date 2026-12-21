# Stage 656: SurplusUnique

Status: PARTIAL

File: [`formal/SurplusUnique.lean`](../../formal/SurplusUnique.lean). Axiom audits: 4 qualified `#print axioms` (`SurplusUnique.saving_antitone`, `SurplusUnique.step_unique`, `SurplusUnique.step_unique_witness`, `SurplusUnique.step_unique_hσ_drop_NEGATIVE`); `evidence/axioms/SurplusUnique.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first two, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Question (654/655 open item):** Is the stage 654 step, where households foresee next period's surplus, unique?

**Answer:** Yes, when, in every state, the ratio of next period's lump sum to the return per unit saved (`c/a`) does not fall as anticipated aggregate saving rises. That happens when a larger aggregate lowers the return per unit, raises the lump sum (the pooled share of others' savings, or the surplus), or both.
- `diff_mono`: the gain from saving more falls as the anticipated aggregate rises (decreasing differences).
- `saving_antitone`: so each household's optimal saving does not rise with the anticipated aggregate. This is Topkis's argument, using 654's uniqueness of the optimum.
- `step_unique`: so total saving minus the anticipated aggregate is strictly decreasing in the aggregate, and there is at most one step.

With 654 (existence) and 655 (positivity), the 510 step with foreseen surplus exists, is positive and is unique under this condition.

**Not claimed:** uniqueness without the monotone ratio.

Limits (actual): `saving_antitone` assumes `0 ≤ γ`, nonnegative state weights, positive `a`/`c`, and the ratio `c/a` monotone in the aggregate in every state; `step_unique` assumes every household's saving rule is antitone on the domain containing both candidate aggregates. Existence and positivity of the step come from 654/655, not this stage, and uniqueness without the monotone ratio is not claimed.

## Witness and NEGATIVE

Added in this round (none was present), for the headline `step_unique`. `step_unique_witness`: one household (`Fin 1`), saving rule `σ A = 1 - A` antitone on `Set.univ`; headline applied by name against the fixed point `1 / 2`, so every fixed point equals `1 / 2`. `step_unique_hσ_drop_NEGATIVE`: same one household and domain, membership and fixed-point equations retained, named hypothesis `hσ` dropped via `σ A = A`; both `0` and `1` are fixed points, so uniqueness fails. The singleton model checks non-vacuity of `step_unique` and the necessity of `hσ`; it does not instantiate `saving_antitone` or the monotone-ratio input.
