# Stage 658: UndefeatedUnique

Status: PARTIAL

File: [`formal/UndefeatedUnique.lean`](../../formal/UndefeatedUnique.lean). Axiom audits: 5 qualified `#print axioms` (`UndefeatedUnique.undefeated_median`, `UndefeatedUnique.median_unique`, `UndefeatedUnique.csel_eq`, `UndefeatedUnique.median_unique_witness`, `UndefeatedUnique.median_unique_hhalf_drop_NEGATIVE`); `evidence/axioms/UndefeatedUnique.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first three, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Question (653's tie rule):** Stage 524's `csel` chooses arbitrarily among the pooling rates that no rival defeats. Stage 653 needed an extra rule, "keep the anticipated rate", to make sure `csel` returns the foreseen rate. Is that rule needed?

**Answer:** Generically, no.
- `undefeated_median`: with strictly concave values (645 `holder_strict`), every undefeated rate is a weighted median of the favourite rates. This is the converse of 653. The argument: if less than half the weight had a favourite at or below `m`, then the least favourite above `m` would be strictly preferred to `m` by more than half the weight.
- `median_unique`: suppose no coalition holds exactly half the weight. An odd number of households with equal weights is one example. Then the weighted median is unique.
- `csel_eq`: so 524's `csel` returns exactly the foreseen rate of 652/653, and no tie rule is needed.

The half-weight condition fails only on finitely many hyperplanes of weight vectors.

**Not claimed:** the knife-edge case where some coalition holds exactly half the weight. There the undefeated rates form an interval, and 653's tie rule is still needed.

Limits (actual): `csel_eq` assumes strictly concave holder values via 645 `holder_strict` (curvature `δ k > -1`, nonnegative beliefs, positive incomes, designs differing in a believed state), nonnegative weights, no coalition holding exactly half the weight (`hhalf`), and a foreseen rate that is already a weighted median of the favourites. The knife-edge half-weight case is excluded, and genericity of `hhalf` is stated, not formalised as a measure/topology claim.

## Witness and NEGATIVE

Added in this round (none was present), for the headline leg `median_unique`. `median_unique_witness`: one holder (`Fin 1`), favourite `t = 1 / 2`, weight `w = 1` (no coalition holds exactly half of the total `1`); headline applied by name against the median `1 / 2`. `median_unique_hhalf_drop_NEGATIVE`: same holder and favourite, `hw` retained, named hypothesis `hhalf` dropped via `w = 0` (the empty coalition holds exactly half of the total `0`); every rate is then a weighted median, so uniqueness fails. `csel_eq` itself is not instantiated: dropping `hhalf` cannot falsify its conclusion about the arbitrary selection `csel`, which could still return the foreseen rate.
