# Stage 658: UndefeatedUnique

Status: PROVED

File: [`formal/UndefeatedUnique.lean`](../../formal/UndefeatedUnique.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 5 linter warnings, not errors).

**Question (653's tie rule):** Stage 524's `csel` chooses arbitrarily among the pooling rates that no rival defeats. Stage 653 needed an extra rule, "keep the anticipated rate", to make sure `csel` returns the foreseen rate. Is that rule needed?

**Answer:** Generically, no.
- `undefeated_median`: with strictly concave values (645 `holder_strict`), every undefeated rate is a weighted median of the favourite rates. This is the converse of 653. The argument: if less than half the weight had a favourite at or below `m`, then the least favourite above `m` would be strictly preferred to `m` by more than half the weight.
- `median_unique`: suppose no coalition holds exactly half the weight. An odd number of households with equal weights is one example. Then the weighted median is unique.
- `csel_eq`: so 524's `csel` returns exactly the foreseen rate of 652/653, and no tie rule is needed.

The half-weight condition fails only on finitely many hyperplanes of weight vectors.

**Not claimed:** the knife-edge case where some coalition holds exactly half the weight. There the undefeated rates form an interval, and 653's tie rule is still needed.
