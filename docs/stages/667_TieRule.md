# Stage 667: the exact-half tie in 524's pool vote, with a fixed tie rule (closes 658's knife-edge item)

Status: PROVED

File: [`formal/TieRule.lean`](../../formal/TieRule.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 1 linter warning, not errors).

Background: 658 settled the generic case, where no coalition holds exactly half the weight. At the knife edge the undefeated rates form an interval. Stage 653 used the tie rule "keep the anticipated rate", which depends on what households anticipate. This stage uses a fixed rule that does not: **take the lowest undefeated rate** (`cselLow`).

- **(i) `lmed_least`.** If at least half the weight has favourite at or below m, then 550's lower median `lmed` is ≤ m.
- **(ii) `lowest_undefeated`.** With strictly concave values (645 `holder_strict`), the undefeated rates have a least element, and it is `lmed` of the favourites. This holds for any nonnegative weights, ties included:
  - 653 shows `lmed` is undefeated;
  - 658 shows every undefeated rate is a median, hence ≥ `lmed` by (i).
- **(iii) `cselLow_eq`.** The rule returns `lmed`.
- **(iv) `foreseen_low`.** Assume favourites are continuous in the anticipated rate (550's hypothesis; see 554/651). Then by 550's `foreseen_fixed`, some anticipated rate τ is exactly what the fixed rule returns at the incomes τ induces.

**Result:** 653's anticipation-dependent tie rule is not needed. The rule "lowest undefeated rate" (or, symmetrically, "highest") gives a foreseen rate for every weight vector.

**Inherited hypotheses:**
- continuity of favourites (550/554/651);
- `hdiff`: each household's income differs from the mean in some state it thinks possible.
