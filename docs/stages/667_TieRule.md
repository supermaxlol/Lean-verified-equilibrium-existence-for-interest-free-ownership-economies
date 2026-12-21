# Stage 667: the exact-half tie in 524's pool vote, with a fixed tie rule (closes 658's knife-edge item)

Status: PARTIAL (aligned to the `formal/TieRule.lean` file header, which says PARTIAL; this note previously said PROVED — label mismatch flagged)

File: [`formal/TieRule.lean`](../../formal/TieRule.lean). Axiom audits: 5 qualified `#print axioms` (`TieRule.lowest_undefeated`, `TieRule.cselLow_eq`, `TieRule.foreseen_low`, `TieRule.foreseen_low_witness`, `TieRule.foreseen_low_hf_drop_NEGATIVE`); `evidence/axioms/TieRule.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile verdict was obtained in the backfill round.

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

Limits (actual): `foreseen_low` assumes `δ k > -1`, `π ≥ 0`, incomes `Y, Y' > 0` at every anticipated rate, `hdiff` (each household's incomes differ in some believed state), nonnegative weights with positive total, favourites continuous in the anticipated rate (`hf`, inherited from 550/554/651), favourites in `[0, 1]` (`hI`), and favourites that actually maximise each household's value at the induced incomes (`hpk`, supplied, not derived here). The conclusion is existence of a foreseen rate for the lowest-undefeated rule, not uniqueness of that rate.

## Witness and NEGATIVE

`foreseen_low_witness`: one household and one state (`Fin 1`), `δ = 0`, `π = w = 1`, constant incomes `Y = 1`, `Y' = 2`, constant favourite `1`; `foreseen_low` applied by name. `foreseen_low_hf_drop_NEGATIVE`: same household, `δ`, `π`, `w`, with incomes and favourite stepping at `τ = 1/2` (favourite `1` below, `0` at or above); `hδ`, `hπ`, `hY`, `hY'`, `hdiff`, `hw`, `hW`, `hI` and `hpk` retained, `hf` dropped (the step favourite is discontinuous by the intermediate value theorem), and no foreseen rate exists since `cselLow` returns the favourite by `cselLow_eq`.
