# Stage 665: uniqueness of the foreseen-surplus step under dilution (special case of stage 656)

Status: PARTIAL (aligned to the `formal/StepUnique.lean` file header, which says PARTIAL; this note previously said PROVED — label mismatch flagged)

File: [`formal/StepUnique.lean`](../../formal/StepUnique.lean). Axiom audits: 5 qualified `#print axioms` (`StepUnique.saving_anti`, `StepUnique.sigma_anti`, `StepUnique.fixed_unique`, `StepUnique.fixed_unique_witness`, `StepUnique.fixed_unique_hσ_drop_NEGATIVE`); `evidence/axioms/StepUnique.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Setting (stage 654): each household saves σ_h(A), its unique optimum given the anticipated aggregate A. A step is a fixed point A = Σ_h σ_h(A).

- **(i) `log_gap_mono`.** The gain log(a x' + c) − log(a x + c) from saving x' > x rises with a and falls with c. It reduces to (x' − x)(a c' − a' c) ≥ 0.
- **(ii) `saving_anti`.** A lower return a and a higher lump sum c weakly lower the optimal saving. If saving rose instead, the larger saving would also be optimal at the original parameters, which contradicts 654's `opt_unique`.
- **(iii) `sigma_anti`.** Each σ_h is nonincreasing in A when two things hold as aggregate saving rises:
  - the pooled return per unit a_t(A) does not rise (dilution);
  - the lump-sum part c_t(A) does not fall.
- **(iv) `fixed_unique`.** Then Σσ_h(A) − A is strictly decreasing, so the step is unique. Together with 654, the step exists and is unique.

**Not claimed:** uniqueness when returns rise with the aggregate (increasing returns to pooling). In that case several steps can exist.

**Overlap note (2026-12-01):** stage 656 `SurplusUnique` already proved step uniqueness under the weaker condition that c/a does not fall with the aggregate. Falling a together with rising c implies that condition. So 665 is a special case of 656 with a derivative-free proof, and it does not close anything new. Uniqueness without the monotone ratio is still OPEN.

Limits (actual): `fixed_unique` assumes every household's saving function is antitone in the aggregate (`hσ`) and two fixed points; `sigma_anti` derives antitonicity only under dilution (`a` nonincreasing in `A`) plus non-falling lump sums (`c` nondecreasing in `A`), with each `σ A` a supplied optimum. Uniqueness when returns rise with the aggregate is not claimed, and stage 656 already covers a weaker monotone-ratio condition.

## Witness and NEGATIVE

`fixed_unique_witness`: one household (`Fin 1`), constant saving `σ h A = 1/2`, step `A = B = 1/2`; `fixed_unique` applied by name. `fixed_unique_hσ_drop_NEGATIVE`: one household with `σ h A = A`; both fixed-point equations retained (steps `0` and `1`), `hσ` dropped, and the steps differ. The witness uses constant saving, so it does not exhibit the dilution mechanism of `sigma_anti`.
