# Stage 665: uniqueness of the foreseen-surplus step under dilution (special case of stage 656)

Status: PROVED

File: [`formal/StepUnique.lean`](../../formal/StepUnique.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 1 linter warning, not errors).

Setting (stage 654): each household saves σ_h(A), its unique optimum given the anticipated aggregate A. A step is a fixed point A = Σ_h σ_h(A).

- **(i) `log_gap_mono`.** The gain log(a x' + c) − log(a x + c) from saving x' > x rises with a and falls with c. It reduces to (x' − x)(a c' − a' c) ≥ 0.
- **(ii) `saving_anti`.** A lower return a and a higher lump sum c weakly lower the optimal saving. If saving rose instead, the larger saving would also be optimal at the original parameters, which contradicts 654's `opt_unique`.
- **(iii) `sigma_anti`.** Each σ_h is nonincreasing in A when two things hold as aggregate saving rises:
  - the pooled return per unit a_t(A) does not rise (dilution);
  - the lump-sum part c_t(A) does not fall.
- **(iv) `fixed_unique`.** Then Σσ_h(A) − A is strictly decreasing, so the step is unique. Together with 654, the step exists and is unique.

**Not claimed:** uniqueness when returns rise with the aggregate (increasing returns to pooling). In that case several steps can exist.

**Overlap note (2026-12-01):** stage 656 `SurplusUnique` already proved step uniqueness under the weaker condition that c/a does not fall with the aggregate. Falling a together with rising c implies that condition. So 665 is a special case of 656 with a derivative-free proof, and it does not close anything new. Uniqueness without the monotone ratio is still OPEN.
