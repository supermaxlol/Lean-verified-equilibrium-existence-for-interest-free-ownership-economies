# Stage 569: CohortNormalForm

File: [`formal/CohortNormalForm.lean`](../../formal/CohortNormalForm.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 3 linter warnings, not errors).

Label: **proved**, under the assumptions below.

The stage-364 equilibrium with issuance satisfies stage 565's normal form.

Stage 568 gives the forward cohort form. Here it is solved and rescaled. Put
`κ = (γ−1)/γ`, `a = amp g σ/(1+g)`, `e = gσc/(1+g)`, `α = a^κ`, and

  `ρ̂ t = ρ t / α^t`,  `b̂ h = b h · α`,  `π̂ h = x0 h / a`,  `ē = e / a`.

`to_normal`: then `ρ̂` solves `CohortBox.IsFix N π̂ b̂ (1/κ) ē`, the system stage 565 bounds:
`ρ̂ 0 = 1`, `ρ̂ > 0`, and `ρ̂_t^{1/κ} = ∑_h π̂_h T̂_h(t)/T̂_h(0) + ē ∑_{1≤j<t} ρ̂_j^{1/κ} ∑_h T̂_h(t)/T̂_h(j)`.
Tails are unchanged by the rescaling (`T̂_h = T_h`), and `ρ̂_t^{1/κ} = P_t / a^t`.

`box`: so every equilibrium (with `γ > 1`, `g, σ, c ≥ 0`, `x0 ≥ 0` not all zero, `b > 0`, positive returns) has its
rescaled path in a box `[m, M]` with `m > 0` and `M` depending only on the data. This is the compactness input of
stage 564, now for the model itself.

Status: PROVED. With stages 564–568 this leaves one link: the derivative of the map (stage 570).

Witness/NEGATIVE backfill: `box_witness` applies `box` to the concrete equilibrium of `witness_unique_noissuance`. `box_NEGATIVE` drops `0 < amp g σ` (`ham`) with `g = 1`, `σ = 2`, `c = 1 / 2`: the same path is still an equilibrium, but rescaling divides by `0` and no box with `m > 0` contains the rescaled path. Label unchanged: PROVED; derivative link stage 570.
