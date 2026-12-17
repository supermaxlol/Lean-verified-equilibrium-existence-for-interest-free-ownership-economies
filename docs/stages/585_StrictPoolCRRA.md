# Stage 585: StrictPoolCRRA


Batch H status line: Status: PROVED for the stated conditional result only. Any warning count in the original note is a historical compile record, not a current verdict.
File: [`formal/StrictPoolCRRA.lean`](../../formal/StrictPoolCRRA.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

Label: **proved**.

Stage 561 proved strict concavity of stage 524's pooling value `VC δ p a Y` on `[0, 1]` only for log utility (`δ = 0`) and
left CRRA with `δ ≠ 0` OPEN. This stage closes it.

(i) `ut_strict`: for `δ > −1`, `ut δ` is strictly concave on `(0, ∞)`.
    * `−1 < δ < 0`: `ut δ x = (1/|δ|) x^{|δ|}`, `0 < |δ| < 1` (`Real.strictConcaveOn_rpow`).
    * `δ = 0`: `log`.
    * `δ > 0`: `ut δ x = −(1/δ) exp(−δ log x)`; strict concavity of `log`, then convexity and monotonicity of `exp`.
(ii) `vc_strict_crra`: `VC δ p a Y` is strictly concave on `[0, 1]` when some state with positive weight has own income
     different from pooled income.
(iii) `vc_foreseen_crra`: with that condition for every household and curvatures `δ_k > −1`, each household has one
      favourite rate, and some rate is the weighted median of the favourites (stage 554 applied to stage 524).

Status: PROVED. Scope: stage 524's model (values ignore the anticipated rate), finite states, `δ > −1`.
