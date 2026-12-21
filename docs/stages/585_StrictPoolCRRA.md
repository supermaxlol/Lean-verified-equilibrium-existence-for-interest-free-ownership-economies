# Stage 585: StrictPoolCRRA


Batch H status line: Status: PROVED for the stated conditional result only. Any warning count in the original note is a historical compile record, not a current verdict.
File: [`formal/StrictPoolCRRA.lean`](../../formal/StrictPoolCRRA.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx).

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

## Witness and NEGATIVE

Witness: `vc_foreseen_crra_witness`.
Two states with weights `1`, own income `1` in both states, pooled
income `![1, 2]`, curvature `δ = 1`, one household of weight `1`.
Every hypothesis of `vc_strict_crra` and of `vc_foreseen_crra` is
checked, and both headlines are applied by name.

NEGATIVE: `vc_strict_crra_hδ_drop_NEGATIVE`.
The same states, weights and incomes with `δ = -2`, dropping the named
hypothesis `hδ : -1 < δ`; the weight, own-income, pooled-income and
difference hypotheses are retained.
The pooling value is `1 / 2 + (1 + t) ^ 2 / 2` (`vc_neg_two`),
strictly convex, so strict concavity fails.

Limits: the witness has one household and two states. The NEGATIVE
shows the strict-concavity step fails at `δ = -2`; it does not claim
the foreseen-median conclusion of `vc_foreseen_crra` fails there.
Scope stays stage 524's model, finite states, `δ > -1`.
