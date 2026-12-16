# Stage 519: FalseLosses

Status: PROVED

File: [`formal/FalseLosses.lean`](../../formal/FalseLosses.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 7 clean audits, no sorryAx; 1 linter warning, not errors).

Label: **proved**, under the assumptions below.

Claiming too little, damage done on purpose, and side deals.

Same claims pool as stages 502, 513 and 518.

(i) `underclaim`: a larger claim never lowers the member's resources before fines, so claiming less than the loss
    never pays.
(ii) `res_fund_mono`: a smaller fund never helps.
(iii) `damage_never`: destroying income `x`, which lowers own resources by `(1−τ) x` and the fund by `τ x` and allows
      a claim `cov x`, never pays if `cov + τ ≤ 1`.
(iv) `damage_iff`: where the fund still covers all claims, it pays exactly when `(cov + τ)(1 − 1/N) > 1`.
(v) `coalition_sum`: the members of a coalition together face the same problem as one member with the total loss and
    a refund share `n/N`.
(vi) `coalition_truthful`: if `1 ≤ a F` and the fine is on the coalition's whole false claim, the coalition's total
     is best when it is honest.
(vii) `no_side_deal`: then no division of the proceeds, with transfers that may depend on the audit, makes every
      member of the coalition better off than any division of the honest total.

Limits: one state, known when filing; the coalition is audited as a whole; damage is to income, and whoever does it
is not identified or punished; bribes to auditors are not covered.
