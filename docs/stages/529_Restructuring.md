# Stage 529: Restructuring

Status: PROVED

File: [`formal/Restructuring.lean`](../../formal/Restructuring.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

A firm that fails, and who bears the loss.

A failed firm has assets `A ≥ 0`. Outside claims `c i ≥ 0` (wages, suppliers, protection) are paid first, pro rata
if assets fall short. What remains goes to owners by share. No owner owes more than they put in.

(i) `paid_sum`: everything is paid out; nothing is created or lost (`∑ claims paid + ∑ owners = A`).
(ii) `claims_first`: owners receive nothing unless claims are paid in full.
(iii) `pro_rata`: when assets fall short, every claim receives the same fraction.
(iv) `limited`: every payment is nonnegative, so no owner or claimant pays in.
(v) `loss_split`: claimants together lose exactly `max(0, C − A)`.
(vi) `continue_unanimous`: if carrying on is worth `V` to owners and `V ≥ A − C`, every owner weakly prefers
     continuing, by share.

Limits: priority among claims, renegotiation and the timing of recovery are not modelled.
