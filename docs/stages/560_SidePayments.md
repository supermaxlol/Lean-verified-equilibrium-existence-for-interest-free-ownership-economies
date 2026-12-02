# Stage 560: SidePayments

File: [`formal/SidePayments.lean`](../../formal/SidePayments.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Coalitions that share their gains.

Stage 553 shows that a group of attesters deviating from the truth leaves some member strictly worse off. A group could
try to fix that by side payments: members who gain pay those who lose. Here:

(i) `total_falls`: a deviation strictly lowers the group's total pay (each liar loses `R + S`, everyone else is unchanged).
(ii) `side_payments`: so for any transfers among the group that sum to zero, some member ends strictly worse off than
     under truthful reporting. No sharing rule rescues a joint lie.

Status: PROVED under stage 549's assumptions (the check sees the truth; every wrong outcome is challenged). Payments
from outside the group (a briber) are NOT covered: a briber who pays more than `R + S` per liar can buy a lie.
