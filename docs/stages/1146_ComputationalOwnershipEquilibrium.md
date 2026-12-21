# Stage 1146: ComputationalOwnershipEquilibrium (One-period computational ownership equilibrium)

File: [`formal/ComputationalOwnershipEquilibrium.lean`](../../formal/ComputationalOwnershipEquilibrium.lean) (7 audited declarations; imports `ComputeIndustryGE`, `ComputeGovernance`, `ComputeEventStateContracts`, `ComputeProjectFinanceability`). Count corrected in this round to the 7 `#print axioms` lines in the formal file (the note previously said 5); no formal change in this round, and no new compile or CI verdict is in evidence for this round.

Status: **PARTIAL**. One period at a time, log utility and full depreciation. Bundle restrictions remain for later batches.

**Results.**

* spending_derived: compute spending is derived from households, M_t = theta (1 - alpha beta) Y_t (Stage 1130 goods_clear and law).
* spending_pos: spending is positive when theta > 0.
* one_period_bundle_supplied_parts: at every date, capital and goods clear and incomes exhaust output (1130); spending is derived; the compute industry clears at unit cost with zero profits (1137); projects at the competitive rent need no buffer (1140); the buyer's book owes price times recognised finished jobs (1142).
* no_compute_demand (NEGATIVE): with theta = 0 nobody buys compute.
* owners_not_pinned (NEGATIVE): the operators' shares are not determined (1137 split_free; compare 1131).

**Built on.** Stages 1130, 1131, 1136, 1137, 1140, 1142.


## Not claimed

Dates linked by compute capital (Stage 1147). Partial depreciation or CRRA in this capstone. Compute as an input to goods, and compute input costs taken out of goods output. Any number about a real economy.

Witness status: `one_period_linked_core_witness` applies the linked core at concrete parameters and exports positive derived spending. No witness is claimed for unlinked legs 4 and 5 as equilibrium links.

## Batch F hollow audit

PARTIAL. Linked core legs 1 to 3 share households and derived spending. Operator split is supplied. Project and buyer-book legs are unlinked cited parts. Taste range and unit-cost positivity are not in the bundle hypotheses.
