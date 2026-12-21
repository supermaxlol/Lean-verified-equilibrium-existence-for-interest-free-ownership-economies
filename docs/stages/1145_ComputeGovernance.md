# Stage 1145: ComputeGovernance (governing the compute firm)

File: [`formal/ComputeGovernance.lean`](../../formal/ComputeGovernance.lean) (9 audited declarations; imports `ComputeOwnershipDistribution`, `ControlRights`, `UnilateralControl`, `GovernedEconomy`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. One change at a time. Unequal patience revote remains OPEN.

**Results.**

* Setting: Stage 1144 left open who chooses the issue rule, the grant and the fee. Owners vote with their shares (Stage 1081), a controller may hold a private benefit (Stage 1080), and votes may be capped (Stage 1084).
* `cashflow_aligned`: an owner with stake `s > 0` and no private benefit gains from a change exactly when it raises the firm's value (Stage 1080).
* `fee_capture` (NEGATIVE): a controller who receives a fee `b` outside its stake approves a change that lowers the firm's value by `dV` whenever `s(-dV) < b`, and the other owners lose `(1 - s)(-dV)`. A platform fee paid to the controller is such a benefit (Stage 1144).
* `one_decision`: with quota at least one half, two disjoint coalitions cannot both carry a vote (Stage 1081).
* `cap_no_dictator`, `uncapped_dictator` (NEGATIVE): a suitable cap leaves no single owner decisive; without it, an owner above the quota decides alone (Stage 1084).
* `grant_vote_transfers` (NEGATIVE): a coalition that votes a grant moves `V₀ - p* = (1 - λ)γp* > 0` from existing owners to the grant's recipients (Stages 887, 1144).
* `governed_rule_stable`: with equal patience the share-weighted vote on the issue rule never changes along the equilibrium (Stage 1127, restated).

* `cashflow_aligned_witness`: witness applying `cashflow_aligned` by name at stake `s = 1 / 2`, `dV = 2`; `cashflow_aligned_NEGATIVE_dropping_hs` (NEGATIVE) is the same `dV = 2` with stake `s = 0`, dropping the single named hypothesis `hs : 0 < s`: the gain is `0` although value rises, so the alignment equivalence fails. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1080 (`gain`, `aligned_iff`, `wedge_destroys`, `outside_loss`), Stage 1081 (`Decisive`, `quota_proper`), Stage 1084 (`cap_blocks`, `cap_dictator_contrast`), Stage 1144 (`grant_dilutes`), Stage 1127 (`governed_vote_constant`).


## Not claimed

Amendment procedures over many dates, and a vote retaken each date with unequal patience (OPEN, as in Stage 1127). Any real voting rule or platform.
