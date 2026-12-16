# Stage 406: ownership and governance rules on the cycle

Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 8 clean audits `[propext, Classical.choice, Quot.sound]`). Source: [`formal/CycleGovernance.lean`](../../formal/CycleGovernance.lean).

## What is proved
* Ownership shares are a distribution at every cycle date (`cycle_shares`).
* Share voting can give one household full control (`share_voting_can_concentrate`).
* Capped voting bounds every weight by the cap, and total capped weight by 1.
* One-household-one-vote weights sum to 1.
* Outside issuance dilutes existing owners: weakly in general, strictly for every positive holder.
## Limits
In the model, control has no economic effect. Which rule is chosen, and whether it is legitimate, is not addressed.
