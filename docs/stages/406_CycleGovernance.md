# Stage 406: ownership and governance rules on the cycle

Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 10 declarations with qualified `#print axioms` lines (8 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)). Source: [`formal/CycleGovernance.lean`](../../formal/CycleGovernance.lean).

## What is proved
* Ownership shares are a distribution at every cycle date (`cycle_shares`).
* Share voting can give one household full control (`share_voting_can_concentrate`).
* Capped voting bounds every weight by the cap, and total capped weight by 1.
* One-household-one-vote weights sum to 1.
* Outside issuance dilutes existing owners: weakly in general, strictly for every positive holder.
## Limits
In the model, control has no economic effect. Which rule is chosen, and whether it is legitimate, is not addressed.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_cycle_shares` applies `cycle_shares` to the two-household model (supply `2`, unit data, income `1`, net `1/2`, resources `3`, ownership `1` each, initial shares `1/2`).
* NEGATIVE: `cycle_shares_NEGATIVE` drops `h0 : Admissible N e0 a00` (its `e_pos` component) in the same model with initial resources `-3` each and ownership `1` each (nonnegative and clearing, checked): date-0 consumption clears against total `-6`, impossible, so the conclusion fails for any data.
* Composition: The headline composes the stage-400 cycle with `share_nonneg`/`share_sum`; the witness instantiates it.
* Hollow test: Shares being a distribution at each date is derived from clearing, not supplied. Label unchanged: PROVED.
