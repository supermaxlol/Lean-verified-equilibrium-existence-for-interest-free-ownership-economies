# Stage 816 — AllocationVote (fund members agree on the energy allocation; a levered owner may not)

Status: PROVED

File: [`formal/AllocationVote.lean`](../../formal/AllocationVote.lean) (6 theorems; imports `EnergyAllocation`). Status: **compiled** for the pre-backfill release version only (fresh build of the release in CI: 0 errors, 0 warnings, 4 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx); the backfill declarations below were not compiled in this round and their axiom-audit output is not in evidence.

## Setting

In the 801 fund, member `h` holds a share `w h > 0` of the payout. The payout is a share `ρ > 0` of the fund's value, so
member `h` receives `w h ρ V` when the allocation is worth `V`.

## Proved

- **(i) `same_ranking`.** Every member ranks any two allocations exactly as the fund's value does.
- **(ii) `unanimous_opt`.** Every member weakly prefers an allocation that maximises value (815) to every feasible
  allocation. A vote among members therefore selects it without dissent.
- **(iii) `state_dominance`.** If one allocation is worth at least as much in every state, every member weakly prefers
  it in every state, whatever the member's attitude to risk.
- **(iv) `risk_shift_example`.** Under debt the owner's stake `max (V − D) 0` is convex, so the owner can prefer an
  allocation with lower expected value. Take debt face 10 and two equally likely states.
  - A safe use is worth 10 in both states. It leaves the owner 0.
  - A risky use is worth 0 or 18. Its expected value is 9, less than 10, yet it leaves the owner 4 in expectation.

  Members of the ownership fund are paid in proportion to value, so they all prefer the safe use (10 > 9).

## Not claimed

- (i)–(ii) treat members as risk-neutral over the fund's value. For members who dislike risk, agreement is proved only
  when one allocation is better in every state (iii).

## Batch H 600 to 899

unanimous_witness_composition applies unanimous_opt in a one-use Stage 815 allocation model and same_ranking at positive weight. zero_weight_ranking_NEGATIVE drops positive member weight in the same ranking model.

## Backfill

Check-first: the witness/NEGATIVE pair (`unanimous_witness_composition`, `zero_weight_ranking_NEGATIVE`, described under Batch H above) was already present in the source, so this round changed the note only — theorem count 4 to 6. Qualified `#print axioms` lines for both are in the source; they were not compiled in this round and audit output is not in evidence. Label check: the formal header carries no explicit PROVED/PARTIAL label, so the note's Status: PROVED has no header label to align to — mismatch flagged, label retained for the proved headlines.
