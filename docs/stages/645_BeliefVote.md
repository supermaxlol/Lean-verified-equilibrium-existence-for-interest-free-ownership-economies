# Stage 645 — BeliefVote

Status: PARTIAL

File: [`formal/BeliefVote.lean`](../../formal/BeliefVote.lean). Axiom audits: 5 qualified `#print axioms` (`BeliefVote.median_fixed`, `BeliefVote.holder_strict`, `BeliefVote.foreseen_vote`, `BeliefVote.foreseen_vote_witness`, `BeliefVote.foreseen_vote_hw0_drop_NEGATIVE`); `evidence/axioms/BeliefVote.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first three, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Settles:** the voting fixed point in stage 514's open case ("with different beliefs owners disagree, and prices that anticipate a majority vote remain open"). It does not settle all of 514; see the hypothesis below.

## Setting

- One project with two designs; a mixture `a ∈ [0,1]` pays `(1−a)D0 + aD1`.
- When the market anticipates mixture `τ`, holder `k` has incomes `A_k(τ)` under design 0 and `B_k(τ)` under design 1. That is outside wealth plus its holding times the payoff (`holder_diff`).
- Holder `k` votes with its holding `w_k(τ)`.
- Its value of mixture `a` is stage 524's `VC` with its own belief and its own CRRA curvature `δ_k > −1`.

## Results

1. **`median_fixed`:** take any continuous favourites in `[0,1]` and any continuous nonnegative weights, both depending on `τ`. Then some `τ` is a weighted median of the favourites at `τ`, under the weights at `τ`.
   - Proof: two closed sets, "at least half the weight at or below `τ`" and "at least half at or above", cover `[0,1]` and contain `1` and `0` respectively. `[0,1]` is connected, so they meet.
   - This extends 550/554, which needed fixed weights. With share voting the weights move with prices.
2. **`holder_strict`:** each holder's value is strictly concave in the mixture (stages 585/561), whenever its holding is positive and the designs differ in a state it believes possible.
3. **`foreseen_vote`:** so a design mixture exists that is the holding-weighted median of the favourites of holders who anticipate it. With single-peaked values no mixture beats it in a share-weighted majority vote (stage 494). Prices formed at it anticipate the vote.

## Hypothesis (not proved)

The input is a family of price equilibria, indexed by the anticipated mixture `τ`, whose incomes and holdings are continuous in `τ`.
- Existence at each fixed `τ` with different beliefs is of the stage 386 type.
- Continuity in `τ` is not proved here.

## Not claimed

Uniqueness of the foreseen mixture.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 646: continuous equilibrium family (uniqueness of the foreseen mixture: see 658/667).
- Whatever the list does not cover stays OPEN.

Limits (actual): `foreseen_vote` takes as hypotheses a family of design incomes `A k τ`, `B k τ` and vote weights `w k τ` that are continuous in the anticipated mixture `τ`, with positive incomes, nonnegative weights, curvature `δ k > -1`, and designs differing in a believed state for every holder and `τ`. Existence of a price-equilibrium family with these continuity properties is not proved in this stage, uniqueness of the foreseen mixture is not claimed, and the majority-vote unbeaten property of the median rests on stage 494 rather than being part of this theorem's conclusion.

## Witness and NEGATIVE

Added in this round (none was present), for the headline `foreseen_vote`. `foreseen_vote_witness`: one holder (`Fin 1`), one state (`Fin 1`), `δ = 0`, `π = 1`, constant incomes `A = 1`, `B = 2`, weight `w = 1`; headline applied by name. `foreseen_vote_hw0_drop_NEGATIVE`: same holder, state, curvature, belief and incomes, `hdiff` and weight continuity retained, named hypothesis `hw0` dropped via `w = -1`; for every favourite and `τ` one median inequality reads `-1 ≤ -2`, so the conclusion fails. The singleton model checks non-vacuity of `foreseen_vote` and the necessity of `hw0`; with constant incomes/weights it does not exercise the continuity-in-`τ` input that is the stage's remaining hypothesis.
