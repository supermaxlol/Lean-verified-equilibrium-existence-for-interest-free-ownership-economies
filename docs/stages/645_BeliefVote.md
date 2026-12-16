# Stage 645 — BeliefVote

Status: PARTIAL

File: [`formal/BeliefVote.lean`](../../formal/BeliefVote.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 8 linter warnings, not errors).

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
