# Stage 657: ControlVotesForeseen

Status: PARTIAL

File: [`formal/ControlVotesForeseen.lean`](../../formal/ControlVotesForeseen.lean). Axiom audits: 3 qualified `#print axioms` (`ControlVotesForeseen.foreseen_profile`, `ControlVotesForeseen.foreseen_profile_witness`, `ControlVotesForeseen.foreseen_profile_hw0_drop_NEGATIVE`); `evidence/axioms/ControlVotesForeseen.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Question (524 limit, beyond 645):** In stage 524 every project has its own control vote. Each holder's favourite design for one project depends on the designs anticipated for all projects, through prices and incomes. Holders also have different beliefs, and their voting weights are holdings that move with prices. Can all the votes be foreseen at once? Stage 645 handled one project, using a 1-D argument.

**Answer:** Yes. `foreseen_profile` gives an anticipated profile `τ ∈ [0,1]^J` such that, for every project `j`, `τ_j` is a holding-weighted median of holders' favourites at `τ`.
- The proof applies Kakutani's theorem (`FixedPointTheorems.kakutani`, already used in the repo) to the median correspondence.
- For each project, the set of weighted medians is a closed interval.
- Its graph is closed: each half-weight condition is a finite union, over groups of holders, of closed conditions.
- Weighted medians exist (`PoolVote.weighted_median`).

By 653 (`median_undefeated`, with single-peaked values from 645), no rival design beats `τ_j` in project `j`'s vote, given the other projects at `τ`. So prices formed at `τ` anticipate every control vote.

**Inputs:** favourites and holdings must be continuous in the anticipated profile. Stage 645's `holder_strict` and stage 651 give this; 651's conditions are checked on paper only.

**Not claimed:**
- Uniqueness.
- Robustness to joint deviations across projects (each vote is held project by project, as in 524).

Limits (actual): `foreseen_profile` takes continuity of every favourite and weight in the anticipated profile, nonnegative weights, and favourites in `[0,1]` as hypotheses; deriving that continuity from prices/incomes (645/651, with 651's conditions checked on paper only) is not part of this theorem. The conclusion is the median property project by project; the unbeaten-vote reading rests on 653, and uniqueness and joint-deviation robustness are not claimed.

## Witness and NEGATIVE

Added in this round (none was present), for the headline `foreseen_profile`. `foreseen_profile_witness`: one project, one holder (`Fin 1`), constant favourite `1 / 2`, weight `w = 1`; headline applied by name. `foreseen_profile_hw0_drop_NEGATIVE`: same project, holder and favourite, continuity and `hI` retained, named hypothesis `hw0` dropped via `w = -1`; for every profile one median inequality reads `-1 ≤ -2`, so no foreseen profile exists. The singleton model checks non-vacuity of `foreseen_profile` and the necessity of `hw0`; with constant favourites/weights it does not exercise the continuity-in-`τ` input.
