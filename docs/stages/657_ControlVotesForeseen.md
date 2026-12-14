# Stage 657: ControlVotesForeseen

Status: PARTIAL

File: [`formal/ControlVotesForeseen.lean`](../../formal/ControlVotesForeseen.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 9 linter warnings, not errors).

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
