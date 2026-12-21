# Stage 882 — VotedOwnership (shares as a distribution, saving from patience, a vote on the rule)

Status: PROVED

File: [`formal/VotedOwnership.lean`](../../formal/VotedOwnership.lean) (15 audited declarations; imports Mathlib and `SaverOptimalityAll`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Stage 881 left three gaps. Its shares were any real vector, and the number of households `n` was a free parameter. Its saving rates were inputs. Its issuance rule was imposed, not chosen. This stage closes each gap in the same issuance model.

## Part A. Shares are a distribution

The number of households is now the size of the household type, `Fintype.card I`.

- **`issue_simplex`**: if shares are non-negative and sum to one, they still are after issuance with `λ` between 0 and 1.
- **`issue_dev`**: each share's distance from `1/n` is multiplied by `ρ(λ) = (1 + λγ)/(1 + γ)`.

## Part B. Saving comes from patience

A household with log utility, patience `β` and gross return `R` consumes the fraction `1 − β` of its wealth and carries the rest.

- **`rule_is_optimal`**: this rule reaches the value function, and every feasible plan with convergent utility does no better. This restates Stages 264 and 277. So the saving rate equals patience (`saving_is_patience`). It is derived, not assumed.
- **`share_step`**: when every household saves optimally and wealth compounds at a common return, shares move by `s'_h = β_h s_h / Σ_k β_k s_k`.
- **`impatient_share_vanishes`**: if one household is more patient than another, the less patient one's share tends to zero. Pro rata compounding hands ownership to the most patient.
- **`equal_part_floor`, `equal_part_positive`**: an issuance with an equal part (`λ < 1`, `γ > 0`) puts every share above `(1 − λ)γ / (n(1 + γ))`, whatever saving did before.

## Part C. A vote on the rule

Each household votes for the rule that gives it the larger share next date. Votes carry weights.

- **`support_lower`, `support_higher`**: between two rules `λ < λ'`, the households below the equal share vote for the lower one and those above vote for the higher one. This does not depend on which two rules are compared.
- **`low_beats_iff`, `high_beats_iff`**: so the most mixed rule beats every other rule exactly when the weight below the mean exceeds the weight above it. Pure pro rata wins exactly when the reverse holds.
- **`below_invariant`, `above_invariant`**: issuance never moves a household across the mean.
- **`vote_constant_fixed_weights`, `vote_constant_share_weighted`**: hence the voted rule is the same at every date. This holds with one vote per household and with votes weighted by shares.
- **`voted_closed_form`**: the voted path is a fixed-rule path, `s_t − 1/n = ρ^t (s_0 − 1/n)`.
- **`per_head_mixes`, `share_weighted_freezes`, `share_weighted_frozen`**: take shares `(3/5, 1/5, 1/5)`. One vote per household picks the mixed rule. Votes weighted by shares pick pro rata, and the distribution never changes.

## What this means

A self-interested vote never produces the switch of Stage 881. It always picks a fixed rule. By `ReciprocalOwnership.no_fixed_rule`, a fixed rule misses one of the two goals when some share starts outside the band. The switch needs something the vote does not see, such as a cost of mixing or voters who look further ahead.

Patience and issuance pull in opposite directions. Optimal saving with pro rata compounding concentrates ownership in the most patient household. An equal part in issuance keeps every share above a floor.

## Not claimed

- Voters are myopic: they compare next-date shares only.
- Patience and the common return are given. The issuance step has no prices or production.
- The vote is pairwise majority among rules. No agenda, coalition or strategic voting is modelled.
- Part B and the issuance step are proved separately. Their joint path with optimal saving and issuance at every date is not solved.

## Witness and NEGATIVE (already in file)

- `witness_issue_simplex` already applies `issue_simplex` by name at two households, `γ = 1`, `λ = 1 / 2`, concentrated shares `![1, 0]`: the issued shares are a distribution and household `1` receives exactly `1 / 8`.
- `issue_simplex_NEGATIVE` already drops the single named hypothesis `hl1` (`λ ≤ 1`) in the same model: at `λ = 2` household `1`'s issued share is `-1 / 4`, so the result is not a distribution.
- No formal change was made in this backfill round; the audited count above is corrected from 13 to the 15 qualified `#print axioms` lines actually in the file. **Label mismatch flagged:** the formal header carries no explicit `Status:` label, so the note label **PROVED** cannot be aligned to a formal-header label; it is left unchanged and not upgraded.
