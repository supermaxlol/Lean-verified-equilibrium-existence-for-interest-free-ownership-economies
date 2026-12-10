# Release notes — 11 December 2026 (v2.23)

Extends v2.22 (724 modules, 5,025 audited declarations) with Stage 882 (1 module, 13 audited
declarations). No earlier module is changed.

- Modules: 725 (was 724). Audited declarations: 5,038 (was 5,025).
- The new module builds with 0 errors and 0 warnings, no `sorryAx`, and every audited declaration
  depends only on `propext`, `Classical.choice` and `Quot.sound`.

## What is new

| Step | What is proved | Stage |
|---|---|---|
| I. Shares as a distribution | The number of households is the size of the household type. Issuance keeps shares non-negative and summing to one (`issue_simplex`); the deviation factor is `ρ(λ)` (`issue_dev`) | 882 |
| J. Saving from patience | The log saver's optimal rule saves the fraction `β` (`rule_is_optimal`, from Stages 264 and 277). With optimal saving and a common return, shares move by `β_h s_h / Σ β_k s_k` (`share_step`); every less patient household's share tends to zero (`impatient_share_vanishes`); an equal part in issuance puts a floor under every share (`equal_part_floor`, `equal_part_positive`) | 882 |
| K. A vote on the rule | Households below the mean vote for more mixing and those above for pro rata (`support_lower`, `support_higher`); the most mixed rule or pure pro rata wins every pairwise vote by the weight below versus above the mean (`low_beats_iff`, `high_beats_iff`); no household crosses the mean, so the voted rule never changes under one vote per household or share-weighted votes (`vote_constant_fixed_weights`, `vote_constant_share_weighted`, `voted_closed_form`); shares `(3/5, 1/5, 1/5)` mix under one vote per household and freeze under share-weighted votes (`per_head_mixes`, `share_weighted_frozen`) | 882 |

So a self-interested vote never reproduces the switch of Stage 881. It always picks a fixed rule,
and by `no_fixed_rule` a fixed rule misses one goal when some share starts outside the band.

## Not claimed

- Voters are myopic and compare next-date shares only; no agenda or strategic voting.
- Patience and the common return are given; the issuance step has no prices or production.
- The joint path with optimal saving and issuance at every date is not solved.
- That the finite-horizon equilibrium of Stage 874 converges to the paths of Stages 878 or 880.
- Enterprise capacity `Y` in Stages 872–877 remains a primitive.
