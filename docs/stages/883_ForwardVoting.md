# Stage 883 — ForwardVoting (forward-looking voters on the issuance rule)

Status: PROVED

File: [`formal/ForwardVoting.lean`](../../formal/ForwardVoting.lean) (19 audited declarations; imports Mathlib, `VotedOwnership`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

Stage 882 let households vote on the issuance rule one date at a time. Each voter looked only at
the next date. This stage lets voters judge a whole plan of rules `λ_0, λ_1, …` over any horizon.

**Part A. The voted rule is a proper rule.** `votedRule_le_one`, `lo_le_votedRule`: with
`lo ≤ 1`, the voted rule lies in `[lo, 1]`. `votedPath_simplex`: if `0 ≤ lo ≤ 1`, the voted path
keeps shares a distribution at every date, for any voting weights.

**Part B. Any plan of rules.** `planPath` issues with rule `λ_t` at date `t`.
`plan_dev`: the deviation from equal shares after `t` dates is the product of the factors
`ρ(λ_k)` times the first deviation.

**Part C. The best plan.** Fix rules in `[lo, 1]`.
* `below_best_plan`: a household below the equal share does best, at every date, under the
  constant plan `lo`.
* `above_best_plan`: a household at or above the equal share does best, at every date, under the
  constant plan `1`, which keeps its share.
* `forward_below_best`, `forward_above_best`: the same holds for any non-negative discounted sum
  of future shares over any horizon.
* `forward_prefers_lower_iff`: between two constant plans `l < l'`, a forward voter prefers the
  lower one exactly when it starts below the equal share. This is the same test as the one-date
  vote of Stage 882.

So looking further ahead does not change any household's vote. A plan that switches rules is
never a household's strict favourite.

## Not claimed

Voters who expect their own vote to change future votes strategically, and voting weights that change in ways the voter can exploit.

## Witness and NEGATIVE (backfill)

- `forward_prefers_lower_iff_witness` applies `forward_prefers_lower_iff` by name at two households (`Fin 2`), `γ = 1`, constant plans `l = 0` and `l' = 1`, unit weights, horizon `T = 1`, shares `![1, 0]` and household `1` below the equal share, and records the resulting strict preference for the lower plan.
- `forward_prefers_lower_iff_NEGATIVE` drops the single named hypothesis `hγ` (`0 < γ`): the same model with `γ = 0`. With no issuance the rule cannot move shares, so both constant plans give household `1` the same forward value while it still starts below the equal share, and the stated equivalence is false.
- Qualified `#print axioms` lines added for both (audited count 17 → 19). No existing statement was weakened or changed. **Label mismatch flagged:** the formal header carries no explicit `Status:` label, so the note label **PROVED** cannot be aligned to a formal-header label; it is left unchanged and not upgraded.
