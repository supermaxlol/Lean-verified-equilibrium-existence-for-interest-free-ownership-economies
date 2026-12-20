# Stage 881 — ReciprocalOwnership (issuance rules that respond to the distribution they create)

Status: PROVED

File: [`formal/ReciprocalOwnership.lean`](../../formal/ReciprocalOwnership.lean) (11 audited declarations; imports Mathlib only). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Stages 357 and 363 fix the issuance rule and study the distribution it produces. Here the rule is a state too. The distribution moves under the rule. The rule moves in response to the distribution.

## The issuance step

Each date, new shares equal to the fraction `γ > 0` of the outstanding shares are issued. The fraction `λ` goes out pro rata and the rest equally. The distance of each share from `1/n` is then multiplied by `ρ(λ) = (1 + λγ)/(1 + γ)`.

## Proved

- **`issue_dev`, `fixed_rule_closed_form`**: under a fixed rule the distance from equal shares after `t` dates is `ρ(λ)^t` times the starting distance.
- **`pro_rata_freezes`**: pure pro rata issuance leaves every distribution where it is.
- **`reciprocal_settles`**: the reciprocal rule issues pro rata when every share is within `c` of equal, and mixes in an equal part otherwise. From any start, after some date every share stays within `c` of equal and issuance is pro rata at every later date.
- **`no_fixed_rule`**: if a share starts more than `c` from equal, no fixed rule reaches both goals. Pro rata freezes the concentration. Every other fixed rule is never pro rata.
- **`reciprocal_path_exists`**: the coupled recursion defines a path from any start.
- **`exact_macro_iff`**: a macro state has an exact transition rule exactly when micro states with the same macro state always have successors with the same macro state.
- **`macro_not_exact`**: when new shares are bought out of savings, the Herfindahl index is not an exact macro state. Two economies with shares `(4/5, 1/5)` move to different indices depending on whether the rich or the poor household is the patient one. The omitted variable is the spread of patience.
- **`common_saving_exact`**: with a common saving rate the distribution does not move, so the index is exact.

## Relation to the cybernetics programme

The general cross-scale theory is in the separate cybernetics repository:

- `CrossScale` covers exact commutation;
- `CrossScaleMarkov` covers lumpability and `no_chain_of_split`;
- `MultiAgentEvolution.cooperation_needed` covers the emergence gap;
- `CoupledEndogenous` shows that switching between rules can destroy viability.

That last failure cannot happen here, because every rule with `λ ∈ [lo, 1]` weakly shrinks the distance from equal shares.

## Not claimed

- The rule is one threshold rule. It is not chosen by a modelled vote.
- The issuance step has no prices or production.
- No stochastic aggregation result is proved here.

## Witness and NEGATIVE (backfill)

- `reciprocal_settles_witness` applies `reciprocal_settles` by name at two households (`Fin 2`), `n = 2`, `γ = 1`, band `c = 1 / 10`, mixed rule `lo = 0`, concentrated starting shares `![1, 0]` and initial rule `lam 0 = 0`, with the coupled path obtained from `reciprocal_path_exists` at the same parameters.
- `reciprocal_settles_NEGATIVE` drops the single named hypothesis `hlo1` (`lo < 1`): the same model with `lo = 1` (forcing `lam 0 = 1`). Both branches of the rule then give `lam t = 1`, issuance is always pro rata, the shares `![1, 0]` never move, and household `0` stays at distance `1 / 2 > 1 / 10` from equal shares, so the settling conclusion is false.
- Qualified `#print axioms` lines added for both (audited count 9 → 11). No existing statement was weakened or changed. Label: the formal header lists the results under "**Proved.**" but carries no explicit `Status:` label; the note label **PROVED** agrees with that list and is left unchanged, not upgraded.
