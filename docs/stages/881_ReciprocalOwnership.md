# Stage 881 — ReciprocalOwnership (issuance rules that respond to the distribution they create)

Status: PROVED

File: [`formal/ReciprocalOwnership.lean`](../../formal/ReciprocalOwnership.lean) (9 audited declarations; imports Mathlib only). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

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
