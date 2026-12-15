# Stage 707 — SelectProfile

Status: PARTIAL

File: [`formal/SelectProfile.lean`](../../formal/SelectProfile.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 4 linter warnings, not errors).

A selection rule for 684's anticipated vote profile (697 showed it is not unique in general).

## Results
1. `low_val`, `low_inf`: the lower-median condition is closed under infima (finitely many favourite values).
2. `low_of_not_high`: failure of the upper condition at m gives the lower condition strictly below m.
3. `least_foreseen`: with weights independent of the anticipated profile and favourites MONOTONE in it, a LEAST foreseen profile exists and lies below every foreseen profile (Tarski argument by hand). No continuity, genericity or contraction needed.

Selection "least foreseen profile" is canonical, so 684's path is unique under it. In 697's counterexample it picks τ = 0.

## Not claimed / OPEN
- Monotonicity of 524/507 favourites in the anticipated profile is ASSUMED, and it can FAIL: stage 542
  `ForeseenCounter` (Lean-clean, v2.8) gives a two-household 524 instance (common beliefs, log utility) where
  household 0's favourite falls from full pooling to none as the anticipated rate rises (NEGATIVE). So this
  selection applies only where monotonicity is checked; otherwise 550/554 (continuity of favourites) is the route.
- Weights reacting to the profile; whether adaptive learning reaches the least profile.
- Greatest foreseen profile: drafted in Lean as 721 `GreatestProfile` (reflection), compiled in this release.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 721: greatest foreseen profile.
- Monotone favourites stay NEGATIVE in general (542 ForeseenCounter). Weights reacting to the profile and adaptive learning reaching the least profile stay OPEN.

## Update 2026-12-02 (stage 756)
756 `LeastFromBottom` (compiled): with fixed weights and favourites that are monotone and continuous from below,
learning from the bottom by the voted median rises to the least foreseen profile (`least_from_bottom`). With weights that
react to the profile it can cycle for ever although a foreseen profile exists (`reacting_cycle`, NEGATIVE).
