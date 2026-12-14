# Stage 697 — ProfileUnique

Status: NEGATIVE

File: [`formal/ProfileUnique.lean`](../../formal/ProfileUnique.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 1 linter warning, not errors).

Is 684's anticipated vote profile unique? (684 open item)

## Results
1. `not_unique`: NO in general — a self-fulfilling favourite (fav τ = τ) makes every profile foreseen.
2. `med_lip`: under generic weights a weighted median moves no more than the favourites.
3. `profile_unique`: YES when weights are fixed and generic and favourites are L-Lipschitz with L < 1 (sup norm); then 684's path is unique outright.

## Not claimed / OPEN
- Weights that react to the anticipated profile.
- When 524/507 favourites satisfy the Lipschitz condition.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 707, 721: selection among profiles; weights reacting to the profile OPEN.
- Whatever the list does not cover stays OPEN.

## Update 2026-12-02 (stage 756)
756 `LeastFromBottom` (compiled): with fixed weights and favourites that are monotone and continuous from below,
learning from the bottom by the voted median rises to the least foreseen profile (`least_from_bottom`). With weights that
react to the profile it can cycle for ever although a foreseen profile exists (`reacting_cycle`, NEGATIVE).
