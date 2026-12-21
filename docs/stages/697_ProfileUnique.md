# Stage 697 — ProfileUnique

Status: PARTIAL

File: [`formal/ProfileUnique.lean`](../../formal/ProfileUnique.lean). Axiom audits: 4 qualified `#print axioms` (`ProfileUnique.not_unique`, `ProfileUnique.profile_unique`, `ProfileUnique.profile_unique_witness`, `ProfileUnique.profile_unique_hgen_drop_NEGATIVE`); `evidence/axioms/ProfileUnique.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 2, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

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

Limits (actual): `profile_unique` assumes fixed voting weights `wc` (independent of the anticipated profile), `hw : ∀ j k, 0 ≤ wc j k`, generic weights `hgen : ∀ j, Generic (wc j)`, and contracting favourites `hlip` with `0 ≤ L < 1` in sup norm; both profiles are assumed foreseen. `not_unique` shows uniqueness fails without such conditions. Weights reacting to the profile and when 524/507 favourites satisfy `hlip` stay OPEN as above. The file header label is PARTIAL; this note previously said NEGATIVE and is corrected to PARTIAL to match (the NEGATIVE is `not_unique`, not the stage label).

## Witness and NEGATIVE

`profile_unique_witness`: one project/holder, favourites `τ j / 2`, `L = 1 / 2`, unit weight (generic, `generic_one`), zero profile foreseen; `profile_unique` applied by name. `profile_unique_hgen_drop_NEGATIVE`: same favourites and `L` with weight `0`; `hL0`, `hL`, `hw`, `hlip` retained, `hgen` dropped, and both `0` and `1` are foreseen, so uniqueness fails.
