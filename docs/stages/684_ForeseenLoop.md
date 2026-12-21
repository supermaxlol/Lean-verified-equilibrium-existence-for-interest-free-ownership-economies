# Stage 684 — ForeseenLoop

Status: PARTIAL

File: [`formal/ForeseenLoop.lean`](../../formal/ForeseenLoop.lean). Axiom audits: 5 qualified `#print axioms` (`ForeseenLoop.fore_nonempty`, `ForeseenLoop.tpath_sel`, `ForeseenLoop.tpath_exists`, `ForeseenLoop.tpath_exists_witness`, `ForeseenLoop.tpath_exists_hd1_drop_NEGATIVE`); `evidence/axioms/ForeseenLoop.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

At each date the setup is `P X τ`, with prices formed under the anticipated control profile `τ`. `τ` must lie in `Fore X`: for every project it is a holding-weighted median of the favourites it induces (657, Kakutani). Beliefs may differ.

- `fore_nonempty`: a foreseen profile exists at every capacity.
- `tstep_exists`: a next state exists from every state.
- `tpath_sel`: for each selection there is exactly one path, and every step is foreseen.
- `tpath_exists`: a fully foreseen path exists.

Not claimed: uniqueness of `τ` (the path is unique only given the selection); a selection continuous in `X`; joint deviations across projects.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 697, 707, 721: profile not unique in general (697); least/greatest selection (707/721).
- Whatever the list does not cover stays OPEN.

## Update 2026-12-02 (stage 756)
756 `LeastFromBottom` (compiled): with fixed weights and favourites that are monotone and continuous from below,
learning from the bottom by the voted median rises to the least foreseen profile (`least_from_bottom`). With weights that
react to the profile it can cycle for ever although a foreseen profile exists (`reacting_cycle`, NEGATIVE).

Limits (actual): `tpath_exists` assumes depreciation `hd1 : ∀ j, d j ≤ 1`, continuity of favourites and weights `hfav`/`hw`, nonnegative weights `hw0`, favourites in `[0, 1]` `hI`, and an admissible initial state `hp0`; the setup family `P X τ`, favourites, weights and state sequence `ω` are supplied. The foreseen profile `τ` is not claimed unique (path uniqueness holds only given a selection `σ`, `tpath_sel`), no selection continuous in `X` is claimed, and joint deviations across projects are not covered. The file header label is PARTIAL and this note already agreed.

## Witness and NEGATIVE

`tpath_exists_witness`: one state/project/household, constant family `fun _ _ => unitSetup` (679's unit setup), constant favourites `1 / 2` and weights `1`, depreciation `1 / 2`, initial savings and holdings `1`, shocks `fun _ => 0`; `tpath_exists` applied by name. `tpath_exists_hd1_drop_NEGATIVE`: same family, favourites, weights, initial state and shocks with depreciation `d = fun _ => 2`; `hfav`, `hw`, `hw0`, `hI` and `hp0` retained, `hd1` dropped, and any first step forces next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting admissibility.
