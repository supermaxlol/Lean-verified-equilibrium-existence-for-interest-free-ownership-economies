# Stage 684 — ForeseenLoop

Status: PARTIAL

File: [`formal/ForeseenLoop.lean`](../../formal/ForeseenLoop.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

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
