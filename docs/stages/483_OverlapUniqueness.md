# Stage 483: the issue equilibrium with overlapping payoffs is unique

Status: PROVED

File: [`formal/OverlapUniqueness.lean`](../../formal/OverlapUniqueness.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 7 clean audits, no sorryAx).

## Setup
Issue `j` pays `R s j ≥ 0` per unit in state `s`; payoffs may overlap across states. Log households `h` with beliefs `π h > 0` (summing to 1) and savings `S h > 0` buy units `u h j ≥ 0`; firms supply `min(θ_j q_j, K_j)`. `Kelly`: the household's Kuhn–Tucker conditions (positive wealth in every state, full spending, price ≥ reservation price `S Σ_s π_s R s j / W_s`, with equality for every issue held). `OverlapEq`: positive prices, every household `Kelly`, every market clears.

## Results
- `spend_bound`: under `Kelly`, `Σ_s π_s W_s(v)/W_s(u) ≤ q·v/S` for every `v ≥ 0`.
- `kelly_kkt_optimal`: a `Kelly` portfolio maximises expected log utility among all affordable portfolios with positive wealth, corner portfolios included.
- `house_overlap`: for `Kelly` portfolios at two price systems, `Σ_j (u_j − u'_j)(q_j − q'_j) ≤ 0`, with equality only if state wealth coincides.
- `overlap_unique`: two equilibria have the same prices, and every household has the same wealth in every state.

## Reading
Unit holdings need not be unique: with redundant issues households can swap them without changing wealth. Prices are pinned because every issue is held by someone, and its price equals that holder's reservation price, which depends only on state wealth.

## Open
- Existence of the equilibrium with overlapping payoffs.
- Non-log utility with overlapping payoffs.

## Witness/NEGATIVE backfill
- `overlap_unique_witness`: one household, beliefs `![1/2, 1/2]`, payoffs `![![1, 3], ![1, 0]]`, savings `4`, prices `![1, 1]`, units `![3, 1]`, `θ = K = ![3, 1]`; both equilibria constructed and checked, then `overlap_unique` applied.
- `overlap_unique_NEGATIVE`: two households, `θ = K = 2`, savings `2`, prices `![1, 1]`, payoffs `![![1, 1], ![1, 0]]`, with named hypothesis `hπ` (positive beliefs) dropped at beliefs `![1, 0]` (still summing to `1`); equilibria `![1, 1]`/`![1, 1]` vs `![3/2, 1/2]`/`![1/2, 3/2]` have the same prices but household `0` state-`1` wealth `1` vs `3/2`, so the wealth conclusion fails.
- Composition: imported stage-482 `supply_mono` in `overlap_unique`. Existence with overlapping payoffs remains OPEN as above.
