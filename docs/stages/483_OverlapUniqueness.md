# Stage 483: the issue equilibrium with overlapping payoffs is unique

Status: PROVED

File: [`formal/OverlapUniqueness.lean`](../../formal/OverlapUniqueness.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits, no sorryAx).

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
