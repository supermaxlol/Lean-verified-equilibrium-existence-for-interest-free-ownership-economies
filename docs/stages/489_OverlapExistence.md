# Stage 489: existence of the joint issue equilibrium with overlapping payoffs

Status: PROVED

File: [`formal/OverlapExistence.lean`](../../formal/OverlapExistence.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 1 clean audit, no sorryAx).

## Setup
Stage 483 proved that the joint issue equilibrium with overlapping payoffs is unique but not that it
exists; stage 488 proved that at given prices a log household has a Kelly portfolio. This stage
supplies existence when all households share the same beliefs `π`.

Write `St = Σ_h S_h` for total savings, `U_j = min(θ_j q_j, K_j)` for aggregate supply at prices `q`,
and `W_s = Σ_j R s j U_j` for the resulting state wealth. The state prices implied by `U` are
`p_s = St π_s / W_s`, and the issue prices they imply are `q'_j = Σ_s p_s R s j`. An equilibrium
price vector is a fixed point of `q ↦ q'`.

## Results
- `lowPrice`, `highPrice`: on the box `[lo, hi]` the map is well defined and maps the box into
  itself. `lo` uses one state in which each issue pays; `hi` uses the floor on state wealth that the
  box guarantees.
- `priceMap_continuous`: the map is continuous on the box, because state wealth is bounded below by
  a positive constant there.
- `overlap_exists`: Brouwer's fixed-point theorem gives a fixed point `q`. At that `q`, every
  household holds `u_h = (S_h/St)·U`; the budget identity `Σ_j q_j U_j = St` holds because the
  implied prices reproduce state wealth, and every reservation price equals `q_j`, so `OverlapEq`
  holds.

## Reading
Uniqueness (stage 483) and existence (this stage) now match under common beliefs: the equilibrium
prices are the unique clearing prices, and every household's state wealth is pinned down, though
individual holdings need not be when issues are redundant.

## Open
- Heterogeneous beliefs. The state-price reduction needs a common `π`, so the fixed point is over
  prices alone; with different beliefs the map is a correspondence and needs a selection argument.
- An issue that pays nothing in every state: no positive price can clear it, and the box
  construction requires every issue to pay in some state (`hpay`) and every state to be covered
  (`hcov`).
- Non-log utility with overlap.