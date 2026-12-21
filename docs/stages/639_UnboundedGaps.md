# Stage 639 — UnboundedGaps

Status: PARTIAL (aligned to the `formal/UnboundedGaps.lean` file header; this note previously said PROVED — label mismatch flagged)

File: [`formal/UnboundedGaps.lean`](../../formal/UnboundedGaps.lean). Axiom audits: 6 qualified `#print axioms` (`UnboundedGaps.gap_floor`, `UnboundedGaps.gap_decay`, `UnboundedGaps.no_uniform_floor`, `UnboundedGaps.restore`, `UnboundedGaps.gap_floor_witness`, `UnboundedGaps.gap_floor_hs_drop_NEGATIVE`); `evidence/axioms/UnboundedGaps.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 4, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Claim.** (i) `gap_floor`: any returns in [g_min, ·], any contributions, every path: after a contribution ≥ ε at time s, the share at s+1+i is ≥ (ε/D)(g_min/D)^i. Never wiped out; each contribution restores ≥ ε/D.
(ii) Sharpness: two households, g = 1, the other contributes 1 each period. An idle period halves the intermittent share (`halve`), G idle periods leave ≤ 2^(−G) (`gap_decay`), and unbounded idle stretches push the share below every δ > 0 (`no_uniform_floor`), while each contribution of ε restores ≥ ε/(2+ε) (`restore`).
**Result.** With 610: a uniform floor needs bounded gaps; with unbounded gaps the exact floor is the gap-dependent one in (i). Unbounded-gap item CLOSED.

Limits (actual): `gap_floor` assumes nonnegative shares summing to one (`hx`, `hx1`), nonnegative contributions (`he`), returns bounded below by `gmin > 0` (`hgmin`, `hg`), the per-period total bound `∑ g + ∑ e ≤ D` (`hD`) with `gmin ≤ D` (`hgD`), `ε > 0` (`hε`), the share dynamics (`hnext`) and a contribution of at least `ε` at time `s` (`hs`). The floor decays geometrically in the time since that contribution; no uniform floor over unbounded gaps is claimed — `no_uniform_floor` shows none exists in the two-household example.

## Witness and NEGATIVE

`gap_floor_witness`: two households, constant shares `![1/2, 1/2]`, returns and contributions all `1`, `gmin = ε = 1`, `D = 4`; `gap_floor` applied by name. `gap_floor_hs_drop_NEGATIVE`: same shares, returns, contributions and bounds with threshold `ε = 3`; every other hypothesis retained, `hs` dropped (`e 0 0 = 1 < 3`), and the floor fails at `i = 0` (`3/4 ≤ 1/2` is false).
