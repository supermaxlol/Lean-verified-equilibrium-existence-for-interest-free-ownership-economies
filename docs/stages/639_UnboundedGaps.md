# Stage 639 — UnboundedGaps

Status: PROVED

File: [`formal/UnboundedGaps.lean`](../../formal/UnboundedGaps.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 10 linter warnings, not errors).

**Claim.** (i) `gap_floor`: any returns in [g_min, ·], any contributions, every path: after a contribution ≥ ε at time s, the share at s+1+i is ≥ (ε/D)(g_min/D)^i. Never wiped out; each contribution restores ≥ ε/D.
(ii) Sharpness: two households, g = 1, the other contributes 1 each period. An idle period halves the intermittent share (`halve`), G idle periods leave ≤ 2^(−G) (`gap_decay`), and unbounded idle stretches push the share below every δ > 0 (`no_uniform_floor`), while each contribution of ε restores ≥ ε/(2+ε) (`restore`).
**Result.** With 610: a uniform floor needs bounded gaps; with unbounded gaps the exact floor is the gap-dependent one in (i). Unbounded-gap item CLOSED.
