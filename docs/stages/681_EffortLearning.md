# Stage 681 — EffortLearning

Status: PARTIAL

File: [`formal/EffortLearning.lean`](../../formal/EffortLearning.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

Managers' contract value `m_j` becomes a state variable, learned from realised unit payoffs:
`m' = (1 − λ) m + λ R_s`, with `0 ≤ λ < 1`. The setup is `P X m`, and one period is stage 680's.

- `mpath_exists_unique`: there is exactly one path of (savings, holdings, contract values), and contract values stay positive.
- `learn_bounded`: if payoffs stay in `[lo, hi]`, so does `m`.
- `learn_geometric`: if payoffs do not vary by state, `m_t − r = (1 − λ)^t (m_0 − r)`.

OPEN: a within-period fixed point where `m` equals an equilibrium valuation. Convergence under random payoffs is argued on paper only.
