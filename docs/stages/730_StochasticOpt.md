# Stage 730 — StochasticOpt

Status: PARTIAL

File: [`formal/StochasticOpt.lean`](../../formal/StochasticOpt.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 2 linter warnings, not errors).

Extends 726 to random transitions with finitely many shocks. The values are continuous (`V_cont`), no policy beats
V (`policy_le`), and the greedy policy attains V (`policy_attains`).

## OPEN
- Infinite horizon.
- Log rewards without truncation.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 735, 736, 739, 740, 744, 746: infinite horizon; log without truncation.
- Nothing in this note stays OPEN.

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note previously said PROVED; mismatch flagged, no label upgrade).
`policy_attains_witness` applies `policy_attains` and `policy_le` by name to the one-shock (`Fin 1`, weight `1`) model with state/action `ℝ`, action set `Icc 0 1`, reward equal to the action, unchanged state and terminal value `0`: a feasible policy attains `V` at every horizon/state, and the constant policy `1` shows `1 ≤ V 1 0`.
`policy_attains_without_compact_NEGATIVE` drops the named hypothesis `hA : IsCompact A` with action set `Ico 0 1` in the same model (nonempty, continuity retained); `V 1 0 = sSup (Ico 0 1) = 1` but every feasible policy earns its first action `< 1` in one period, so none attains `V`.
Added this round; no CI compile or axiom-audit output for these new declarations is in evidence yet (the qualified `#print axioms` audits for both are in the file, their output is not yet in evidence).
