# Stage 726 — FiniteHorizonOpt

Status: PARTIAL

File: [`formal/FiniteHorizonOpt.lean`](../../formal/FiniteHorizonOpt.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

Covers 708's open item (existence of optimal policies in size-reactive environments). Setup: deterministic
transitions, a fixed compact action set, continuous reward, transition and terminal value. Then:
- `V_cont`: the backward-induction values are continuous.
- `plan_le`: no feasible plan beats V.
- `plan_attains`: some plan attains V, so an optimal plan exists.

## Not claimed / OPEN
- Log rewards need the consumption rate truncated to [δ,1−δ], which is assumed here. Proving the optimum is interior is not done.
- Stochastic transitions and the infinite horizon are not covered.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 735, 736, 739, 740, 744: log without truncation; infinite horizon; stochastic.
- Nothing in this note stays OPEN.

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note previously said PROVED; mismatch flagged, no label upgrade).
`plan_attains_witness` applies `plan_attains` and `plan_le` by name to the one-period model with state/action `ℝ`, action set `Icc 0 1`, reward equal to the action, unchanged state and terminal value `0`: a feasible plan attains `V 1 0`, and the constant plan `1` shows `1 ≤ V 1 0`.
`plan_attains_without_compact_NEGATIVE` drops the named hypothesis `hA : IsCompact A` with action set `Ico 0 1` in the same model (nonempty, continuity retained); `V 1 0 = sSup (Ico 0 1) = 1` but every feasible plan earns its first action `< 1`, so none attains `V`.
Added this round; no CI compile or axiom-audit output for these new declarations is in evidence yet (the qualified `#print axioms` audits for both are in the file, their output is not yet in evidence).
