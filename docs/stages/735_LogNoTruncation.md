# 735 LogNoTruncation (D4: 708 log rewards without truncation)

Status: PARTIAL

File: [`formal/LogNoTruncation.lean`](../../formal/LogNoTruncation.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 2 linter warnings, not errors).

Maximise the product of consumptions instead of the sum of logs. The product is continuous on the full compact
action set (zero at the boundary), so 726's `plan_attains` applies to an augmented system that carries the running
product as a state (`raug = 0`, `faug`, `gaug`). `log_optimal`: the maximiser exists; if any feasible plan has a
positive product, the maximiser's product is positive and its sum of logs is at least that of every feasible plan
with positive product (plans with a zero product have log value −∞). No truncation of the log is needed.
Nothing in D4 stays OPEN.

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note previously said PROVED; mismatch flagged, no label upgrade).
`log_optimal_witness` applies `log_optimal` by name to the one-period model with state/action `ℝ`, full action set `Icc 0 1`, consumption `max a 0`, terminal wealth `1`, unchanged state: an optimal feasible plan exists, maximises the product and is log-optimal, with product at least `1` and log sum at least `0` by comparison with the constant plan `1`.
`log_optimal_without_compact_NEGATIVE` drops the named hypothesis `hA : IsCompact A` in the same model with action set `Ico 0 1` (nonempty, continuity and nonnegativity retained); every feasible product is `p 0 < 1` and the constant plan `(p 0 + 1) / 2` does strictly better, so no feasible plan maximises the product.
Added this round; no CI compile or axiom-audit output for these new declarations is in evidence yet (the qualified `#print axioms` audits for both are in the file, their output is not yet in evidence).
