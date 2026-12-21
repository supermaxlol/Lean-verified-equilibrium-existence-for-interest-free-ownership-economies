# Stage 722 — KellyClosed

Status: PARTIAL

File: [`formal/KellyClosed.lean`](../../formal/KellyClosed.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 14 linter warnings, not errors).

B3 part 1: closed graph of the period equilibrium once prices and wealth are floored.

## Results
1. `foc_iff`: given `u ≥ 0` and `resv ≤ q`, `0 < u j → resv j = q j` ⇔ `u j (q j − resv j) = 0`.
2. `resvE_eq`: with state wealth ≥ ε, `resv` equals `resvE` (divides by `max(W, ε)`, continuous everywhere).
3. `kelly_closed`: payoffs/beliefs/savings continuous in τ ⇒ `{(τ, q, u) : Kelly, q ≥ ε, W ≥ ε}` is closed.
4. `seleq_closed`: the same for the full period equilibrium `SelEq` (all households Kelly, markets clear).

## Not claimed / OPEN
- Uniform positive floors on equilibrium prices and state wealth for 507 setups (516's interior bound, on paper),
  and a compact range of equilibrium outcomes, in Lean. With these, 651 `cont_of_unique` applies with no extra
  hypotheses.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 724, 729: floors from primitives; continuity wiring.
- Nothing in this note stays OPEN.

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note previously said PROVED; mismatch flagged, no label upgrade).
`kelly_closed_witness` applies `kelly_closed` by name at `T = ℝ`, one state and one project (`Fin 1`), floor `ε = 1 / 2`, beliefs `πf = 1`, payoff `Rf τ = τ`, savings `Sf = 1`.
`kelly_closed_without_pos_floor_NEGATIVE` drops the named hypothesis `hε : 0 < ε` (taking `ε = 0`) with the same continuous data retained: the points `(1 / (n + 1), q = 1, u = 1)` are Kelly with state wealth `1 / (n + 1)`, but the limit `(0, 1, 1)` has wealth `0` and fails Kelly's `wpos` field, so the `ε = 0` set is not closed.
Added this round and not yet compiled; the qualified `#print axioms` audits for both new declarations are in the file but their output is not yet in evidence.
