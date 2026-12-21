# Stage 724 — EqFloors

Status: PARTIAL

File: [`formal/EqFloors.lean`](../../formal/EqFloors.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 3 linter warnings, not errors).

Closes B3 part 2 (floors from primitives). With uniform bounds on savings, beliefs, payoffs, costs, slopes and
capacities, and every state covered by some payoff ≥ r0 (automatic with 698's storage asset):
- `holding_le`, `W_le`: holdings ≤ capacity, state wealth ≤ Rb·ΣK.
- `price_floor`: q_j ≥ Smin·πmin·r0/(Rb·ΣK).
- `spend_sum`, `price_ceiling`: q_j ≤ max(max(2cm,1), max(2Sb/θ0, Sb/K0)).
- `wealth_floor`: W_s ≥ Smin·πmin·r0/Qm.

Every equilibrium lies in a compact box, with 722's floors at ε = min(price floor, wealth floor).
722 + 724 + 651 `cont_of_unique` therefore give continuity of unique equilibria. That final wiring is on paper only.

## OPEN
- The wiring theorem in Lean (parameter space T, 722's set with ε, box compactness).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 729: wiring theorem in Lean.
- Nothing in this note stays OPEN.

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note previously said PROVED; mismatch flagged, no label upgrade).
`price_floor_witness` exhibits the all-ones period equilibrium on `Fin 1` (all primitives `1`, costs `c = 0`) and applies `price_floor` by name with `Rb = Smin = πmin = r0 = 1`, giving floor `1 ≤ q`.
`price_floor_without_hpay_NEGATIVE` drops the named hypothesis `hpay` by taking `r0 = 2` in the same equilibrium (every payoff is `1 < 2`, all other bounds retained); the claimed floor `2 ≤ q = 1` fails.
Added this round and not yet compiled; the qualified `#print axioms` audits for both new declarations are in the file but their output is not yet in evidence.
