# Stage 724 — EqFloors

Status: PROVED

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
