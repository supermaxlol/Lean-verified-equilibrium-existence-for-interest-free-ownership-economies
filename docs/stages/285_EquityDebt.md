# Stage 285 — Incomplete markets with only equity and debt

Status: PARTIAL

Lean 4.35 + Mathlib. 5 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

Setting: finite states, output `Y s > 0`. Only two assets trade: a share of output and a bond paying one in every state. A household endowed with share `e` chooses share `θ` and bond position `b` and consumes `θ * Y s + b`. Asset prices are those implied by ownership state prices `π s * m (Y s)`. Felicity has supergradient `m` with `m (e * y) = h e * m y` (the homothetic class, including all CRRA).

- `equity_debt_optimal`: keeping the endowed share and holding no bond is optimal among all affordable `(θ, b)` with positive consumption.
- `debt_zero_unique`: under the strict supergradient inequality, and if output differs between two states, this is the only optimum: `θ = e` and `b = 0`.
- `equity_debt_clears`: shares sum to one, consumption equals output, and no bond is outstanding.

Reading: even when a fixed claim is available, no household wants to issue or hold one in equilibrium under a common homothetic felicity and common beliefs. The fixed claim is redundant.

Limits: the prices are taken from the ownership equilibrium and shown consistent with the portfolio optimum; existence and uniqueness of equilibrium in the incomplete-market economy itself are not proved separately. With heterogeneous risk attitudes (stage 282) bond trade can be non-zero.

Four tests: `witness_debt_zero_unique` constructs log utility with
m y = 1 / y, probabilities 1/2, 1/2, output 2, 4, endowed share 1/2 and
portfolio θ = 1/2, b = 0, satisfying every hypothesis, then applies the
headline. `debt_zero_unique_NEGATIVE` drops the named hypothesis that output
differs between two states (constant output 2) in the same model: θ = 1,
b = -1 then gives the same consumption and is optimal, so uniqueness fails.
Composition with earlier stages remains OPEN: this module is Mathlib-only
and does not import stages 267 or 270. No statement changed.
