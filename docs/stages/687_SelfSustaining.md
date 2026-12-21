# Stage 687 — SelfSustaining

Status: PARTIAL

File: [`formal/SelfSustaining.lean`](../../formal/SelfSustaining.lean). Axiom audits: 6 qualified `#print axioms` (`SelfSustaining.savings_floor`, `SelfSustaining.savings_ceiling`, `SelfSustaining.capacity_floor`, `SelfSustaining.floor_needed`, `SelfSustaining.floor_rec_witness`, `SelfSustaining.floor_rec_hx_drop_NEGATIVE`); `evidence/axioms/SelfSustaining.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 4, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

- `savings_floor`: if saving propensities are at least `a` and income is at least `α + g·ΣS` with `ag < 1`, then total savings stay at least `min(ΣS_0, aα/(1−ag))`. This is positive when `α > 0`.
- `savings_ceiling`: if propensities are at most `b`, income is at most `M + G·ΣS` and `bG < 1`, then total savings stay at most `max(ΣS_0, bM/(1−bG))`.
- `capacity_floor`: if equilibrium investment in `j` is at least `ι` and `0 < d ≤ 1`, then capacity stays at least `min(X_0, (1−d)ι/d)`.
- `floor_needed`: without the income floor, savings `(ag)^t x_0` satisfy the recursion and die out.

OPEN: deriving the income and investment floors from the 507 primitives. A positive surplus share with positive surplus is the candidate.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 709, 724: income and investment floors from primitives.
- Nothing in this note stays OPEN.

Limits (actual): the witness/NEGATIVE are for the recursion headline `floor_rec` (i), which assumes `hρ0 : 0 ≤ ρ`, `hρ1 : ρ < 1` and the recursion `hx : ∀ t, α + ρ * x t ≤ x (t + 1)`. The path theorems are not instantiated in this round: `savings_floor`/`savings_ceiling` assume the income floor/ceiling `hInc`, propensity bounds `hγ` and `a * g < 1` / `b * G < 1` along a supplied `PStep` path; `capacity_floor` assumes the investment floor `hInv` and `0 < d j ≤ 1`. Deriving those floors from primitives is stage 688's work, not this file's. The file header label is PARTIAL and this note already agreed.

## Witness and NEGATIVE

`floor_rec_witness`: constant sequence `x = fun _ => 2`, `α = 1`, `ρ = 1 / 2`, `t = 1`, floor `min 2 (1 / (1 - 1 / 2)) = 2` attained; `floor_rec` applied by name. `floor_rec_hx_drop_NEGATIVE`: same `α`, `ρ` with `x t = 2 / (t + 1)`; `hρ0`, `hρ1` retained, `hx` dropped (fails at `t = 0`), and the conclusion fails at `t = 1` (`2 > 1 = x 1`).
