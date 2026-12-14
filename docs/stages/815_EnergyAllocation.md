# Stage 815 — EnergyAllocation (allocating scarce energy between competing uses)

Status: PROVED

File: [`formal/EnergyAllocation.lean`](../../formal/EnergyAllocation.lean) (6 theorems; imports Mathlib only). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 6 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

**(a) The limiting input.** Useful computation is
`Q = min (H, E/e, C, N, Dm)`. Here `H` is hardware, `E/e` is energy divided by energy per unit (`e > 0`), `C` is
cooling, `N` is network capacity and `Dm` is demand.

**(b) Allocation.** Energy `E ≥ 0` is split among finitely many uses, such as AI compute, mining, export or domestic
supply. Use `i` returns `v i` per unit of energy, net of its other costs; for export this is the export price. Use `i`
can absorb at most `cap i ≥ 0` (its limiting input from (a)). An allocation `x` is feasible when `0 ≤ x i ≤ cap i` for
every use and `∑ x ≤ E`.

## Proved

- **`q_le`, `more_H_useless`, `more_energy_useless`.** `Q` is at most each input. When hardware, or energy, is not the
  limiting input, adding more of it leaves `Q` unchanged.
- **(i) `opt_exists`.** An optimal allocation exists.
- **(ii) `shadow_optimal`.** Suppose `x` is feasible and there is a price `λ ≥ 0` such that:
  - a use that receives energy returns at least `λ`;
  - a use with spare capacity returns at most `λ`;
  - if `λ > 0`, all the energy is used.

  Then `x` is optimal. `λ` is the opportunity cost of energy.
- **(iii) `exchange`.** Suppose use `i` gets energy while use `j` has spare capacity and returns more, `v j > v i`. Then
  moving energy from `i` to `j` raises the value. So at an optimum every use that gets energy returns at least as much as
  every use left with spare capacity.

## Not claimed

- Returns are linear in energy within each use.
- Time, storage and the grid's reliability needs are outside the model.
