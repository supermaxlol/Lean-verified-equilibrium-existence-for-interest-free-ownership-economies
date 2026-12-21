# Stage 842 — GrossSubstitutes (uniqueness and convergence of equilibrium prices)

Status: PARTIAL (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no stronger claim, and no label is upgraded).

File: [`formal/GrossSubstitutes.lean`](../../formal/GrossSubstitutes.lean) (8 audited declarations). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations, but their audit output is not in evidence.

## Why this stage

Stages 233 and 353 show that equilibrium need be neither unique nor stable in general. This stage proves both under
stated conditions on excess demand `z`.

## Proved

- **`unique_of_grossSub`**: with strict gross substitutes and homogeneity of degree zero, any two strictly positive
  equilibrium price vectors are proportional. The normalised equilibrium is unique.
- **`dist_le`, `convergence`, `bounded`, `limit_equilibrium`**: these concern the discrete price adjustment
  `p(t+1) = p t + h z(p t)`. Assume Walras' law, and `p*·z(p t) ≥ m Σ z(p t)²` with `0 < h ≤ m`. Then the distance
  to `p*` never rises and `Σ z(p t)² → 0`. The path is bounded, and every limit point is an equilibrium when `z` is
  continuous.

## Supplied, not claimed

- The conditions on `z` are supplied; they are not derived from preferences.
- It is not shown that the path converges to a single point.

## Witness and NEGATIVE (backfill)

The formal file carried no witness/NEGATIVE pair and there is no separate `Witness842` module, so an in-file pair was added. `unique_of_grossSub_witness` applies `unique_of_grossSub` by name on two goods with `z p k = (p false + p true) / (2 * p k) - 1`, discharging `hgs` and `hh`; the constant price vectors `1` and `2` are both equilibria and are concluded proportional. The label stays PARTIAL: the conditions on `z` are supplied, not derived. `unique_of_grossSub_NEGATIVE` takes identically zero excess demand on the same two goods, dropping the single named hypothesis `hgs` while `hh`, positivity and both equilibrium equations still hold; `p = (1, 1)` and `q = (1, 2)` are then equilibria that are not proportional, so the headline conclusion is false.
