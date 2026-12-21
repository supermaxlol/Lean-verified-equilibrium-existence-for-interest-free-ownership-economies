# Stage 620 — LetacAe

Status: PARTIAL (aligned to the `formal/LetacAe.lean` file header; this note previously said PROVED — label mismatch flagged)

File: [`formal/LetacAe.lean`](../../formal/LetacAe.lean). Axiom audits: 6 qualified `#print axioms` (`LetacAe.Zl_fixed`, `LetacAe.stationary`, `LetacAe.unique`, `LetacAe.converge`, `LetacAe.converge_witness`, `LetacAe.converge_merge_drop_NEGATIVE`); `evidence/axioms/LetacAe.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first four, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

An almost-sure Letac principle. Stage 618 required backward compositions to merge at a uniform geometric rate on
every path. Here they need only be Cauchy and merge on a measurable, shift-closed set of paths of full measure.

- `AeContracting T K Ω₀`: K closed, T maps K to itself and is continuous on it; Ω₀ is shift-closed; on Ω₀ the
  backward compositions are Cauchy and any two starts merge.
- `Zl`: the backward limit on Ω₀ (a fixed point elsewhere). `Zl_fixed`: Zl ω = T (ω 0) (Zl (shift ω)).
- `stationary`, `unique` (among laws on K), `converge` (forward chain converges in law from every start in K).

Limits (actual): everything is conditional on `AeContracting T K Ω₀` plus `MeasurableSet Ω₀`, full measure `∀ᵐ ω ∂μ∞, ω ∈ Ω₀`, joint measurability `Measurable (Ψ T)` and i.i.d. states of law `ν`. The `cauchy` and `merge` properties on `Ω₀` are assumed, not derived from primitive conditions on `T` in this stage; there is no merging rate. `unique` is uniqueness only among stationary laws carried by `K`; `converge` is from starts in `K`, tested against bounded continuous nonnegative functions, with no rate.

## Witness and NEGATIVE

`converge_witness`: the stage 618 model with `Ω₀ = Set.univ` — one state (`Fin 1`, Dirac law), `Y = ℝ`, `K = Set.Icc 0 1`, halving map `LetacGeneral.witnessMap` (`witnessMap_aeContracting`); `converge` applied by name from start `1`, reference start `0`. `converge_merge_drop_NEGATIVE`: same `K`, `Ω₀`, law and starts, but identity map `LetacGeneral.negativeMap`; `closed`, `maps`, `cont`, `shiftΩ`, `cauchy`, measurability/full measure of `Ω₀`, joint measurability and start memberships retained, the `merge` field dropped (starts `0`, `1` stay at distance `1`), and convergence in law fails for `LetacGeneral.witnessF` (integral stays `1`, backward-limit law gives `0`).
