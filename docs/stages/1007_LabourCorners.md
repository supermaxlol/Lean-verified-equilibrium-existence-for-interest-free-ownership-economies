# Stage 1007: LabourCorners (who works at the equilibrium wage, and how the equilibrium moves with capital)

File: [`formal/LabourCorners.lean`](../../formal/LabourCorners.lean) (22 audited declarations; imports Mathlib, `LabourEquilibrium`). Status: **compiled locally** (`lake build` against the full `import Mathlib`: 0 errors, 0 warnings, standard axioms only, no sorryAx). Not yet checked by the repository CI.

Result: **PROVED** (in the setting of Stage 1006, where the incomes `m i` are given numbers).

Setting of Stage 1006: household types `i` with mass `μ i ≥ 0`, leisure weight `φ i > 0` and
non-labour income `m i ≥ 0`, output `A K^α L^(1-α)`, and one type `i0` with `m i0 = 0` and
`μ i0 > 0`. The assumptions are bundled as `Hyp`.

**Uniqueness is not proved again.** Stage 1006 already shows that for each `K > 0` exactly one
`L > 0` clears the labour market (`LabourEquilibrium.equilibrium_unique`,
`exists_unique_equilibrium`). This stage names that level `Leq K` (`Leq_spec`), uses 1006's
uniqueness to show any positive clearing level equals it (`Leq_eq`), and writes
`weq K = wage(K, Leq K)` for the clearing wage. `Leq_bounds`:
`μ_{i0}/(1+φ_{i0}) ≤ Leq K ≤ Σ μ_i`.

**Corners.**

* `works_iff`: type `i` works positive hours at the equilibrium exactly when `φ_i m_i < weq K`.
* `idle_iff`: type `i` works zero hours exactly when `weq K ≤ φ_i m_i`.
* `interior_iff`: the equilibrium is interior (every type works) exactly when
  `φ_i m_i < weq K` for every `i`.
* `wage_only_works`: a type with `m_i = 0` always works.
* `Leq_formula`: `Leq K = Σ_{i : φ_i m_i < weq K} μ_i ℓ*_i(weq K)`. Only working types count, each
  at its interior hours.

**How the equilibrium moves with `K`** (incomes held fixed).

* `Leq_mono`: more capital never lowers equilibrium labour.
* `weq_strictMono`: more capital strictly raises the equilibrium wage.
* `works_mono`: a type that works at `K` works at every larger `K`, so the set of idle types
  shrinks as capital grows.
* `ratio_strictMono`: capital per unit of labour `K / Leq K` rises strictly with `K`
  (`wage_ratio`: the wage depends on `K, L` only through `K / L`).
* `Leq_continuousOn`, `weq_continuousOn`: both are continuous on `(0, ∞)`. The proof only needs
  `L ↦ Lsup(wage(K, L)) - L` to be strictly decreasing and continuous in `K` for fixed `L`.

## Not claimed

Incomes that depend on `K` or `L` (for example a capital holder paid `(rent - δ) K`); then the comparative statics need not hold. Existence when no type has zero income (open in Stage 1006 too).
