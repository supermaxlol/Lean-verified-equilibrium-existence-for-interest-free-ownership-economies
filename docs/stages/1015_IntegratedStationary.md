# Stage 1015: IntegratedStationary (the integrated stationary equilibrium)

Status: PARTIAL (supplied inputs; see scope below).

File: [`formal/IntegratedStationary.lean`](../../formal/IntegratedStationary.lean) (18 audited declarations; imports Mathlib, `IntegratedFinite`, `LabourConverge`, `ManySaverStable`, `RamseyStationary`). Result: **PARTIAL** (see label mismatch flagged below). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Setting of Stage 1014: household types with masses `μ`, leisure weights `φ`, given non-labour
incomes `m` in the hours decision (one wage-only type `i0`), saving fractions `κ > 0`, a constant
aggregate saving share `s > 0`, depreciation `0 < δ < 1`, and a fraction `0 ≤ λ < 1` of new
units sold pro rata.

**Definition** (`IsStationary`). Numbers `K, L, w, r, γ`, hours `ℓ_i` and shares `x_i` such that
hours meet the hours condition, labour clears, prices are marginal products, capital is
replaced exactly (`K = s Y + (1 - δ) K`), `γ` finances the replacement investment at the unit
price, and the shares are a fixed point of the many-saver map, `stepK γ λ κ x = x`.

* `invest_stationary`, `gamma_star`: at a stationary state investment is `δ K = s Y`, and the
  issuance rate is `γ* = δ / (1 - δ)`, whatever `K`, `s`, `κ` or the labour market.
* `constant_finiteEq`: a stationary state, repeated at every date, is a Stage 1014 equilibrium
  over every horizon. `path_constant`: Stage 1014's constructed path started at a stationary
  state stays there.
* `exists_unique`: a stationary state exists and is unique. Its capital is the unique positive
  rest point `K_f` of Stage 1009's transition (`LabourConverge.exists_fixed`, `fixed_unique`),
  its labour is `Leq K_f`, and its shares are the unique stationary split of the many-saver map
  at `γ*` (Stage 985, `ManySaverInvariant.exists_unique_fixed`).
* `ratio_ks`: capital per unit of labour is `k_s = (s A / δ)^(1/(1-α))` (Stage 1008).

**Agreement with the earlier stationary results.**

* `sstar_intensity`: with `s = s* = α β δ / (1 - β (1 - δ))` the stationary intensity is the
  patient Ramsey intensity `K*_δ` (Stages 937, 981), and the gross return on ownership
  `1 - δ + r` equals `1/β`. No interest rate appears: the return is the rent on capital.
* `ramsey_consistent`: at that intensity the constant path meets the Ramsey Euler equation and
  stationary consumption is positive (Stage 981's `stay_euler`, `cstar_pos`), in per-worker
  units.
* `holder_coincide`: in the holder economy of Stages 974-978 (interior case), with
  `s = s*`, the integrated stationary capital and labour are exactly Stage 1009's `K*` and `L*`.
* `shares_manySaver`: the stationary shares are the stationary split of the many-saver map at
  `γ*`, so every result of Stages 961-973 and 985 about that split applies.

Status: **PARTIAL** (relabelled from PROVED) for the claims above (stationary states of the economy of Stage 1014, with
the constant saving share and given `κ_i` and `m_i`).

**Label mismatch flagged:** the formal header says **PROVED**; this note retains **PARTIAL**
(supplied inputs `s`, `κ_i`, `m_i`) and is not upgraded.

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence).

* `witness_exists_unique`: `exists_unique` applied by name at one household type
  (`μ = 1`, `m = 0`, `φ = 1`, `κ = 1`), `A = 1`, `α = s = δ = lam = 1 / 2`.
* `exists_unique_NEGATIVE_dropping_hs`: same model with saving share `s = 0`, dropping the
  named hypothesis `hs` (`0 < s`); stationarity would give `K = K / 2` with `K > 0`, so no
  stationary equilibrium exists.

## Not claimed

That `s*` is chosen by households (it is the share that reproduces the
patient Euler condition, not a derived saving rule). That the hours decision uses dividend
income. The case `λ = 1` (then every split with `saveStep κ x = x` is stationary; see Stage
1016's failure cases).
