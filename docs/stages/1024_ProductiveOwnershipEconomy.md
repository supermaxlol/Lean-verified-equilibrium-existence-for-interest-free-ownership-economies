# Stage 1024: ProductiveOwnershipEconomy (the canonical productive-ownership economy)

File: [`formal/ProductiveOwnershipEconomy.lean`](../../formal/ProductiveOwnershipEconomy.lean) (25 audited declarations; imports Mathlib, `BalancedGrowthPath`, `DerivedOutput`). Status: **PROVED** (definitions and projections), aligned to the formal header — flagging a mismatch: this note previously said PARTIAL while the formal header said PROVED; the label now follows the header and is not upgraded beyond it. This batch's witness/NEGATIVE additions are not compiled and no CI verdict is in evidence here.

Stages 984-1023 state their results with long lists of primitives and hypotheses. This stage
bundles them into one object, so that every earlier theorem applies to one economy.

**The object** (`ProductiveOwnershipEconomy I`). A finite set `I` of household types, and

* for each type `i`: mass `μ_i`, leisure weight `φ_i`, non-labour income `m_i` used in the hours
  decision, saving fraction `κ_i`; a designated type `i0` that lives on wages alone;
* technology: total factor productivity `A` and capital share `α`, output `A K^α L^(1-α)`;
* depreciation `δ`, aggregate saving share `s`, the fraction `λ` of new units sold for money
  (the fraction `1 - λ` is granted equally), and the growth rate `g` of labour-augmenting
  technology;
* the start: capital `K0` and the ownership split `x0`.

**Standing hypotheses** (`Valid`). Stage 1006's `LabourCorners.Hyp` (`μ ≥ 0`, `m ≥ 0`, `φ > 0`,
`0 < α < 1`, `A > 0`, `m_{i0} = 0`, `μ_{i0} > 0`), `κ > 0`, `0 < δ < 1`, `0 < s < 1`,
`0 ≤ λ ≤ 1`, `1 + g > 0`, `δ + g > 0`, `K0 > 0`, and `x0` on the simplex. The condition
`λ < 1`, which convergence and the ownership floor need, is a separate hypothesis wherever it
is used, because `λ = 1` is the only transfer-free case (Stage 1013) and is kept inside the
valid economies.

**Names for the earlier objects.** `Equilibrium` is Stage 1021's `InfEq`, `Finite T` is Stage
1014's `FiniteEq`, `Stationary` is Stage 1015's `IsStationary`, `GrowthEquilibrium` is Stage
1022's `GrowthEq`, `DetrendedStationary` is `IsStationary` of the detrended economy. The
constructed path of Stage 1014 is `capital`, `labour`, `wagePath`, `rentPath`, `issuePath`,
`hoursPath`, `sharesPath`. `derivedOutput K` is Stage 1018's `Yd`.

**Interface theorems.** Each projects `Valid` to the hypotheses of one earlier module.

* `Valid.hyp`: Stage 1006's `LabourCorners.Hyp` (used by Stages 1006-1023). `Valid.nonempty`:
  there is at least one household type.
* `Valid.labour_start`: `Hyp` and `K0 > 0`, the inputs of Stages 1007-1009 and 1018.
* `Valid.manySaver`, `Valid.gamma_star_pos`: the hypotheses of the many-saver results of Stages
  984-994 (`γ > 0`, `0 ≤ λ ≤ 1`, `κ > 0`, start on the simplex), at the stationary issuance rate
  `γ* = δ / (1 - δ)`. `Valid.manySaver_fixed`: Stage 961's unique stationary split at `γ*`.
* `Valid.ramsey_tech`, `Valid.sstar_mem`: the technology hypotheses of the Ramsey Stages
  995-1002 (`0 < α < 1`, `A > 0`, `0 < δ ≤ 1`), and `0 < s* < 1` for every `β ∈ (0, 1)`.
* `Valid.finite`, `Valid.finite_exists_unique`: Stage 1014's `path_eq` and `exists_unique`.
* `Valid.stationary_exists_unique`: Stage 1015's `exists_unique` (needs `λ < 1`).
* `Valid.equilibrium`, `Valid.exists_unique`, `Valid.unique`: Stage 1021's `path_infEq`,
  `exists_unique`, `unique`.
* `Valid.growth`: the hypotheses of Stage 1022 (`s' > 0`, `0 < δ' < 1`).
  `Valid.growth_path`, `Valid.growth_unique`: Stage 1022's `growth_path`, `growth_unique`.
* `Valid.capital_pos`, `Valid.labour_spec`, `Valid.issue_pos`, `Valid.wage_pos`: positivity of
  the constructed path (Stage 1014).
* `Valid.derived_pos`: derived output is positive at positive capital (Stage 1018).

* `canonicalWitness`, `canonicalWitness_valid`: one concrete one-type economy
  (`A = 2`, `α = 1/2`, `δ = 1/4`, `s = 1/2`, `λ = 1/2`, `g = 1/4`, `K0 = 1`) is `Valid`.
* `exists_unique_witness`: `Valid.exists_unique` applied by name to that economy.
* `exists_unique_NEGATIVE_hK0`: the same economy with `K0 = 0` meets every other `Valid`
  field, but no equilibrium starts there, so `hK0` cannot be dropped.

Status: **PROVED** (definitions and projections, per the formal header; mismatch with this
note's previous PARTIAL label flagged above). Nothing new about the economy is proved here.
The level of `κ_i` is OPEN: the fractions are given, not pinned by household choice.

## Not claimed

That the primitives are derived from anything: `κ_i`, `m_i` and `s` are
given numbers. `Valid` does not make saving optimal and does not put dividend income into the
hours decision.

## Batch H audit

Hollow test: this stage bundles primitives and projects hypotheses to
earlier modules. (Batch H relabelled it PARTIAL as a bundle in this note;
the formal header says PROVED for the definitions and projections, and the
note label now follows the header, mismatch flagged at the top.)
Witness: `canonicalWitness` is a concrete valid economy and
`exists_unique_witness` applies `Valid.exists_unique` to it by name.
NEGATIVE: `exists_unique_NEGATIVE_hK0` drops `hK0` in the same economy;
the other boundary failures are in Stages 1016, 1023 and 1027.
Composition: the projection theorems apply earlier results to the bundled
object. The saving share, incomes and `κ_i` levels remain given. Kappa
level determination is OPEN.
