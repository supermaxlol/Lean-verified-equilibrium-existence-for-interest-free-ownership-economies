# Stage 1006: LabourEquilibrium (labour market equilibrium within a period)

File: [`formal/LabourEquilibrium.lean`](../../formal/LabourEquilibrium.lean) (7 audited declarations; imports Mathlib, `LabourAggregate`, `FactorPrices`). Not compiled in this backfill round; no CI verdict in evidence. Label: **PROVED** for the claims above.

Capital `K > 0` is given, and so are the non-labour incomes `m i ≥ 0` of the household types of
Stage 1004. Firms pay the wage of Stage 1005, `wage(L) = (1 - α) A K^α L^(-α)`. Labour clears when
the labour firms use equals the labour households supply at that wage:

  `L = Lsup (wage L)`.

* `wage_continuousOn`: the wage is continuous in `L` on `(0, ∞)`.
* `Lsup_ge_wage_only`: a type with no non-labour income supplies `μ_i / (1 + φ_i)` at every wage.
  So aggregate supply is at least that much.
* `exists_equilibrium`: if some type has `m i = 0` and `μ i > 0`, a clearing `L` exists, with
  `μ_i / (1 + φ_i) ≤ L ≤ Σ μ_j`.
* `equilibrium_unique`: two positive clearing levels of labour are equal.
* `exists_unique_equilibrium`: so there is exactly one positive clearing `L`.

The existence proof uses the intermediate value theorem on `h(L) = Lsup (wage L) - L` over
`[μ_i / (1 + φ_i), Σ μ_j]`. Uniqueness holds because more labour lowers the wage, a lower wage
never raises supply, and so `h` is strictly decreasing.

## Not claimed

Existence when every type has positive non-labour income. Then supply is zero at low wages, so the lower bound used here fails. That case needs a separate lower bound for supply at high wages, that is near `L = 0`. Also not claimed: that incomes `m i` or capital `K` are set in the same equilibrium, or anything about the path of `K` over time.

## Backfill audit

Witness: `exists_unique_equilibrium_witness` applies
`exists_unique_equilibrium` by name with one type (`Fin 1`) of mass
`1`, non-labour income `0`, leisure weight `1`, at `A = 2`,
`α = 1 / 2`, `K = 1`, so exactly one positive labour level clears.
NEGATIVE: `exists_unique_equilibrium_NEGATIVE` drops the single named
hypothesis `hμ0` (positive mass for the wage-only type) in the same
model; with mass `0`, aggregate supply is `0` at every wage and no
positive labour level clears (`hμ`, `hm`, `hφ`, `hα`, `hα1`, `hA`,
`hK`, `hm0` still hold). Label: the formal header carries no explicit
status label, so the note label PROVED is retained and flagged as
unmatched in the header, not upgraded. Not compiled in this backfill
round; no CI verdict in evidence.
