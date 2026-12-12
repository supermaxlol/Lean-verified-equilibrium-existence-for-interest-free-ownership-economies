# Stage 1022: BalancedGrowthPath (balanced growth; endogenous growth open)

File: [`formal/BalancedGrowthPath.lean`](../../formal/BalancedGrowthPath.lean) (28 audited declarations; imports Mathlib, `InfiniteEquilibrium`). Status: **compiled locally** (`lake build BalancedGrowthPath`: 0 errors, 0 warnings, standard axioms only, no sorryAx).

Setting of Stage 1021 plus **exogenous labour-augmenting technology** `E_t = (1 + g)^t`
(`tech g t`), `1 + g > 0`: output `A K_t^α (E_t L_t)^(1-α)`, hour wage
`w_t = E_t · wage(K_t, E_t L_t)`, rent `rent(K_t, E_t L_t)`, and incomes in the hours decision
`E_t m_i` (they grow with technology). `GrowthEq` is Stage 1021's `InfEq` with these changes.

**Detrending.** With `k_t = K_t / E_t`, `ŵ_t = w_t / E_t`:

* `output_scale`, `output_eff`, `wage_eff`, `rent_eff`: output homogeneous of degree one,
  prices of degree zero (reuses Stage 1005's `homogeneous`).
* `intra_scale`, `hours_iff`: the hours condition is unchanged when wage and income scale
  together.
* `accum_iff`, `issue_detrend`: detrended capital follows Stage 1014's law with
  `s' = s/(1+g)` (`sg`) and `δ' = (δ+g)/(1+g)` (`dg`); the issuance rate is unchanged.
* `detrend_iff`: a growth equilibrium is exactly a Stage 1021 equilibrium of the `(s', δ')`
  economy.

**Results** (need `0 < δ + g`, `δ < 1`, so `0 < δ' < 1`).

* `growth_path`, `growth_unique`: exactly one growth equilibrium per start,
  `K_t = E_t K'_t`, `w_t = E_t w'_t`, with `K'`, `w'` Stage 1014's path for `(s', δ')`.
* `gamma_growth`: the balanced issuance rate is `(δ + g)/(1 - δ)`: issues finance growth and
  replacement.
* `bgp_of_stationary`, `bgp_exists`: a balanced growth path exists; `K`, `w`, `Y` grow at rate
  `g`; `L`, `r`, `γ` and ownership shares are constant.
* `balanced`: the equilibrium started at `(k*, x*)` is that path.
* `converge_growth`: every growth equilibrium converges to it (`λ < 1`), and
  `K_{t+1}/K_t → 1 + g`.
* `saving_level_not_growth`: different saving shares give different detrended levels `k*/L*`,
  while the growth factor is `1 + g` for every `s`.
* `no_growth`: `g = 0` gives back the original economy.

BalancedGrowth (Stage 879) is a linear-technology result with no labour, prices or households; it
is not reused here.

Status: **PARTIAL.** Balanced growth with **exogenous** technical change (and growing `m_i`) is
**PROVED**: existence, uniqueness from a start, global convergence. **Endogenous** balanced growth,
as named in the roadmap, is **OPEN**, and **NEGATIVE** for this technology: with `α < 1` the
long-run growth rate is `g` whatever `s`, `κ` or `λ`. A growth rate set by saving needs
non-diminishing returns to accumulable factors (for example `α = 1`), which Stage 1006's `Hyp`
excludes.

## Not claimed

Population growth (not formalised); balanced growth with non-growing `m_i` (hours are then not
stationary); optimal saving on the growth path; any endogenous growth mechanism.
