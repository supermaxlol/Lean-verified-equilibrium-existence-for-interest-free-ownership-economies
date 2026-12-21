# Stage 1178: CRRA compute households

Module: `formal/CRRAComputeHouseholds.lean`
Namespace: `CRRAComputeHouseholds`
Status: **PARTIAL**

Stage 1172 derived household compute demand under log utility, where
the expenditure share is the constant `θ` at every price. This stage
replaces log with CRRA curvature `σ > 0`, `σ ≠ 1`, over the
goods-plus-compute bundle
`U(g, c) = ((1 - θ) g^(1-σ) + θ c^(1-σ)) / (1 - σ)`, so the
elasticity of substitution is `1 / σ` and both the compute
expenditure share and the saving share respond to prices and returns
with signs determined by `σ` against one.

**Supplied:** curvature `σ`, preference weight `θ`, discount factor
`β`, compute price `p`, expenditure `e`, gross return `R`.
**Derived:** the intratemporal optimum and its expenditure share, the
Euler growth factor, and the sign of the saving and share responses.

## Results

- `share σ θ p = θ^(1/σ) p^(1-1/σ) /
  ((1-θ)^(1/σ) + θ^(1/σ) p^(1-1/σ))`: derived compute expenditure
  share; `goodsDemand`/`computeDemand` spend `(1 - share) e` and
  `share e` respectively.
- `crra_demand` (headline): the candidate bundle exhausts the budget,
  spends the share `share σ θ p` on compute, and is optimal among
  strictly positive bundles. Optimality is the tangent-line bound for
  the concave CRRA function (Stage 768
  `CRRAValueIteration.tangent`), the CRRA analogue of Stage 252's log
  comparison (`CobbDouglasDemand.term_le`), which does not apply at
  `σ ≠ 1`. Uniqueness is not claimed (strictness of the tangent bound
  is not proved).
- `log_recovers`: at `σ = 1` the share is `θ`, the demands are Stage
  1172's `goodsDemand`/`computeDemand`, and Stage 1172
  `demand_derived` applies with spending `θ e`. Constant share is
  exactly the log case.
- `euler_crra`: interior Euler condition `x^(-σ) = β R y^(-σ)` holds
  iff `y = (β R)^(1/σ) x`. Elasticity of intertemporal substitution
  `1 / σ`, replacing log's unit elasticity.
- `saving_elasticity_sign`: deterministic saving share
  `(β R^(1-σ))^(1/σ)` (Stage 1111 form `sstar = κ^(1/γ)` at a sure
  return) rises strictly in `R` when `σ < 1`, falls strictly when
  `σ > 1`, and is constant in `R` at `σ = 1`.
- `compute_share_price_response`: expenditure share falls strictly in
  the price when `σ < 1`, rises strictly when `σ > 1`, and is
  price-invariant at `σ = 1`. Design correction, recorded here: the
  design note stated the share falls when `σ > 1`; under standard
  CRRA with elasticity of substitution `1 / σ` the sign is the
  reverse: low substitutability means a price rise raises the share
  spent on compute. The theorem proves the correct sign.
- `precautionary_bridge` (cited boundary): under Stage 1111's
  hypotheses, return risk raises the saving rate when `σ > 1`
  (`CRRAPrecaution.precautionary`) and lowers it when `σ < 1`
  (`CRRAPrecaution.risk_lowers_saving`); the CRRA value function is
  concave and continuous (`RetentionLoopCRRA.value_concave_continuous`,
  Stage 1115). The stochastic economy is Wave 5, not claimed here.
- `log_not_generic` (NEGATIVE): for `σ ≠ 1` there is a price at which
  the optimal share differs from `θ`, so constant-share accounting in
  the Stage 1146/1172 form misstates the quantity demanded there.
  Share-based accounting is a log-utility theorem, not a household
  theorem.
- `crra_demand_witness`: headline applied by name at
  `σ = 2, θ = 1/2, p = 1, e = 1`.
- `crra_demand_negative_theta_one` (NEGATIVE): dropping
  `hθ1 : θ < 1` to `θ = 1` (other headline hypotheses retained) makes
  goods demand zero, so the headline's strict positivity fails.

## Built on

Stage 1111 (`CRRAPrecaution.sstar_eq`, `sstar_strictMono`,
`precautionary`, `risk_lowers_saving`, `saving_continuous_R`), Stage
1115 (`RetentionLoopCRRA.value_concave_continuous`), Stage 1172
(`HouseholdComputeDemand.demand_derived`, `demand_elasticity`,
`spending_not_quantity`), Stage 252 (`CobbDouglasDemand.term_le`,
`term_lt`), Stage 768 (`CRRAValueIteration.tangent`).

## Limits

Intratemporal demand, the Euler factor and the response signs are
derived for supplied prices, expenditure and returns. Saving dynamics
along a transition are Stage 1177, labour Stage 1179, stochastic
risk Wave 5. No equilibrium is claimed. `CobbDouglasDemand` is
imported per the design's import list; its log comparison is the
predecessor result, not used in proofs at `σ ≠ 1`.

## Verification

The witness/NEGATIVE pair above was added in a backfill round that
did not compile locally; CI is the verdict for it. No sorry/admit in
the additions. The module carries 9 qualified `#print axioms` lines
(7 pre-existing theorems plus the added pair); manifest and
axiom-log entries follow CI confirmation. Named arguments supplied
explicitly on citations with implicit parameters.
