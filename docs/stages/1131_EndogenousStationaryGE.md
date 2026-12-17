# Stage 1131: EndogenousStationaryGE (the stationary ownership equilibrium with chosen saving)

File: [`formal/EndogenousStationaryGE.lean`](../../formal/EndogenousStationaryGE.lean) (9 audited declarations; imports `JointHouseholdSaving`, `LabourConverge`, `OwnerWeights`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Log utility, one discount factor and full depreciation. Household optimality is a gain bound. Distribution freedom is a construction fact. Unequal patience nonexistence is not proved here.

**Results.**

* Setting as in Stage 1130: output `A K^α` with one unit of labour, households with labour and capital, log utility, one discount `β`, full depreciation, and the saving that households choose.
* `stationary_iff`: positive capital is stationary exactly at `Ks = (α β A)^(1/(1 - α))`.
* `converges`, `holding_converges`: from any positive start, capital converges to `Ks`, and each household's capital converges to `k_i / K_0 · Ks`.
* `stationary_return`: at `Ks` the gross return is `1/β`; the wage is the marginal product of labour there.
* `stationary_equilibrium`: starting at `Ks`, capital, prices, each household's capital and consumption (`ℓ_i w* + (1 - β)/β · k_i`) stay constant, every household is optimal and goods clear.
* `matches_capstone`: the households' saving share `α β` is `sstar α β 1` of Stages 974-978, and `Ks` is the Solow state `ks A α (sstar α β 1) 1` and `kstar_d α A β 1`. The share the capstone family took as given is the one households choose.
* `distribution_free` (NEGATIVE): any division of `Ks` among households is a stationary equilibrium with the same aggregates. The economy pins capital, prices and output, not who owns what. Unequal patience nonexistence is not proved in this stage.
* `distribution_free_equal_patience_share_step` (composition with Stage 1122, share level only): for an interior division with shares `x i = k0 i / Ks`, every household's capital stays at `k0 i`, the Stage 1122 share step `stepK γ 1 (fun _ => β) x` fixes `x` at the common discount factor, and for any positive patience profile `β'` that share step fixes this same `x` exactly when all `β'` agree, by Stage 1122 `interior_stationary_iff` applied at this `x`. Equal patience is the exact boundary of division freedom in the share-step model. The models differ outside the shares: Stage 1122 owners live on returns with every unit sold, while households here also earn wages, so this does not prove unequal patience nonexistence in this economy.
* `stationary_equilibrium_witness`: a concrete instance. It takes `A = 2`, `α = β = 1/2` and two households with labour `1/2` each. Then `Ks = 1/4`. One division gives each household `Ks/2`. The other gives all of `Ks` to household `0`. The divisions differ. Both satisfy every hypothesis. Both are stationary equilibria, with the same total capital at every date.

**Built on.** Stage 1130 (`JointHouseholdSaving`), Stage 1129 (`WorkerCapital`), Stage 976 (`LabourTransition.ks`), Stages 974-978 (`LabourConverge.sstar`, `ks_sstar`), Stage 1022 (`DepreciationGolden.kstar_d`), Stage 966 (`FactorPrices`), Stage 1122 (`OwnerWeights.interior_stationary_iff`, applied at the stationary division shares; share level only, as stated in the composition result). Stage 1122 `patient_grows` is not used and no unequal patience conclusion for this economy is drawn from it.


## Not claimed

Partial depreciation. Different discount factors. Labour choice. Shocks (Stage 1132). A direct import of Stage 1028's capstone theorem (the link is through its family's definitions).
