# Stage 1079: IntegratedNetwork (integrated network equilibrium)

File: [`formal/IntegratedNetwork.lean`](../../formal/IntegratedNetwork.lean) (12 audited declarations; imports Mathlib, `NetworkResilience`, `EnterpriseOwnership`, `BalancedGrowth`, `GrowingFundedEquilibrium`, `EnergyFundEquilibrium`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

**Results.**

* `network_equilibrium`: a productive network with productive `(1 + π) A` has exactly one gross output for each demand and non-negative ownership prices.
* `income_identity`: the value of final demand is owners' residual `π ∑ (p A) j x j` plus wages `w ∑ l j x j`. No interest is paid to anyone.
* `owners_get_residual`: owners receive `1 + π` times what they advance.

**Built on.** Stages 1070, 1075 (`no_double_count_1075`), 1078 (`resilience_1078`), 878 (`stationary_878`), 879 (`balanced_growth_879`), 880 (`growing_funded_880`), 817 (`energy_fund_817`).

* `network_equilibrium_composition` (fix-brief alias round, PARTIAL integration): `network_equilibrium` composed with Stage 1075's `no_double_count` (`no_double_count_1075`), applied in the proof; qualified `#print axioms` lines were also added for the six aliases. The witness is one good with coefficient `1 / 2`, `π = 0`, `w = 1`, labour coefficient and demand `1`, and cross-holdings `1 / 2` with gross value `2` and operating income `1`; the NEGATIVE drops the named hypothesis `hPπ` (productivity of the marked-up matrix): at `π = 1` the marked-up coefficient is `1`, not productive, and no ownership price exists. `resilience_1078`, `stationary_878`, `balanced_growth_879`, `growing_funded_880` and `energy_fund_817` remain aliases not used in proofs, so household saving, factor choice and cross-holdings are still not chosen in one theorem.

Status: **PARTIAL**, aligned with the formal header ("PARTIAL for the roadmap goal"; no label mismatch). Profit rate and wage are given. Gross output is unique for each demand. One theorem choosing enterprises, cross holdings, factors and household saving together is OPEN. Network hours are not joined. Witness and NEGATIVE were already in-file (`network_equilibrium_composition_witness`, applying `network_equilibrium_composition` by name at one good, coefficient `1 / 2`, `π = 0`, `w = 1`, and `network_equilibrium_composition_NEGATIVE`, dropping the named hypothesis `hPπ` at `π = 1` while the remaining hypotheses still hold), so this round changed only this note (label alignment; count verified 12).

## Not claimed

That `π` and `w` are determined here; they are given, as in Stage 876.

Update (Stage 1120): at the stationary state, `π = 1/β - 1` is set by owners' saving rule and `w` by a numeraire basket; both are unique. Hours inside the network are still not joined.
