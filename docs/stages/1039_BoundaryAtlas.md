# Stage 1039: BoundaryAtlas (mathematical boundary atlas, Stages 984-1038)

Status: **PROVED** (by import). The entries are **NEGATIVE** results or sharp boundaries, as labelled in the stage note.

File: [`formal/BoundaryAtlas.lean`](../../formal/BoundaryAtlas.lean) (54 audited declarations: 52 atlas aliases plus 2 backfill declarations; imports Mathlib, `DomainAtlas`, `RamseyLimits`, `StrategicIssuance`, `FundingProvider`, `ReserveExit`, `CRRAOverlapSaving`, `FiatNoBubble`, `StoneGearyComplements`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

This stage proves nothing new. It collects the boundary and counterexample theorems of Stages
984-1038 into one indexed list. Each entry `BoundaryAtlas.bNN_…` is an `alias` of the original
theorem: its statement is the original statement and its proof the original proof. Stage 1027
(`DomainAtlas`) already restates several of these for the economy of Stage 1024; where it adds
nothing, the original is listed. Stage 1038 has no boundary theorem. Stage 1035's boundary is entry B52.

## The atlas

| # | Stage | Result (entry, original) | Label | Condition |
|---|---|---|---|---|
| B01 | 989 | `b01_many_saver_not_unique` (`ManySaverBoundary.not_unique`): two different stationary splits | NEGATIVE | `γ = 0` or `λ = 1`, two households, `κ > 0` |
| B02 | 989 | `b02_vertex_fixed` (`ManySaverBoundary.vertex_fixed`): every vertex `e_k` is stationary | NEGATIVE | `γ = 0` or `λ = 1`, `κ_k > 0` |
| B03 | 993 | `b03_tie_continuum` (`TiedSavers.tie_continuum`): any split on a tied set is stationary | NEGATIVE | `λ = 1`, `γ ≥ 0` |
| B04 | 1000 | `b04_kstar_alpha_not_mono` (`RamseySpeed.kstar_alpha_not_mono`): `K*_δ` falls as `α` rises | NEGATIVE | `A = 1`, `β = 1/2`, `δ = 1`, `α: 1/2 → 2/3` |
| B05 | 1001 | `b05_no_wear_unbounded` (`RamseyLimits.no_wear_unbounded`): `K*_0` exceeds any bound | NEGATIVE | `δ = 0`, some `β < 1` |
| B06 | 1001 | `b06_no_wear_diverges` (`RamseyLimits.no_wear_diverges`): `K*_0 → ∞` | NEGATIVE | `δ = 0`, `β → 1⁻` |
| B07 | 1009 | `b07_formula_fails_corner` (`LabourConverge.formula_fails_corner`): interior labour formula below labour at every capital | NEGATIVE | `w* < φ_h ρ* L_w` |
| B08 | 1009 | `b08_no_depreciation_diverges` (`LabourConverge.no_depreciation_diverges`): capital tends to `+∞` | NEGATIVE | `δ = 0`, `s > 0` |
| B09 | 1009 | `b09_no_saving_collapses` (`LabourConverge.no_saving_collapses`): capital tends to `0` | NEGATIVE | `s = 0`, `0 < δ ≤ 1` |
| B10 | 1013 | `b10_full_depreciation_breaks` (`IntegratedIssuance.full_depreciation_breaks`): unit price `0`, issues raise `0` | NEGATIVE | `δ = 1` |
| B11 | 1016 | `b11_delta_zero_fails` (`IntegratedStability.delta_zero_fails`): no stationary state, capital to `+∞` | NEGATIVE | `δ = 0`, `s > 0` |
| B12 | 1016 | `b12_lambda_one_not_unique` (`IntegratedStability.lambda_one_not_unique`): every split gives a stationary state | NEGATIVE | `λ = 1`, equal `κ`, `0 < δ < 1` |
| B13 | 1016 | `b13_lambda_one_continuum` (`IntegratedStability.lambda_one_continuum`): share map fixes every split | NEGATIVE | `λ = 1`, equal `κ`, `γ ≥ 0` |
| B14 | 1016 | `b14_lambda_one_vanishes` (`IntegratedStability.lambda_one_vanishes`): the less patient share tends to `0` | NEGATIVE | `λ = 1`, `κ_k < κ_h`, `x_0 h > 0` |
| B15 | 1016 | `b15_wrong_saving_limit` (`IntegratedStability.wrong_saving_limit`): stationary intensity is not `K*_δ` | NEGATIVE | `s ≠ s*` |
| B16 | 1020 | `b16_horizon_not_uniform` (`HorizonLimit.not_uniform`): convergence in `T` is not uniform in `t` | NEGATIVE | zero filling after `T` |
| B17 | 1022 | `b17_saving_level_not_growth` (`BalancedGrowthPath.saving_level_not_growth`): saving moves the detrended level only | NEGATIVE (endogenous growth) | `α < 1`, `s₁ ≠ s₂`, `δ + g > 0` |
| B18 | 1023 | `b18_delta_zero` (`InfiniteBoundary.delta_zero`): equilibria exist, capital to `+∞`, no stationary state | NEGATIVE | `δ = 0` |
| B19 | 1023 | `b19_delta_one` (`InfiniteBoundary.delta_one`): no issuance rate finances investment | NEGATIVE | `δ = 1` |
| B20 | 1023 | `b20_lambda_one_vanishes` (`InfiniteBoundary.lambda_one_vanishes'`): `x_t k → 0` in every equilibrium | NEGATIVE | `λ = 1`, `κ_k < κ_h`, `x_0 h > 0` |
| B21 | 1023 | `b21_lambda_one_any_split` (`InfiniteBoundary.lambda_one_any_split`): every split is a stationary equilibrium | NEGATIVE | `λ = 1`, equal `κ` |
| B22 | 1023 | `b22_wrong_saving` (`InfiniteBoundary.wrong_saving`): `K_t / L_t → k_s ≠ K*_δ` | NEGATIVE | `s ≠ s*`, `λ < 1` |
| B23 | 1023 | `b23_no_saving` (`InfiniteBoundary.no_saving`): capital tends to `0` | NEGATIVE | `s = 0` |
| B24 | 1023 | `b24_growth_no_bgp` (`InfiniteBoundary.growth_no_bgp`): no balanced growth path | NEGATIVE | `δ + g ≤ 0`, `1 + g > 0` |
| B25 | 1027 | `b25_ks_alpha_not_mono` (`DomainAtlas.ks_alpha_not_mono`): `k_s` falls as `α` rises | NEGATIVE | `A = 1`, `s = 1/4`, `δ = 1/2`, `α: 1/2 → 2/3` |
| B26 | 1027 | `b26_lambda_one_no_floor` (`DomainAtlas.lambda_one_no_floor`): no positive share floor | NEGATIVE | valid economy, `λ = 1`, `κ_k < κ_h` |
| B27 | 1027 | `b27_no_balanced_growth` (`DomainAtlas.no_balanced_growth`): no balanced growth | NEGATIVE | valid economy, `δ + g ≤ 0` |
| B28 | 1030 | `b28_clearing_iff` (`SecondaryTrading.clearing_iff`): the market clears only at `p = v` | PROVED (sharp) | `Σ m > 0`, `Σ s > 0`, `p > 0` |
| B29 | 1030 | `b29_round_trip` (`SecondaryTrading.round_trip`): arbitrage through the secondary market | NEGATIVE | issue price `p < p*` |
| B30 | 1031 | `b30_no_monopoly_optimum` (`StrategicIssuance.no_monopoly_optimum`): no best issue price | NEGATIVE | captive buyers, `λ γ > 0` |
| B31 | 1031 | `b31_grant_no_free_price` (`StrategicIssuance.grant_no_free_price`): no transfer-free price | NEGATIVE | `λ < 1`, `γ > 0` |
| B32 | 1032 | `b32_provider_loss_pos` (`FundingProvider.provider_loss_pos`): interest-free lender expects less than `I` | NEGATIVE | `y s < I` in a state of positive weight |
| B33 | 1032 | `b33_funding_gap` (`FundingProvider.funding_gap`): ownership finance funds, no interest-free contract does | NEGATIVE (for qard) | `min y < I ≤ E y` |
| B34 | 1032 | `b34_example_gap` (`FundingProvider.example_gap`): loan returns `1/2`, fair share returns `1` | NEGATIVE (example) | outputs `0`, `4`, `I = 1` |
| B35 | 1033 | `b35_reserve_sharp` (`ReserveExit.sharp`): any reserve below `ρ*` fails | NEGATIVE (sharp) | `ρ < ρ*` |
| B36 | 1033 | `b36_run_incentive` (`ReserveExit.run_incentive`): staying worth less than NAV | NEGATIVE | exits exceed cash after claims, `φ < 1` |
| B37 | 1033 | `b37_full_run_fails` (`ReserveExit.full_run_fails`): full exit cannot be paid at NAV | NEGATIVE | `ρ < 1`, `φ < 1` |
| B38 | 1033 | `b38_example_run` (`ReserveExit.example_run`): numerical run | NEGATIVE (example) | `ρ = 1/10`, `ℓ̄ = 1/20`, `ē = 1/5`, `φ = 1/2` |
| B39 | 1033 | `b39_reserve_drains` (`ReserveExit.drains`): cash is drained | NEGATIVE | no restoring, steady exit share `e ∈ (0, 1]` |
| B40 | 1034 | `b40_srate_injective` (`CRRAOverlapSaving.srate_injective`): saving rate depends on the return | NEGATIVE (for the log rule) | CRRA with `ρ ≠ 0`, `ρ < 1` |
| B41 | 1034 | `b41_proportional_not_crra` (`CRRAOverlapSaving.proportional_not_crra`): proportional rule strictly worse | NEGATIVE (example) | risk aversion `2`, two states, prices `(1, 4)` |
| B42 | 1034 | `b42_crra_not_log` (`CRRAOverlapSaving.crra_not_log`): CRRA spending strictly worse under log | NEGATIVE (example) | same example, log utility |
| B43 | 1036 | `b43_beta_one_no_bounded` (`ForwardValuation.beta_one_no_bounded`): no bounded forward value | NEGATIVE | `β = 1`, `d = 1` |
| B44 | 1036 | `b44_beta_ge_one_not_unique` (`ForwardValuation.beta_ge_one_not_unique`): two bounded forward values | NEGATIVE | `β ≥ 1`, `d = 0` |
| B45 | 1036 | `b45_unbounded_no_bounded` (`ForwardValuation.unbounded_no_bounded`): no bounded forward value | NEGATIVE | `0 < β < 1`, `d_t = (1/β)^t` |
| B46 | 1036 | `b46_unbounded_not_summable` (`ForwardValuation.unbounded_not_summable`): discounted sum diverges | NEGATIVE | `β > 0`, `d_t = (1/β)^t` |
| B47 | 1036 | `b47_bubble_unbounded` (`ForwardValuation.bubble_unbounded`): bubble term unbounded | NEGATIVE | `0 < β < 1`, `c ≠ 0` |
| B48 | 1037 | `b48_no_bubble` (`FiatNoBubble.no_bubble`): fiat money worth `0` | NEGATIVE | `d = 0`, Euler pricing, transversality |
| B49 | 1037 | `b49_constant_not_priced` (`FiatNoBubble.constant_not_priced`): positive constant price violates Euler | NEGATIVE | `Q_t = β^t`, `β < 1` |
| B50 | 1037 | `b50_euler_path_not_tvc` (`FiatNoBubble.euler_path_not_tvc`): positive Euler path violates transversality | NEGATIVE | `Q_t = β^t`, `β > 0`, `p_0 > 0` |
| B51 | 1037 | `b51_fiat_zero` (`FiatNoBubble.fiat_zero`): fiat money worth `0` | NEGATIVE | finite households, own Euler equations with equality, own transversality, fixed `M > 0` |
| B52 | 1035 | `b52_les_two_equilibria` (`StoneGearyComplements.les_two_equilibria`): two equilibria | NEGATIVE | Stone-Geary demand with subsistence equal to capacity, `γ = K` |

Status (aligned to the formal header): **PROVED** (by import); the entries are **NEGATIVE**
results or sharp boundaries as labelled in the table. Label mismatch flagged: this note
previously said **PARTIAL** (atlas by import), which does not match the formal header; the
header label is used here, with its by-import qualification, and nothing is upgraded beyond
it. Every entry listed is proved in its home stage and re-exported here; the atlas covers
theorem-level boundaries of Stages 984-1038 only.

Backfill: `witness_b49_constant_not_priced` applies entry `b49_constant_not_priced` by name
at `β = 1/2`, constant price `c = 1`. NEGATIVE `b49_NEGATIVE_dropping_hβ1` drops the named
hypothesis `hβ1` (`β < 1`) in the same model: at `β = 1` the constant price `1` is priced,
so the not-priced conclusion fails without `hβ1`.

## Not claimed

Boundaries stated only in a stage note, without a theorem. Boundaries of stages before 984
(collected in `docs/PROVED_LIMITS.md`, not edited here). Restatements in Stage 1027 that repeat
Stages 989, 993, 1000, 1016 and 1023 for the economy of Stage 1024 are not listed twice.

## Batch H audit

Hollow test: all 52 atlas declarations are aliases, so this stage is an atlas,
not a new proof; the formal header label is PROVED (by import) and the earlier
PARTIAL relabel in this note is flagged above as a mismatch, not retained.
Witness and NEGATIVE content sits in the home stages listed in the table, plus
the `b49` backfill pair above. Composition is by import only. No entry
statement was changed.
