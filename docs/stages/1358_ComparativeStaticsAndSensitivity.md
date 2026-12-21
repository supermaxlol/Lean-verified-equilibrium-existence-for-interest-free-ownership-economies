# Stage 1358: Comparative statics and sensitivity

Status: PARTIAL. Integrated in v2.32. Compiler verification is by CI;
no local compile was available when this draft was written, so CI is the
integrated library build and the risks listed below are live until it runs.

## What this stage does

The closure map records Stage 1358 as partial: draft Stages 1310–1312
(signed statics) and 1314 (parameter bounds) exist but are not
integrated, and the gap is statics for the parameters of the canonical
economy. This draft does not import 1310–1314 (prose citation only). It
instead signs comparative statics on landed closed forms and on
elementary closed forms identified with landed quantities, one parameter
at a time, holding the rest of each formula fixed.

Notation is disambiguated once in the module header and kept apart
throughout: `gammaC` is the compute exponent in production (Stage 1167),
`gammaI` is the issuance rate in the share dynamics (Stages
882/1261/1285), and CRRA curvature is `sigma` (Stage 1178), never gamma.
`lam` is the issuance rule split, `beta` patience, `delta` depreciation,
`theta` the compute preference weight, `tau` the levy rate, `psi` a
recognition weight.

## Headline statics, with signs

- Stationary capital `stationaryCapital` (Stage 922 `kstar_d`):
  strictly decreasing in depreciation `delta` (cited `kstar_d_anti`);
  strictly increasing in patience `beta` and in productivity `prodA`
  (proved here from the closed form). For `delta ∈ [0, 1]` it is bounded
  above by the zero-depreciation benchmark
  `(alpha * prodA * beta / (1 - beta)) ^ (1 / (1 - alpha))` and below by
  `(alpha * prodA * beta) ^ (1 / (1 - alpha))`.
- Stationary consumption at that stock is positive (from Stage 922
  `golden_rule_d`); at a fixed stock, consumption is strictly decreasing
  in `delta` (a labelled partial static).
- Derived compute demand `Cstar` (Stage 1169): strictly decreasing in
  price (cited `demand_strictAntiOn_price`); exact scaling
  `Cstar (t * p) = t ^ (-(1 / (1 - gammaC))) * Cstar p` (cited
  `demand_scaling`); expenditure at the optimum is the compute share
  `gammaC * Y` (cited `demand_derived`, identified as `computeSpend`).
- Required expenditure `gammaC * Y / theta` for the spending equation
  `theta * e = gammaC * Y`: strictly decreasing in `theta`, strictly
  increasing in `gammaC`. Threshold trichotomy against output: required
  expenditure exceeds / equals / falls short of `Y` exactly as `theta`
  is below / equal to / above `gammaC`. Below the threshold the spending
  equation cannot be met with `e ≤ Y`; that is the closure regime flip.
- CRRA shares (Stage 1178): saving share strictly increasing in `beta`
  (proved here); return response signed by curvature regime (cited
  `saving_elasticity_sign`); compute-share price response signed by
  curvature regime (cited `compute_share_price_response`); at the log
  knife edge `sigma = 1` the compute share is exactly `theta` (cited
  `log_recovers`), hence strictly increasing in `theta` there.
- Issuance floor `floorShare` (Stage 1285 `floorOf`, identified on
  `Fin (n + 1)`): strictly increasing in `gammaI`, strictly decreasing
  in `lam` and in holder count `n`, confined to `[0, 1 / n]`, positive
  exactly when the grant leg is active (`gammaI > 0` and `lam < 1`).
- Levy (Stage 1261, `levyStep`/`levyRevenue`/`grantPerCapita`
  identified): post-levy share moves by `(tau2 - tau1) * (1 / n - x)`
  exactly, so below-equal holders gain and above-equal holders lose from
  a higher levy; share gaps contract by exactly `1 - tau`; revenue and
  per-capita grant strictly increasing in `tau`, grant = revenue / `n`.
- Recognition: `psi * V` strictly increasing in both arguments;
  meets a target `c` exactly when `psi ≥ c / V`; effective patience
  `psi * beta` strictly increasing in `psi`.
- Sensitivity bounds: exact Lipschitz identity for required expenditure
  in `gammaC` (constant `|Y / theta|`); bound in `theta` on
  `theta ≥ thetaMin > 0` (constant `gammaC * Y / thetaMin ^ 2`); exact
  Lipschitz identity for the floor in `lam` (constant
  `gammaI / (n * (1 + gammaI)) ≤ 1 / n`); levy gap contraction; capital
  bounds above.
- `headline_statics` joins eleven signed comparisons at one parameter
  tuple in the standing ranges (capital in `delta` and `beta`, demand
  in price, required expenditure in `theta` and `gammaC`, floor in
  `gammaI` and `lam`, levy below and above the equal split, recognised
  value in `psi`, saving share in `beta`).

## NEGATIVE results

- `levy_sign_ambiguous_NEGATIVE`: no regime-free sign for the levy
  static. At two holders, `tau : 0 → 1 / 2` moves a zero share up to
  `1 / 4` and a full share down to `3 / 4`.
- `required_expenditure_unbounded_NEGATIVE`: sensitivity in `theta` is
  unbounded near `theta = 0`; for every `M` some `theta ∈ (0, 1)` has
  required expenditure above `M` (at `gammaC = Y = 1`). The
  `theta ≥ thetaMin` hypothesis in the Lipschitz bound is essential.
- `share_response_sign_flip_NEGATIVE`: at `theta = 1 / 2`, a price rise
  `1 → 2` lowers the compute share when `sigma = 1 / 2` and raises it
  when `sigma = 2`. No curvature-free sign exists.

## Witness

`witnessParams`: `alpha = gammaC = theta = beta = lam = 1 / 2`,
`prodA = holders = sigma = 2`, `delta = tau = 1 / 4`, `price = 1`,
`outputY = 4`, `gammaI = 1`, `psi = 3 / 4`. Note `theta = gammaC`, so
required expenditure sits exactly at the closure threshold.
`witness_1358` discharges the headline hypotheses there and evaluates:
stationary capital `16 / 25`, stationary consumption `36 / 25`, derived
compute demand `1` at unit stocks and price, compute spend `2`,
required expenditure `4` (= output), floor `1 / 8`, post-levy shares
`1 / 8` from zero and `7 / 8` from one at `tau = 1 / 4`, levy revenue
`1` and grant `1 / 2` on claims value `4`, recognised value `3`.

## Supplied versus derived

| Supplied | Derived |
|---|---|
| Parameter values and standing ranges | Every sign above |
| Holder count, claims value, recognition weight | Thresholds: `theta` vs `gammaC`, floor positivity, `psi ≥ c / V`, levy sign at `1 / n` |
| Landed closed forms (Stages 922, 1167/1169, 1178, 1261, 1285) | Identifications of local forms with landed quantities |
| Draft Stages 1310–1314 as prose antecedents | Lipschitz constants, contraction factor, capital bounds |
|  | Headline join, three NEGATIVE results, numerical witness |

## Built on

Stage 922 `DepreciationGolden` (`kstar_d`, `kstar_d_pos`,
`kstar_d_anti`, `golden_rule_d`, `D_pos`); Stage 1169
`FirmOptimalComputeDemand` (`Cstar`, `demand_derived`,
`demand_strictAntiOn_price`, `demand_scaling`) and through it Stage
1167 `ComputeAugmentedProduction.Y`; Stage 1178
`CRRAComputeHouseholds` (`share`, `savingShare`,
`saving_elasticity_sign`, `compute_share_price_response`,
`log_recovers`); Stage 1285 `IssuanceFloorFixedPoint.floorOf`; Stage
1261 `LeviesAndInheritance` (`levyStep`, `levyRevenue`,
`grantPerCapita`). Cited statements are used as proved there. Drafts
1310–1312 and 1314 are not imported.

## Gaps

- Canonical-economy parameter statics (the closure-map gap): no result
  differentiates through the canonical equilibrium map, endogenous
  prices, or the ownership path. That needs the canonical economy
  stages (1317/1321 line) integrated first.
- Local versus global: statics here are global comparisons of closed
  forms (two parameter values), plus exact difference/scaling
  identities. Derivative formulae at a point, and statics where two
  parameters move together, are not stated.
- Partial versus total: the fixed-stock consumption static and the
  fixed-output required-expenditure statics hold quantities fixed that
  would move in the joined economy; they are labelled as such and must
  not be read as total statics.
- Recognition `psi` enters as a supplied scaling of face value and
  patience; no landed recognition mechanism is differentiated.

## CI risks

No local compile was possible; CI compiles the integrated library. Specific
risks, in rough order: `StrictAntiOn` application at `Set.Ioi`
membership in `cstar_anti_price`; `field_simp` normal forms in the
Lipschitz and floor-bound proofs; `nlinarith` hints in the threshold
trichotomy and capital bounds; `norm_num [witnessParams]` discharging
headline hypotheses through structure projections; the explicit
`Real.rpow_natCast` / `Real.one_rpow` witness evaluations; instance
resolution for `Fin (n + 1)` in the floor/levy identifications (chosen
because the landed modules carry a `Nonempty` variable); and implicit
argument inference in the `log_recovers` citation. Declaration and
`#print axioms` counts were checked to match by grep, as were cited
names against the landed files and the absence of placeholder proofs.

## Not claimed

No sign outside the stated ranges; the levy and compute-share statics
are proved to have no regime-free sign. No empirical magnitude, no
welfare ranking of parameter changes, and no claim that a parameter
raising a quantity here raises it once prices and shares adjust.

## Priority 1 and 3 audit

`witness_1358` already applies `headline_statics` at `witnessParams`. The existing NEGATIVE results vary one parameter in the same closed forms. No Lean change was needed.

Backfill recount (this round, note only): label remains **PARTIAL** in both the formal header and this note; no label upgrade. `witness_1358` already applies `headline_statics` by name at concrete values, and 3 NEGATIVE declaration(s) are present in the same model, so no Lean addition was made. Declaration count is 56 with 56 qualified `#print axioms` lines (grep recount, comments excluded). Not compiled locally in this round; CI is the compile and axiom verdict.
