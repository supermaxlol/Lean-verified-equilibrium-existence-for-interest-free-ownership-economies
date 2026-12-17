# Stage 1741 -- GeneralDepreciation

# General depreciation (Stage 1741)

Integrated in v2.34. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no neighbouring stage.

**Headline.** Depreciation is general in the base at every
`δ ∈ [0, 1)` and both endpoints are regressions, not assumptions:
`general_depreciation_PARTIAL` composes (i) Stage
`DepreciationGolden.golden_rule_d` -- the Euler/golden condition
`β * rgross α A δ (kstar_d α A β δ) = 1` for every `δ ≥ 0`, with
steady capital strictly decreasing in `δ` (`kstar_d_anti`) and the
`δ = 0` regression `kstar_d_zero`; and (ii)
`PartialDepreciationHouseholdSaving.stationary_share` -- at partial
depreciation the dated saving share equals `s*` iff the
capital-output ratio is `s* / δ` iff `β * grossReturn = 1`. Full
depreciation recovers the Stage 1130 policy
(`full_depreciation_recovers_1130`, separate leg).

**Kill criterion applied.** `δ` is a supplied parameter throughout:
deriving depreciation from maintenance/usage choice, or a
state-contingent `δ` process inside the joint tuple, would need new
supplied fields. Per the kill criterion this stage stops at
PARTIAL; no endogenous-depreciation claim is made.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `α A β`, depreciation `δ` (any value in range), bundles `K L C` | Supplied |
| Golden Euler condition at every `δ ≥ 0`; `kstar_d` antitone in `δ`; `δ = 0` regression | Derived (`DepreciationGolden`) |
| Saving-share / ratio / Euler three-way equivalence at partial `δ` | Derived (`stationary_share`) |
| `δ` derived from choice or state; depreciation in joint tuple | Not claimed; PARTIAL residual |

**NEGATIVE.** `fixed_share_suboptimal_NEGATIVE` (base
`fixed_share_suboptimal`): at partial depreciation any constant
saving share `s ≠ saveShare` breaks the Euler equation -- the
full-depreciation constant-share rule does not generalise.

**Non-vacuity.** `witness_concrete`: `saveShare` at
`α = β = δ = 1 / 2`, `K / Y = 1 / 3` equals `1 / 6 = s*` by direct
computation, and `kstar_d` at `δ = 0` is the no-depreciation stock.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies both headline legs at concrete parameters (`α = β = 1/2`, `A = 2`, `δ = 1/4`, `δ₂ = 1/2`, and unit stocks in the share leg). `hdelta_drop_NEGATIVE` reverses the depreciation order in the same model; the order hypothesis and the antitonicity leg are both false. No hollow leg identified in the headline conclusions.

**Status: PARTIAL (BRIDGE). All-`δ` golden/share theory at supplied
`δ`; endogenous depreciation remains open.**
