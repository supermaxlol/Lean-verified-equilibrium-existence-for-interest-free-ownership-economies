# Stage 1201: ComputeLossIncidence

Wave 6 (risk allocation, incomplete markets, viability). Stages
1197–1200 built the instruments that allocate compute-economy risk —
state-contingent claims, a voluntary pool, reserves, incomplete claim
markets. This stage does the accounting every instrument must satisfy:
who bears the loss, bearer class by bearer class (equity owners, fixed
claimants, workers through the wage channel, pool members, the reserve
as past contributors, users through rationing), state by state. The
headline is exhaustion, not elimination: bearer losses sum to the
statewise loss `L s` in every state. Structures differ in assignment,
concentration, timing and side-effects (default, rationing, exhaustion
dates); none reduces the total.

**Status: PARTIAL** (per design). 4 definitions + 11 theorems (2 private
capped-incidence lemmas), each declaration with `#print axioms`; no
sorry/admit. Accounting and the concave ranking only: no equilibrium
incidence response (Stage 1200 prices feeding back into structure
choice and quantities), bearer classes supplied rather than derived
from an ownership register, and the pool payout abstract pending
Stage 1198 (see Corrections).

## Imports

`ShockIncidence` (`shortfall`, `defaults`, `own_shortfall_zero`,
`shortfall_pos_iff`), `SolvencyByConstruction` (`share_solvent`,
`shares_exhaust`, `default_iff`: cited in doc, the default-state leg
is proved via `shortfall_pos_iff` and `defaults`: `leverage_amplifies`,
`share_ratio`), `RiskTransfer` (`low_states`, `high_states`), Stage
1188 `ComputeTechnologyMarkovShocks` (`obsolescence_loss_statewise`),
Stage 1191 `StochasticComputeDispatch` (`shortfall_states`, `capTot`,
`shortfallMass`, `dispatchS`), Stage 1192 `StochasticComputeSolvency`
(`failure_date_stochastic`), Stage 1193
`StochasticWorkerOwnerGEPartialDepreciation`
(`ownership_does_not_insure_wage_risk`, `StochGE`), Stage 1194
`ComputeIncomeRiskSharing` (`aggregate_risk_unshareable`, `Income`,
`Transfer`, `Balanced`), Stage 1199 `ComputeReserveOptimization`
(`paid_plus_shortfall`, `shortfallAt`), Stage 1159
`ComputeCapacityRationing` (`shortfall_conservation`, `shortfall`,
`cumDemand`). All section-implicit citations supply named arguments
(`α`/`r` for `own_shortfall_zero`, `α`/`D`/`r` for the `RiskTransfer`
legs, `c`/`cap`/`M`/`x`/`lam`/`μ` for `shortfall_states`,
`n`/`d`/`y`/`C` for `shortfall_conservation`, the full implicit bundle
for `failure_date_stochastic`, `S`/`ι` for
`aggregate_risk_unshareable`). No variable is named with the lambda
glyph; Stage 1191's threshold is bound as `thr` and passed by the
named argument `lam := thr`.

## Definitions

- `Incidence S κ := κ → S → ℝ`: loss borne by bearer class `κ` in
  state `S`.
- `Exhausts L inc : Prop := ∀ s, ∑ k, inc k s = L s`: statewise, not
  expected, per design.
- `equityIncidence w L k s = w k * L s`: proportional ownership
  incidence.
- `cappedIncidence cap L : Incidence S (Fin 2)`: bearer `0` absorbs
  `min (L s) cap`, bearer `1` takes `max (L s - cap) 0`. One accounting
  form, two readings: owners-then-claimants (`cap` = equity cushion)
  and reserve-then-current-bearers (`cap` = reserve). The identity of
  form is stated, the structures are not identified: bearer identity
  and timing differ, and each theorem keeps its own reading.

## Theorems

1. `incidence_exhausts`: any incidence exhausting `L` statewise has
   expected bearer incidence summing to expected loss under every
   supplied law `π`, in total and bearer by bearer (`Finset.sum_comm`
   leg). Each structure below proves its own `Exhausts` leg; design
   theorem 1's per-structure accounting is distributed that way rather
   than restated as one conjunction.
2. `equity_incidence_proportional`: pure ownership exhausts
   (`shares_exhaust`), incidence is `w k * L s ≥ 0`, no bearer defaults
   against the loss itself (`own_shortfall_zero`, share bound `w k ≤ 1`
   from the simplex), positive share of positive loss is positive
   (`share_solvent`), and the cross-state incidence ratio is the loss
   ratio independent of share (`share_ratio`).
3. `obsolescence_incidence`: Stage 1188's per-unit capital loss is
   borne proportionally, exhausting it in the shock state,
   nonnegatively, strictly when the cost gap is strict
   (`obsolescence_loss_statewise` legs `.2.1`, `.2.2.1`, `.2.2.2.1`).
4. `fixed_claim_incidence_concentrated`: loss against capital `D + E`
   is borne first by owners up to cushion `E`; claimants bear exactly
   `ShockIncidence.shortfall D (R s)` (proved by three-case max
   computation), positive exactly on `defaults D R`; owner incidence
   capped at `E`; `leverage_amplifies` and the `RiskTransfer`
   low/high-state sign flip at `D / α` as quantified legs.
5. `wage_channel_incidence`: Stage 1193
   `ownership_does_not_insure_wage_risk` cited with its full hypothesis
   bundle and conclusion; plus the quantified removal leg: residual
   wage incidence `W s - p s ≥ 0` when payout `p s ≤ W s`, vanishing
   in state `s` iff `p s = W s`; zero ownership share gives zero equity
   incidence with wage incidence undiminished.
6. `rationing_incidence`: unserved demand `max (M s - capTot cap s) 0`
   is user-borne loss in shortfall states, expected shortfall positive
   iff some positive-mass state is short (Stage 1191
   `shortfall_states`); two admissible class allocations have equal
   total user incidence `max (cumDemand d n - C) 0` (Stage 1159
   `shortfall_conservation` twice): priority reallocates, total
   conserved.
7. `reserve_incidence_intertemporal`: reserve `R` assigns loss first
   to past contributors (`min (L s) R`), current bearers take
   `shortfallAt L R s`, positive iff `R < L s`; statewise exhaustion;
   expected paid plus shortfall equals mean loss (Stage 1199
   `paid_plus_shortfall`); finite first failure date on
   positive-net-upkeep histories (Stage 1192
   `failure_date_stochastic`, full bundle): the date incidence jumps
   to current bearers.
8. `incidence_not_elimination` (NEGATIVE): no exhausting structure
   has total incidence below `L s` in any state; bearer bounds summing
   below `L s` contradict exhaustion; balanced transfers reallocate
   aggregate income without removing its risk (Stage 1194
   `aggregate_risk_unshareable` both legs).
9. `equal_expected_incidence_not_equal_risk` (NEGATIVE): flat loss
   `1`/`1` versus spread `0`/`2`: equal expected incidence, and every
   strictly concave utility (`StrictConcaveOn ℝ Set.univ`) ranks flat
   strictly above spread at any consumption level, by strict
   concavity at the midpoint. Mean incidence is not incidence.

## Corrections to design

- **Stage 1198 is integrated-only** (`VoluntaryComputeRiskPool` not in
  `formal/`), so it cannot be imported. Pool payouts enter
  `wage_channel_incidence` as an abstract state-contingent payout `p`,
  with the removal quantified exactly (`W s - p s`, zero iff
  `p s = W s`); pool funding/participation conditions remain Stage
  1198's and are not restated. When 1198 lands, `p` can be
  instantiated with its payout without restating the theorem.
- **Design theorem 1 distributed:** instead of one conjunction over
  four structures, `incidence_exhausts` is the generic
  statewise-to-expected identity and each structure theorem proves its
  own `Exhausts` leg (equity in theorem 2, fixed claim in 4, reserve
  in 7, rationing total in 6). Same content, no duplicated accounting.
- **Fixed-claim loss benchmark made explicit:** design says owners
  bear first loss up to the cushion and claimants bear
  `shortfall D (R s)` beyond; the loss those exhaust is
  `max ((D + E) - R s) 0`, loss against total capital `D + E`. Stated
  that way so exhaustion is exact; claimant leg proved equal to
  `shortfall D (R s)` for `E ≥ 0`.
- **Declaration count:** 4 definitions + 11 theorems (9 original plus
  the backfill witness/NEGATIVE pair below) against the
  design's 9–11; the two extra definitions are the two incidence
  forms (`equityIncidence`, `cappedIncidence`) that keep the
  fixed-claim and reserve readings from being conflated.

## Risks

Not compiled (no local build per instructions); CI compiles the integrated library.
Likely fix-forward spots: (1) `simp only [cappedIncidence]` followed
by `rw [if_pos rfl]` / `if_neg (by decide)` on `Fin 2` literals: if
the equation lemma leaves a match instead of an `ite`, these need
`Fin.isValue` simp normalisation; (2) defeq unfolding of
`equityIncidence` against `shares_exhaust` and
`obsolescence_loss_statewise` conclusions; (3) `simp
[ShockIncidence.defaults]` closing the default-state iff; (4) the
three-case `max_eq_left/right` rewrite order in the claimant-leg
computation; (5) `StrictConcaveOn` strict-implicit argument inference
in theorem 9; (6) transitive name resolution for
`StochasticOwnerWorkerGE.con`, `ComputeFirmBudgetPath.Budget`,
`ComputeProjectViabilityPath.netUpkeep`, `LossReserve.mean`,
`HardwareObsolescenceShocks.V` (all reachable through direct imports,
standard in this repo). No statement gaps known; manifest, lakefile
and axiom-log entries follow CI confirmation.

## Backfill audit

Witness: `incidence_exhausts_witness` applies `incidence_exhausts` by
name at `S = Unit`, `κ = Fin 2`, constant loss `2` borne `1` by each
class under law `1`: statewise, expected-total and bearer-by-bearer
expected incidence all equal `2`. NEGATIVE:
`incidence_exhausts_NEGATIVE` drops the single named hypothesis `h`
(statewise exhaustion) in the same model; zero incidence has expected
total `0`, not the expected loss `2`. Both carry qualified
`#print axioms`. Label: PARTIAL, retained, not upgraded. Not compiled
in this backfill round; no CI verdict in evidence.
