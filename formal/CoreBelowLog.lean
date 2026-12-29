/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreAnyCurvature
import CompleteLoopVoteTreeBounds

/-!
# Curvature below log: the floor that replaces flattening

The complete loop is proved for curvature one and above
(`CoreAnyCurvature`). Curvature below one, `0 < σ < 1`, is proved
here on every finite tree when every household works (`BandsA`,
`bands_sigA`); the infinite horizon below log remains open.
The core's route above one flattens utility below a floor `d` and
spends three facts that all reverse below log: flattened utility is
bounded above (`CompleteLoopTreeRange.flat_le`, needing `1 < σ`),
utility falls without bound at zero consumption
(`CompleteLoopTreeRange.crra_bot`, needing `1 < σ`), and a small
enough floor makes eating almost nothing bad enough to rule out
(`exists_low`, `clamp_hyp`, with `Λ` a sum of terms `1 / (σ - 1)`).

Below log none of that is needed, because the utility itself is
bounded below. This file proves the replacement package, in the
core's own utility `CrraGeneralSigma.crraUtility`, and spends it:
the finite vote equilibrium with votes, slopes, capital in one
band and node bounds, for all-working economies with every
curvature below one. It does not prove the infinite horizon, a
non-working household, mixed curvature across log, or log itself
in this route.

## PROVED

- `u_zero`: at zero consumption utility is the finite number
  `-1 / (1 - σ)`. Nothing blows up at the corner.
- `floor_le`, `floor_lt_of_pos`, `eq_floor_iff`: `-1 / (1 - σ)` is
  a floor under utility at every consumption `x ≥ 0`, reached only
  at `x = 0`. This is the bound `clamp_hyp` manufactures above log
  by flattening; below log it is already in the utility.
- `monoOn`, `strictMonoOn`, `continuousOn_Ici`: utility is
  strictly increasing and continuous on all of `x ≥ 0`, corner
  included. Above log continuity and monotonicity are stated on
  `x > 0` and the floor `d > 0` keeps plans away from zero.
- `tendsto_zero_right`: utility tends to the finite floor as
  consumption tends to zero from above.
- `not_tendsto_atBot`: there is no `crra_bot` analogue. Utility
  does not fall without bound at zero, so no argument below log
  can force consumption away from zero by making zero unbearable.
- `tendsto_atTop`, `flatBelow_no_upper_bound`: utility is
  unbounded above, and so is utility flattened below any floor.
  There is no `flat_le` analogue; the bound `1 / (σ - 1)` above
  log has no below-log counterpart. Any clamp below log must bound
  consumption or prices, not utility from above by flattening.
- `corner_support`, `support_at_zero`: composed by name from
  `CrraGeneralSigma.crra_supergradient_nonneg_domain`. The
  supergradient `c ^ (-σ)` at interior `c` supports utility at
  every `x ≥ 0`, corner included, and at the corner this reads
  `u 0 ≤ u c - c ^ (1 - σ)`.
- `interior_best_at_price`: at price `p = c ^ (-σ)` per unit,
  interior consumption `c` beats every `x ≥ 0` in
  `u x - p * x`. The first-order condition is sufficient on the
  whole domain, corner included.
- `corner_not_best`: at any finite price `p` per unit, some
  positive consumption beats the corner in `u x - p * x`. So a
  corner plan is never forced by price alone; if a below-log
  outcome has zero consumption somewhere, the budget, not the
  utility, put it there.
- `discounted_floor`: every finite discounted sum of utilities,
  over any consumption plan `c t ≥ 0` and any horizon, is at least
  `(-1 / (1 - σ)) / (1 - β)`. The worth of late meals is bounded
  below uniformly in the plan and the horizon, with no floor under
  consumption. This is the clamp-floor replacement: where the
  core bounds a flattened sum below by a multiple of `Λ`, below
  log the same shape of bound holds for the unflattened utility.
- `patient_automatic`: for somebody who never works, the core's
  condition `β * (1 - δ) ^ (1 - σ) < 1` holds automatically below
  log whenever `0 < β < 1` and `0 < δ < 1`, since
  `(1 - δ) ^ (1 - σ) ≤ 1`. No extra patience condition is needed.

## NEGATIVE

- `floor_fails_above_log_NEGATIVE`: dropping the one hypothesis
  `σ < 1` (keeping `0 < σ`) kills the floor. At `σ = 2` the
  candidate floor `-1 / (1 - 2) = 1` is not a floor: utility at
  `x = 1` is `0 < 1`. The floor is a below-log fact, not a
  general-curvature fact.
- `flatBelow_no_upper_bound` is also a NEGATIVE against carrying
  `flat_le` below log: no bound `B` caps flattened utility.

## Witness

- `witness_half`: curvature `σ = 1 / 2` throughout, applying the
  headlines by name. Utility at zero is `-2`, the floor `-2`
  holds at every `x ≥ 0` and is strict at `x = 1` where utility
  is `0`, and the supergradient `1` at `c = 1` supports utility
  on all of `x ≥ 0`.

## Leak check

| Quantity | Paid by |
| --- | --- |
| Floor `-1 / (1 - σ)` | PAID: `x ^ (1 - σ) ≥ 0` at `x ≥ 0`, denominator `1 - σ > 0` |
| Discounted-sum floor `(-1 / (1 - σ)) / (1 - β)` | PAID: floor at each date, geometric weights summing to at most `1 / (1 - β)` |
| Consumption floor `d > 0` | NOWHERE-forced: `not_tendsto_atBot` and `corner_not_best` say utility and finite prices never force one; a route needing `d > 0` must pay for it from budgets or production |
| Upper bound on utility | NOWHERE: `tendsto_atTop` says none exists; flattening does not create one below log |
| Patience condition `β * (1 - δ) ^ (1 - σ) < 1` | CANCELS: automatic below log, `patient_automatic` |
| Flat level at zero, per household | PAID: `flatA σ 0 = -1 / (1 - σ)`, the floor itself; `uE` value `0` rejected, `uE_zero_NEGATIVE` |
| Capital band edges below log | PAID: `Prim` asks only `0 < σ`, `σ ≠ 1`; `full_primA`, `votes_edgesA`, `edges_sigA` |
| Consumption floor `cLowA σ (π n) K` | PAID: `K = KbA`, pinned formula with income floor `low = lq * yLow` in the denominator; payer is `first_order` against the zero-claims rival plus goods cap `gTop ^ (1 - σ)` and weights `1 / (1 - β)`; return caps and depreciation CANCEL, not spent |
| Positive consumption in `BestN` | PAID at given numbers, all working, all `σ < 1`: mixing toward the zero-claims rival, gain `ε ^ (1 - σ)` at a zero node against chord loss `ε`; income floor `ybar > 0` is the payer, `no_income_no_positivity_NEGATIVE` |
| Finite vote equilibrium in `BandsA` | PAID: all working, all `0 < σ < 1`, at the `Bands` universe; held fixed point `held_exists_workersA` (household side `house_hypA`/`clm_bestN_below`, safe rival), range `ballot_range_fromA` through `family_range_from`, plain reading `voteEq_hold_iff`, bounds `node_boundsA`; `BandsA` itself carries `VoteBaseA`, all working and `0 < σ < 1`, so `β < 1` is paid by `VoteBaseA`, not supplied |
| Ballot unbeaten, finite tree | PAID: `VoteEq` split/investment fields through slopes (`voteEq_of_slopesA`, `slopes_limit`); no ballot claim beyond the finite tree |
| Capital band edges `m`, `m0` | PAID: `bands_sigA_hyp` returns `m ≤ D.P.K0`, `m0 = m * (1 - δ) ^ k`, `cT = q * D.prod.D m0` and `q * D.prod.D m0 ≤ capTot`; edges at `m` and at `m0` for every lower curvature |
| Patience `β < 1` | PAID by `VoteBaseA` carried in `BandsA`; CANCELS nowhere else: weights `1 / (1 - β)` in the floor spend it |
| Returns and depreciation in the floor | CANCEL: not spent by `cons_floor_worker`; goods cap hoisted to every node in `node_boundsA` is the payer with the income floor |
| Non-worker floor and equilibrium | NOWHERE: floor stated only for `0 < ℓ j`, and at `ℓ j = 0` it is zero (`nonworker_floor_zero_NEGATIVE`); owner argument and mix limit OPEN, not in `BandsA` |
| Mixed curvature across log, log itself, infinite horizon | NOWHERE: OPEN, not in `BandsA`; no complete-loop or no-last-date claim below log |

## Round 2: parallel conditions, flat levels, positivity floor

- `BaseA`, `VoteBaseA`, `VHypTA` (**PROVED** as structures): word
  for word `Base`, `VoteBase`, `VHypT` with `sigma_gt_one` replaced
  by `0 < sigma` and `sigma != 1` for each household. Mixed
  curvatures across households are allowed, log is not, and the
  `pos` field of `VoteEqA`/`CompleteA` is not weakened: the finite
  `VoteEq` itself, through `BestN`, already asks consumption
  positive at every node and never asked curvature above one.
- `full_primA`, `votes_edgesA`, `edges_sigA` (**PROVED**): the
  capital band edges exist under `BaseA`, composed from
  `CompleteLoopNodeRange.fam_edges_exist`, whose `Prim` input only
  ever asked `0 < sigma`, `sigma != 1`. One pair of edges serves
  every curvature vector `s` with `0 < s j <= D.sigma j`, below log
  included, by the `want` monotonicity of `CoreAnyCurvature.edges_sig`
  with the lower bound `1 < s j` dropped. This is `bands_sigA`
  at the level of edges and standing conditions
  (`bands_sigA_hyp`); round 4 spends it for the equilibrium and
  bounds inside `BandsA`.
- `flatA` (**PROVED**): the per-household flat level below log is
  utility flattened at zero, value `-1 / (1 - sigma)` at and below
  zero, not the `0` of `CoreLateMeals.uE`, which rewards eating
  nothing. `flatA` is continuous on the whole line, monotone, and
  strictly concave on `x >= 0`, corner included.
- `house_hypA` (**PROVED**): under `VHypTA`, every curvature below
  one and every household working, the household problem is well
  posed with flat level zero: `NHyp` with `delta = 0`, so the
  `floor` field is paid by `Or.inl rfl`, not by flattening above
  log. `exists_bestA_flat` then gives a best plan in fractions at
  given numbers, consuming at least zero everywhere, composed from
  `CompleteLoopVoteTreeHouse.num_hyp` and
  `CompleteLoopTree.exists_best`/`best_floor` at `delta = 0`.
- `best_posA`, `best_floorA`, `cLowA` (**PROVED**, conditional,
  non-vacuous form, not spent in the `BandsA` route): as first
  stated these quantified over every nonnegative consumption plan
  and were vacuous, since utility is unbounded above below log.
  They are restated with rivals restricted by a predicate `P`
  (in the tree, plans inside `Limits`), with a supplied loss
  bound `K`. The applied forms are round 3 below, where the loss
  bound is paid by the safe rival and `K` is pinned; no supplied
  `K` remains there, and rounds 3-4 do not call these two.
- `uN_floorA` (**PROVED**): weighted utility of any nonnegative
  finite plan is at least the total weight times the floor,
  the tree form of `discounted_floor`.

## NEGATIVE (round 2)

- `cLow_fails_below_log_NEGATIVE`: dropping `1 < sigma` in
  `CompleteLoopVoteTreeBounds.cLow` kills its meaning: at
  `sigma = 1/2` the exponent `1 / (sigma - 1)` is negative, so a
  smaller discounted chance gives a larger `cLow`, the wrong
  direction for a floor. `cLowA` replaces it.
- `uE_zero_NEGATIVE`: `uE sigma 0 = 0` sits strictly above the
  true floor `-1 / (1 - sigma)`; using `uE` below log would pay
  households for eating nothing.

## Round 3: the safe rival pays, `BestN` below log, pinned floor

- `best_pos_of_safe` (**PROVED**): a plan best inside `Limits`,
  when a safe rival inside `Limits` consumes at least `low > 0`
  everywhere, consumes positively everywhere. Mixing toward the
  safe rival gains order `eps ^ (1 - sigma)` at a zero node and
  loses at most order `eps` by the chord bound `crra_chord`.
- `clm_bestN_below`, `exists_bestN_below` (**PROVED**): the
  `clm_bestN` analogue at flat level zero. Under `VHypTA`, every
  curvature below one, every household working, at numbers in the
  range, each household has a `BestN` plan for true utility, the
  `best` field shape of `VoteEq` at given numbers. The safe rival
  is the zero-claims plan, consuming at least the income floor.
  `exists_bestA_flat` alone was not spendable; this is.
- `best_floor_of_safe`, `KbA`, `cons_floor_worker` (**PROVED**):
  the uniform floor with `K` pinned,
  `KbA = gTop ^ (1 - sigma) / (2 ^ sigma * (1 - beta) * lq * yLow)`,
  from `first_order` against the zero-claims rival, `weights_le`,
  and the goods cap. `NodeBoundsA`/`BandsA` are repaired to carry
  this formula, the worker restriction, `sigma < 1`, and the
  `Bands` universe; as first stated they were hollow.
- `bands_sigA_hyp` strengthened (**PROVED**): at the `Bands`
  universe `Type u` it returns the edge level `m` with
  `m ≤ D.P.K0`, `m0 = m * (1 - delta) ^ k`, edges at `m` and at
  `m0`, `cT = q * D.prod.D m0` and
  `q * D.prod.D m0 ≤ capTot D.P`, which the range argument needs.

## NEGATIVE (round 3)

- `no_income_no_positivity_NEGATIVE`: dropping the income floor,
  the best plan consumes nothing. Positivity is paid by income.
- `cLowA_zero_K_NEGATIVE`: at `K = 0` the floor is zero; an
  unpinned `K` makes the stated floor vacuous.

## Round 4: held equilibrium, range, bounds, `BandsA`

- `held_exists_workersA`, `vote_equilibrium_on_treeA` (**PROVED**):
  all working, every curvature below one, a vote equilibrium under
  the held reading and then plain, with slopes and capital in the
  band when `RangeIn` holds. Facts, gains and continuity are
  ported with an `A` suffix under `VHypTA`; upstream curvature
  above one was spent only in `house_hyp`, `gains_pos` and
  `clm_bestN`, replaced by `house_hypA`, `0 < sigma` with
  `sigma != 1`, and `clm_bestN_below`. No non-worker mix limit,
  no `best_low`.
- `ballot_range_fromA` (**PROVED**): `RangeIn` from the edges,
  composed from `family_range_from` at `full_primA`; the ballot
  may be wider than the economy's own.
- `node_boundsA` (**PROVED**): every vote equilibrium in the band
  has capital, capacity, returns, income, consumption and claims
  bounds at every node, with the pinned floor `cLowA`/`KbA` for a
  working household. The goods cap is hoisted to every node,
  which is what `cons_floor_worker` spends. The floor is positive
  (`nodeBoundsA_floor_pos`), not hollow.
- `bands_sigA`, `bandsA_of_voteBaseA` (**PROVED**): one band
  serves every curvature vector `0 < s j < 1`, `s j ≤ D.sigma j`,
  and at the economy's own curvatures from `VoteBaseA`, all
  working, all `sigma < 1`. `BandsA` carries `VoteBaseA`, all
  working and `0 < sigma < 1` itself; `beta < 1` comes from
  `VoteBaseA`.
- `witness_yearly_half` (**PROVED**): the yearly town
  `yearD` at curvature `1 / 2` for both households, both working,
  one band for every finite tree, applying `bands_sigA` by name.
  An economy witness, not only a utility witness.

## NEGATIVE (round 4)

- `nonworker_floor_zero_NEGATIVE`: dropping `0 < ℓ j`, the pinned
  floor is exactly zero. All working in `BandsA` is load-bearing;
  the non-worker case is OPEN, not silently included.

## Limits

- **PARTIAL.** The finite all-working below-log equilibrium is
  **PROVED** (`BandsA`); the complete loop with no last date
  below log remains **OPEN**. Named open: non-working households
  (floor and equilibrium; the mix limit and owner argument are
  not ported), mixed curvature across log, log itself in this
  route, and the infinite horizon. None is in `BandsA`.
- `interior_best_at_price` and `corner_not_best` remain
  one-period statements at a given price; the equilibrium prices
  are the finite-tree `VoteEq` numbers, with no infinite-horizon
  price claim.
- `discounted_floor` bounds finite sums below. It does not define
  an infinite-horizon value, and gives no upper bound: a plan
  eating without bound has utility without bound (`tendsto_atTop`).
- Households differing in curvature below log are treated
  (`house_hypA`, `exists_bestN_below`, `bands_sigA` are
  per-household). Mixed curvature across log is not: a single
  `delta = 0` cannot serve both sides, and the above-log
  flattening cannot serve below.
- The yearly witness is a finite-tree economy at curvature
  `1 / 2`. No economy below log is shown to have a no-last-date
  outcome here.
-/

namespace CoreBelowLog

open Filter Topology

open CrraGeneralSigma

variable {σ : ℝ}

/-- Utility at zero consumption is finite below log: the floor
value `-1 / (1 - σ)`. -/
theorem u_zero (hσ : σ < 1) : crraUtility σ 0 = -1 / (1 - σ) := by
  unfold crraUtility
  rw [Real.zero_rpow (by linarith : (1 : ℝ) - σ ≠ 0)]
  norm_num

/-- **The floor (PROVED).** Below log, `-1 / (1 - σ)` bounds
utility below at every consumption `x ≥ 0`. -/
theorem floor_le (hσ : σ < 1) {x : ℝ} (hx : 0 ≤ x) :
    -1 / (1 - σ) ≤ crraUtility σ x := by
  have hd : (0 : ℝ) < 1 - σ := by linarith
  have hnn : (0 : ℝ) ≤ x ^ (1 - σ) := Real.rpow_nonneg hx _
  unfold crraUtility
  exact (div_le_div_iff_of_pos_right hd).mpr (by linarith)

/-- The floor is strict at every positive consumption. -/
theorem floor_lt_of_pos (hσ : σ < 1) {x : ℝ} (hx : 0 < x) :
    -1 / (1 - σ) < crraUtility σ x := by
  have hd : (0 : ℝ) < 1 - σ := by linarith
  have hpos : (0 : ℝ) < x ^ (1 - σ) := Real.rpow_pos_of_pos hx _
  unfold crraUtility
  exact (div_lt_div_iff_of_pos_right hd).mpr (by linarith)

/-- The floor is reached only at zero consumption. -/
theorem eq_floor_iff (hσ : σ < 1) {x : ℝ} (hx : 0 ≤ x) :
    crraUtility σ x = -1 / (1 - σ) ↔ x = 0 := by
  constructor
  · intro h
    rcases hx.lt_or_eq with hpos | hzero
    · exact absurd h (ne_of_gt (floor_lt_of_pos hσ hpos))
    · exact hzero.symm
  · intro h
    rw [h, u_zero hσ]

/-- Utility is monotone on all of `x ≥ 0`, corner included. -/
theorem monoOn (hσ : σ < 1) : MonotoneOn (crraUtility σ) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hd : (0 : ℝ) < 1 - σ := by linarith
  have h := Real.rpow_le_rpow hx hxy (by linarith : (0 : ℝ) ≤ 1 - σ)
  unfold crraUtility
  exact (div_le_div_iff_of_pos_right hd).mpr (by linarith)

/-- Utility is strictly monotone on all of `x ≥ 0`. -/
theorem strictMonoOn (hσ : σ < 1) :
    StrictMonoOn (crraUtility σ) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hd : (0 : ℝ) < 1 - σ := by linarith
  have h := Real.rpow_lt_rpow hx hxy hd
  unfold crraUtility
  exact (div_lt_div_iff_of_pos_right hd).mpr (by linarith)

/-- Utility is continuous on all of `x ≥ 0`, corner included.
Above log this holds only on `x > 0`. -/
theorem continuousOn_Ici (hσ : σ < 1) :
    ContinuousOn (crraUtility σ) (Set.Ici 0) := by
  unfold crraUtility
  exact ((continuousOn_id.rpow_const
    fun _ _ => Or.inr (by linarith : (0 : ℝ) ≤ 1 - σ)).sub
    continuousOn_const).div_const _

/-- Utility tends to the finite floor at zero consumption. -/
theorem tendsto_zero_right (hσ : σ < 1) :
    Tendsto (crraUtility σ) (𝓝[>] 0) (𝓝 (-1 / (1 - σ))) := by
  have h : Tendsto (crraUtility σ) (𝓝[Set.Ici 0] 0)
      (𝓝 (crraUtility σ 0)) :=
    (continuousOn_Ici hσ).continuousWithinAt
      (show (0 : ℝ) ∈ Set.Ici 0 by simp)
  rw [u_zero hσ] at h
  exact h.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- **No `crra_bot` analogue (PROVED).** Utility does not fall
without bound as consumption tends to zero. -/
theorem not_tendsto_atBot (hσ : σ < 1) :
    ¬ Tendsto (crraUtility σ) (𝓝[>] 0) atBot := by
  intro h
  obtain ⟨x, hx, hx0⟩ :=
    ((h.eventually (eventually_lt_atBot (-1 / (1 - σ)))).and
      self_mem_nhdsWithin).exists
  exact absurd hx (not_lt.mpr (floor_le hσ hx0.le))

/-- Utility is unbounded above below log. -/
theorem tendsto_atTop (hσ : σ < 1) :
    Tendsto (crraUtility σ) atTop atTop := by
  have hd : (0 : ℝ) < 1 - σ := by linarith
  unfold crraUtility
  exact Filter.Tendsto.atTop_div_const hd
    (tendsto_atTop_add_const_right atTop (-1) (tendsto_rpow_atTop hd))

/-- Utility flattened below a floor, as in the core. -/
noncomputable def flatBelow (σ d c : ℝ) : ℝ := crraUtility σ (max c d)

/-- Flattened utility still has the floor under it. -/
theorem floor_le_flatBelow (hσ : σ < 1) {d : ℝ} (hd : 0 ≤ d) (c : ℝ) :
    -1 / (1 - σ) ≤ flatBelow σ d c :=
  floor_le hσ (le_max_of_le_right hd)

/-- **No `flat_le` analogue (NEGATIVE).** No bound caps flattened
utility below log, at any floor `d`. -/
theorem flatBelow_no_upper_bound (hσ : σ < 1) (d : ℝ) :
    ¬ ∃ B : ℝ, ∀ c : ℝ, flatBelow σ d c ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨c, hc, hcd⟩ :=
    (((tendsto_atTop hσ).eventually (eventually_gt_atTop B)).and
      (eventually_ge_atTop d)).exists
  have hflat : flatBelow σ d c = crraUtility σ c := by
    unfold flatBelow
    rw [max_eq_left hcd]
  exact absurd (hB c) (by rw [hflat]; exact not_le.mpr hc)

/-- **Support at the corner (PROVED, composed).** The
supergradient at interior `c` supports utility at every `x ≥ 0`,
by `CrraGeneralSigma.crra_supergradient_nonneg_domain`. -/
theorem corner_support (hσ0 : 0 < σ) (hσ : σ < 1) {c : ℝ} (hc : 0 < c) :
    ∀ x : ℝ, 0 ≤ x →
      crraUtility σ x ≤ crraUtility σ c + c ^ (-σ) * (x - c) :=
  crra_supergradient_nonneg_domain hσ0 hσ hc

/-- Support read at the corner itself. -/
theorem support_at_zero (hσ0 : 0 < σ) (hσ : σ < 1) {c : ℝ} (hc : 0 < c) :
    crraUtility σ 0 ≤ crraUtility σ c - c ^ (1 - σ) := by
  have h := corner_support hσ0 hσ hc 0 le_rfl
  have hpow : c ^ (-σ) * c = c ^ (1 - σ) := by
    rw [show (1 : ℝ) - σ = -σ + 1 by ring, Real.rpow_add_one hc.ne']
  nlinarith [h, hpow]

/-- At price `c ^ (-σ)` per unit, interior consumption `c` beats
every `x ≥ 0`, corner included. -/
theorem interior_best_at_price (hσ0 : 0 < σ) (hσ : σ < 1) {c : ℝ}
    (hc : 0 < c) :
    ∀ x : ℝ, 0 ≤ x →
      crraUtility σ x - c ^ (-σ) * x ≤ crraUtility σ c - c ^ (-σ) * c := by
  intro x hx
  have h := corner_support hσ0 hσ hc x hx
  linarith

/-- At any finite price per unit, some positive consumption beats
the corner. Price alone never forces zero consumption. -/
theorem corner_not_best (hσ0 : 0 < σ) (hσ : σ < 1) (p : ℝ) :
    ∃ x : ℝ, 0 < x ∧ crraUtility σ 0 < crraUtility σ x - p * x := by
  have hd : (0 : ℝ) < 1 - σ := by linarith
  have hlim : Tendsto (fun x : ℝ => x ^ (-σ) / (1 - σ)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : -σ < 0)).atTop_div_const hd
  obtain ⟨x, hx, hx0⟩ :=
    ((hlim.eventually (eventually_gt_atTop p)).and
      self_mem_nhdsWithin).exists
  have hpow : x ^ (1 - σ) = x ^ (-σ) * x := by
    rw [show (1 : ℝ) - σ = -σ + 1 by ring, Real.rpow_add_one hx0.ne']
  have key : crraUtility σ x - p * x - crraUtility σ 0
      = x * (x ^ (-σ) / (1 - σ) - p) := by
    rw [u_zero hσ]
    unfold crraUtility
    rw [hpow]
    field_simp
    ring
  refine ⟨x, hx0, ?_⟩
  have hpos : (0 : ℝ) < x * (x ^ (-σ) / (1 - σ) - p) :=
    mul_pos hx0 (sub_pos.mpr hx)
  linarith [key, hpos]

/-- **The clamp-floor replacement (PROVED).** Every finite
discounted sum of utilities, over any plan and any horizon, is
bounded below by `(-1 / (1 - σ)) / (1 - β)`, with no floor under
consumption. -/
theorem discounted_floor (hσ : σ < 1) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (c : ℕ → ℝ) (hc : ∀ t, 0 ≤ c t) (N : ℕ) :
    (-1 / (1 - σ)) / (1 - β)
      ≤ ∑ t ∈ Finset.range N, β ^ t * crraUtility σ (c t) := by
  have hfloor : (-1 : ℝ) / (1 - σ) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg (by norm_num)
    linarith
  have hsum : ∑ t ∈ Finset.range N, β ^ t ≤ (1 - β)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hβ hβ1]
    exact (summable_geometric_of_lt_one hβ hβ1).sum_le_tsum
      (Finset.range N) (fun t _ => pow_nonneg hβ t)
  calc (-1 / (1 - σ)) / (1 - β)
      = (-1 / (1 - σ)) * (1 - β)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ (-1 / (1 - σ)) * ∑ t ∈ Finset.range N, β ^ t :=
        mul_le_mul_of_nonpos_left hsum hfloor
    _ = ∑ t ∈ Finset.range N, β ^ t * (-1 / (1 - σ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ ≤ ∑ t ∈ Finset.range N, β ^ t * crraUtility σ (c t) :=
        Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (floor_le hσ (hc t)) (pow_nonneg hβ t)

/-- The patience condition for somebody who never works is
automatic below log. -/
theorem patient_automatic (hσ : σ < 1) {β δ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    β * (1 - δ) ^ (1 - σ) < 1 := by
  have hle : (1 - δ) ^ (1 - σ) ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (by linarith)
  calc β * (1 - δ) ^ (1 - σ) ≤ β * 1 :=
        mul_le_mul_of_nonneg_left hle hβ0.le
    _ = β := mul_one β
    _ < 1 := hβ1

/-- **NEGATIVE.** Dropping `σ < 1` kills the floor: at `σ = 2`
the candidate floor `1` is not a floor, since utility at `x = 1`
is `0`. -/
theorem floor_fails_above_log_NEGATIVE :
    ¬ ∀ x : ℝ, 0 ≤ x → -1 / (1 - (2 : ℝ)) ≤ crraUtility 2 x := by
  intro h
  have h1 := h 1 (by norm_num)
  norm_num [crraUtility] at h1

/-- **Witness.** Curvature `1 / 2`: floor `-2` at zero, strict at
`x = 1` where utility is `0`, support from `c = 1` on all of
`x ≥ 0`, each by the headline named. -/
theorem witness_half :
    crraUtility (1 / 2) 0 = -2
      ∧ (∀ x : ℝ, 0 ≤ x → (-2 : ℝ) ≤ crraUtility (1 / 2) x)
      ∧ crraUtility (1 / 2) 1 = 0
      ∧ ∀ x : ℝ, 0 ≤ x →
          crraUtility (1 / 2) x
            ≤ crraUtility (1 / 2) 1 + (1 : ℝ) ^ (-(1 / 2 : ℝ)) * (x - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := u_zero (σ := (1 / 2 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  · intro x hx
    have h := floor_le (σ := (1 / 2 : ℝ)) (by norm_num) hx
    norm_num at h
    exact h
  · norm_num [crraUtility]
  · exact corner_support (by norm_num) (by norm_num) one_pos

/-! ## Round 2: flat levels, positivity and the floor `cLowA` -/

open Finset
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopCapitalRange CompleteLoopVoteMarket
  CompleteLoopTree CompleteLoopVoteTree CompleteLoopVoteTreeHouse
  CompleteLoopVoteTreeRange CompleteLoopTreeRange CompleteLoopNodeRange
  CompleteLoopVoteTreeBounds CompleteLoopVoteTreeChain
  CoreAnyCurvature CoreLateMeals

/-- **The flat level below log (PROVED properties below).** Utility
flattened at zero consumption. Its value at and below zero is the
floor `-1 / (1 - σ)`, per household, not `0`. -/
noncomputable def flatA (σ c : ℝ) : ℝ := crraUtility σ (max c 0)

theorem flatA_eq_of_nonneg {c : ℝ} (hc : 0 ≤ c) : flatA σ c = crraUtility σ c := by
  unfold flatA; rw [max_eq_left hc]

theorem flatA_of_nonpos (hσ : σ < 1) {c : ℝ} (hc : c ≤ 0) :
    flatA σ c = -1 / (1 - σ) := by
  unfold flatA; rw [max_eq_right hc]; exact u_zero hσ

theorem flatA_floor (hσ : σ < 1) (c : ℝ) : -1 / (1 - σ) ≤ flatA σ c :=
  floor_le hσ (le_max_right c 0)

theorem flatA_continuous (hσ : σ < 1) : Continuous (flatA σ) :=
  (continuousOn_Ici hσ).comp_continuous (continuous_id.max continuous_const)
    fun c => le_max_right c 0

theorem flatA_mono (hσ : σ < 1) : Monotone (flatA σ) := by
  intro x y h
  exact monoOn hσ (show max x 0 ∈ Set.Ici 0 from le_max_right x 0)
    (show max y 0 ∈ Set.Ici 0 from le_max_right y 0) (max_le_max h le_rfl)

theorem flatA_sconc (hσ0 : 0 < σ) (hσ : σ < 1) :
    StrictConcaveOn ℝ (Set.Ici 0) (flatA σ) := by
  have hk : (0 : ℝ) < 1 - σ := by linarith
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h := (Real.strictConcaveOn_rpow (p := 1 - σ) hk (by linarith)).2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [flatA_eq_of_nonneg hx, flatA_eq_of_nonneg hy,
    flatA_eq_of_nonneg (add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy))]
  unfold crraUtility
  rw [show a * ((x ^ (1 - σ) - 1) / (1 - σ)) + b * ((y ^ (1 - σ) - 1) / (1 - σ))
      = (a * x ^ (1 - σ) + b * y ^ (1 - σ) - 1) / (1 - σ) by
    field_simp; linarith [hab]]
  exact (div_lt_div_iff_of_pos_right hk).2 (by linarith [h])

/-- **NEGATIVE.** `uE` pays `0` for eating nothing, strictly above
the true floor below log. It cannot be the flat level here. -/
theorem uE_zero_NEGATIVE (hσ : σ < 1) :
    uE σ 0 = 0 ∧ flatA σ 0 < uE σ 0 := by
  refine ⟨by unfold uE; rw [ite_eq_right (lt_irrefl 0)], ?_⟩
  rw [flatA_of_nonpos hσ le_rfl]
  show -1 / (1 - σ) < uE σ 0
  unfold uE
  rw [ite_eq_right (lt_irrefl 0)]
  exact div_neg_of_neg_of_pos (by norm_num) (by linarith)

/-- **The consumption floor below log.** At a node of weight `w`,
when raising consumption there loses at most `K` per unit of
weighted utility elsewhere, a best plan consumes at least this.
Paid by Inada marginal utility through `corner_support`; `K`
itself is paid in the tree, not here. -/
noncomputable def cLowA (σ w K : ℝ) : ℝ := (w / (2 ^ σ * K)) ^ (1 / σ)

theorem cLowA_pos (_hσ : 0 < σ) {w K : ℝ} (hw : 0 < w) (hK : 0 < K) :
    0 < cLowA σ w K :=
  Real.rpow_pos_of_pos (div_pos hw (mul_pos (Real.rpow_pos_of_pos two_pos σ) hK)) _

/-- **NEGATIVE.** At `K = 0` the floor `cLowA` is zero: an unpinned
loss bound makes the stated floor vacuous, which is why `KbA` is a
formula with a positivity proof, not a free parameter. -/
theorem cLowA_zero_K_NEGATIVE (hσ0 : 0 < σ) {w : ℝ} : cLowA σ w 0 = 0 := by
  unfold cLowA
  rw [mul_zero, div_zero, Real.zero_rpow (one_div_ne_zero hσ0.ne')]

/-- **NEGATIVE.** The old `cLow` points the wrong way below log:
at `σ = 1 / 2` a smaller discounted chance gives a larger value,
so it cannot be a floor that falls with the chance of the node. -/
theorem cLow_fails_below_log_NEGATIVE :
    cLow (1 / 2) (1 / 2) 1 0 (1 / 4) < cLow (1 / 2) (1 / 2) 1 0 (1 / 16) := by
  unfold cLow
  norm_num

section Positivity

variable {Nd : Type*} [Fintype Nd] {π c : Nd → ℝ} {n : Nd}

/-- Weighted utility of a nonnegative finite plan is at least the
total weight times the floor: `discounted_floor` on a tree. -/
theorem uN_floorA (hσ : σ < 1) (hπ : ∀ k, 0 ≤ π k) (hc : ∀ k, 0 ≤ c k) :
    (∑ k, π k) * (-1 / (1 - σ)) ≤ ∑ k, π k * crraUtility σ (c k) := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (floor_le hσ (hc k)) (hπ k)

/-- **Positivity from Inada (PROVED, conditional, non-vacuous form).**
Rivals are restricted by a predicate `P` (in the tree,
`P d := ∃ b, Limits b ∧ d = cN b`); the earlier form quantifying
over every nonnegative consumption plan was vacuous, since utility
is unbounded above below log and no such best plan exists. If at
node `n` consumption can be raised by any small `ε` inside `P` at a
weighted utility loss of at most `K * ε` elsewhere, a best plan
against `P` consumes a positive amount at `n`. The applied form in
the tree is `best_pos_of_safe`, where mixing toward a safe rival
pays the loss bound. Conditional and not spent in rounds 3-4. -/
theorem best_posA (hσ0 : 0 < σ) (hσ : σ < 1) (hπ : 0 < π n) {K : ℝ}
    {P : (Nd → ℝ) → Prop}
    (hc : ∀ k, 0 ≤ c k)
    (hbest : ∀ d : Nd → ℝ, P d → (∀ k, 0 ≤ d k) →
      ∑ k, π k * crraUtility σ (d k) ≤ ∑ k, π k * crraUtility σ (c k))
    (hpert : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ d : Nd → ℝ, P d ∧ (∀ k, 0 ≤ d k) ∧ ε ≤ d n ∧
      (∑ k, π k * crraUtility σ (d k)) - π n * crraUtility σ (d n)
        ≥ (∑ k, π k * crraUtility σ (c k)) - π n * crraUtility σ (c n) - K * ε) :
    0 < c n := by
  rcases (hc n).lt_or_eq with hpos | hzero
  · exact hpos
  exfalso
  have hcn : c n = 0 := hzero.symm
  have hd : (0 : ℝ) < 1 - σ := by linarith
  have hε1ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with x hx
    exact hx
  obtain ⟨ε, hbig, hε1, hε⟩ :=
    (((tendsto_rpow_neg_nhdsGT_zero (by linarith : -σ < 0)).eventually
      (eventually_gt_atTop ((1 - σ) * K / π n))).and
      (hε1ev.and self_mem_nhdsWithin)).exists
  obtain ⟨d, hdP, hd0, hdn, hloss⟩ := hpert ε hε hε1.le
  have hgain : π n * crraUtility σ (d n) ≤ π n * crraUtility σ (c n) + K * ε := by
    have := hbest d hdP hd0
    linarith [hloss]
  rw [hcn, u_zero hσ] at hgain
  have hmono : crraUtility σ ε ≤ crraUtility σ (d n) :=
    monoOn hσ hε.le (le_trans hε.le hdn) hdn
  have huε : crraUtility σ ε = (ε ^ (1 - σ) - 1) / (1 - σ) := rfl
  have hpow : ε ^ (1 - σ) = ε * ε ^ (-σ) := by
    rw [show (1 : ℝ) - σ = -σ + 1 by ring, Real.rpow_add_one hε.ne']
    ring
  have hkey : K * ε < π n * (crraUtility σ ε - (-1 / (1 - σ))) := by
    rw [huε, hpow]
    have h5 : (1 - σ) * K / π n < ε ^ (-σ) := hbig
    rw [div_lt_iff₀ hπ] at h5
    field_simp
    nlinarith [mul_pos hε hπ, h5, hd]
  have h6 : π n * crraUtility σ ε ≤ π n * crraUtility σ (d n) :=
    mul_le_mul_of_nonneg_left hmono hπ.le
  nlinarith [hgain, hkey, h6]

/-- **The floor `cLowA` at a best plan (PROVED, conditional,
non-vacuous form).** Rivals are restricted by a predicate `P` as in
`best_posA`; the earlier unrestricted form was vacuous. If
consumption at `n` can be doubled inside `P` at a weighted utility
loss of at most `K * c n` elsewhere, then `cLowA σ (π n) K ≤ c n`.
The applied uniform floor in the tree is `best_floor_of_safe`,
where `first_order` against the zero-claims rival pins `K` and no
doubling rival is needed. Conditional and not spent in rounds 3-4. -/
theorem best_floorA (hσ0 : 0 < σ) (hσ : σ < 1) (hπ : 0 < π n) {K : ℝ} (hK : 0 < K)
    {P : (Nd → ℝ) → Prop}
    (hcn : 0 < c n)
    (hbest : ∀ d : Nd → ℝ, P d → (∀ k, 0 ≤ d k) →
      ∑ k, π k * crraUtility σ (d k) ≤ ∑ k, π k * crraUtility σ (c k))
    (hpert : ∃ d : Nd → ℝ, P d ∧ (∀ k, 0 ≤ d k) ∧ d n = 2 * c n ∧
      (∑ k, π k * crraUtility σ (d k)) - π n * crraUtility σ (d n)
        ≥ (∑ k, π k * crraUtility σ (c k)) - π n * crraUtility σ (c n) - K * c n) :
    cLowA σ (π n) K ≤ c n := by
  obtain ⟨d, hdP, hd0, hdn, hloss⟩ := hpert
  have hgain : π n * (crraUtility σ (2 * c n) - crraUtility σ (c n)) ≤ K * c n := by
    have := hbest d hdP hd0
    rw [hdn] at hloss
    nlinarith [this, hloss]
  have hsup := corner_support hσ0 hσ (show (0 : ℝ) < 2 * c n by linarith) (c n) hcn.le
  have hgain2 : c n * (2 * c n) ^ (-σ)
      ≤ crraUtility σ (2 * c n) - crraUtility σ (c n) := by linarith [hsup]
  have hpow : c n * (2 * c n) ^ (-σ) = 2 ^ (-σ) * c n ^ (1 - σ) := by
    rw [Real.mul_rpow (by norm_num) hcn.le,
      show (1 : ℝ) - σ = -σ + 1 by ring, Real.rpow_add_one hcn.ne']
    ring
  have hle : π n * (2 ^ (-σ) * c n ^ (1 - σ)) ≤ K * c n :=
    le_trans (mul_le_mul_of_nonneg_left (hpow ▸ hgain2) hπ.le) hgain
  have h2σ : (0 : ℝ) < 2 ^ σ := Real.rpow_pos_of_pos two_pos σ
  have hAE : (2 : ℝ) ^ σ * 2 ^ (-σ) = 1 := by
    rw [← Real.rpow_add two_pos]; simp
  have hBD : c n ^ σ * c n ^ (1 - σ) = c n := by
    rw [← Real.rpow_add hcn, show σ + (1 - σ) = 1 by ring, Real.rpow_one]
  have hprod : (c n ^ σ * (2 ^ σ * K)) * (2 ^ (-σ) * c n ^ (1 - σ)) = K * c n := by
    calc (c n ^ σ * (2 ^ σ * K)) * (2 ^ (-σ) * c n ^ (1 - σ))
        = K * ((2 ^ σ * 2 ^ (-σ)) * (c n ^ σ * c n ^ (1 - σ))) := by ring
      _ = K * c n := by rw [hAE, hBD]; ring
  have hkey : π n / (2 ^ σ * K) ≤ c n ^ σ := by
    rw [div_le_iff₀ (mul_pos h2σ hK)]
    have hmul : π n * (2 ^ (-σ) * c n ^ (1 - σ))
        ≤ (c n ^ σ * (2 ^ σ * K)) * (2 ^ (-σ) * c n ^ (1 - σ)) := by
      rw [hprod]
      exact hle
    exact le_of_mul_le_mul_right hmul
      (mul_pos (Real.rpow_pos_of_pos two_pos (-σ))
        (Real.rpow_pos_of_pos hcn (1 - σ)))
  unfold cLowA
  have h := Real.rpow_le_rpow
    (div_nonneg hπ.le (mul_pos h2σ hK).le) hkey (by positivity : (0 : ℝ) ≤ 1 / σ)
  rwa [← Real.rpow_mul hcn.le, mul_one_div_cancel hσ0.ne', Real.rpow_one] at h

end Positivity

/-! ## Parallel conditions: `BaseA`, `VoteBaseA`, `VHypTA` -/

section Conditions

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **The conditions that do not mention a tree, at any curvature
but log.** Word for word `CompleteLoopVoteTreeRange.Base` with
`sigma_gt_one` replaced by positivity and `sigma != 1`. -/
structure BaseA (D : VData I κ J) (lbar : ℝ) : Prop where
  reg : Regular D.P
  mreg : MktReg D.prod
  top : TopReg D.prod
  β_lt_one : ∀ j, D.P.β j < 1
  σ_pos : ∀ j, 0 < D.σ j
  σ_ne_one : ∀ j, D.σ j ≠ 1
  ℓ_nonneg : ∀ j, 0 ≤ D.ℓ j
  ℓ_sum : ∑ j, D.ℓ j = 1
  δ_pos : 0 < D.P.δ
  δ_lt_one : D.P.δ < 1
  lbar_nonneg : 0 ≤ lbar
  tlo_nonneg : 0 ≤ D.tlo
  tlo_le : D.tlo ≤ D.thi
  thi_le_one : D.thi ≤ 1
  cap_ok : D.thi * lbar < D.prod.α
  wage_ok : (1 - D.tlo) * lbar < D.prod.ω

/-- **All conditions that do not mention a tree, at any curvature
but log.** `VoteBase` with the same replacement. -/
structure VoteBaseA (D : VData I κ J) (lbar : ℝ) : Prop extends BaseA D lbar where
  x0_nonneg : ∀ j, 0 ≤ D.x0 j
  able : ∀ j, 0 < D.ℓ j ∨ 0 < D.x0 j
  x0_sum : ∑ j, D.x0 j = 1
  work_nonneg : ∀ j C K, 0 < C → 0 < K → 0 ≤ D.work j C K
  work_sum : ∀ C K, 0 < C → 0 < K →
    ∑ j, D.work j C K = (1 - D.prod.α - D.prod.γ - D.prod.ω) * D.prod.Y C K
  dc_nonneg : 0 ≤ D.dc
  dc_lt_one : D.dc < 1
  bc_pos : 0 < D.bc
  quota : 1 / 2 ≤ D.rule.quota
  weights_cont : ∀ j, Continuous fun x => D.rule.weights x j

/-- **The standing conditions on a tree, at any curvature but
log.** `VHypT` with the same replacement. -/
structure VHypTA {Nd : Type*} (V : VTree Nd I κ J) (lbar M ch : ℝ) (ψ : Nd → ℝ) : Prop where
  reg : Regular V.P
  mreg : MktReg V.prod
  x0_nonneg : ∀ j, 0 ≤ V.x0 j
  x0_sum : ∑ j, V.x0 j = 1
  work_nonneg : ∀ j C K, 0 < C → 0 < K → 0 ≤ V.work j C K
  work_sum : ∀ C K, 0 < C → 0 < K →
    ∑ j, V.work j C K = (1 - V.prod.α - V.prod.γ - V.prod.ω) * V.prod.Y C K
  σ_pos : ∀ j, 0 < V.σ j
  σ_ne_one : ∀ j, V.σ j ≠ 1
  ℓ_nonneg : ∀ j, 0 ≤ V.ℓ j
  able : ∀ j, 0 < V.ℓ j ∨ 0 < V.x0 j ∧ V.P.δ < 1
  ℓ_sum : ∑ j, V.ℓ j = 1
  δ_nonneg : 0 ≤ V.P.δ
  lam_nonneg : ∀ n, 0 ≤ V.lam n
  lam_le : ∀ n, V.lam n ≤ lbar
  kap_open : ∀ n, V.kap n = 0 ∨ V.kap n = 1
  pr_pos : ∀ n, 0 < V.pr n
  dc_nonneg : 0 ≤ V.dc
  dc_lt_one : V.dc < 1
  bc_pos : 0 < V.bc
  tlo_nonneg : 0 ≤ V.tlo
  tlo_le : V.tlo ≤ V.thi
  thi_le_one : V.thi ≤ 1
  cap_ok : V.thi * lbar < V.prod.α
  wage_ok : (1 - V.tlo) * lbar < V.prod.ω
  quota : 1 / 2 ≤ V.rule.quota
  weights_cont : ∀ j, Continuous fun x => V.rule.weights x j
  K0_le : V.P.K0 ≤ M
  ψ_pos : ∀ n, 0 < ψ n
  ψ_le : ∀ n, ψ n ≤ M
  le_ch : capTot V.P ≤ ch
  demand_ch : V.prod.D M ≤ ch
  cl_pos : ∀ n, 0 < V.cl n
  cl_le : ∀ n, V.cl n ≤ ch
  cl_demand : ∀ n, V.cl n ≤ V.prod.D (ψ n)
  floor_rent : ∀ n C K, cFl V n ≤ C → C ≤ ch → kFl V ψ n ≤ K → K ≤ M →
    V.bc * (V.cl n - (1 - V.dc) * C) ≤ V.prod.rn C K

/-- Above log, the old conditions give the parallel ones. -/
theorem BaseA.of_base {D : VData I κ J} {lbar : ℝ} (b : Base D lbar) : BaseA D lbar where
  reg := b.reg
  mreg := b.mreg
  top := b.top
  β_lt_one := b.β_lt_one
  σ_pos := fun j => one_pos.trans (b.σ_gt_one j)
  σ_ne_one := fun j => (b.σ_gt_one j).ne'
  ℓ_nonneg := b.ℓ_nonneg
  ℓ_sum := b.ℓ_sum
  δ_pos := b.δ_pos
  δ_lt_one := b.δ_lt_one
  lbar_nonneg := b.lbar_nonneg
  tlo_nonneg := b.tlo_nonneg
  tlo_le := b.tlo_le
  thi_le_one := b.thi_le_one
  cap_ok := b.cap_ok
  wage_ok := b.wage_ok

theorem VoteBaseA.of_voteBase {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar) :
    VoteBaseA D lbar where
  toBaseA := BaseA.of_base b.toBase
  x0_nonneg := b.x0_nonneg
  able := b.able
  x0_sum := b.x0_sum
  work_nonneg := b.work_nonneg
  work_sum := b.work_sum
  dc_nonneg := b.dc_nonneg
  dc_lt_one := b.dc_lt_one
  bc_pos := b.bc_pos
  quota := b.quota
  weights_cont := b.weights_cont

/-- Changing curvatures keeps `VoteBaseA`, at any curvature but
log. Composed from `CoreAnyCurvature.sigD`. -/
theorem voteBaseA_sig {D : VData I κ J} {lbar : ℝ} (b : VoteBaseA D lbar)
    {s : I → ℝ} (hs : ∀ j, 0 < s j ∧ s j ≠ 1) : VoteBaseA (sigD D s) lbar :=
  { b with
    σ_pos := fun j => (hs j).1
    σ_ne_one := fun j => (hs j).2 }

/-- **The economy with enough capacity meets `Prim` (PROVED).**
`full_prim` with curvature only positive and not one, which is
all `Prim` ever asked. -/
theorem full_primA {D : VData I κ J} {lbar : ℝ} (b : BaseA D lbar) : Prim (full D) 0 where
  reg :=
    { b.reg with
      α_pos := b.mreg.α_pos
      α_lt_one := by
        show D.prod.α < 1
        linarith [αγ_lt_one b.mreg, b.mreg.γ_pos]
      γ_pos := b.mreg.γ_pos
      γ_lt_one := by
        show D.prod.γ < 1
        linarith [αγ_lt_one b.mreg, b.mreg.α_pos] }
  Y_pos := fun hK => top_pos' b.mreg hK
  Y_mono := fun hK hKK => b.mreg.top_mono hK hKK
  Y_cont := top_cont b.mreg b.top
  Y_anti := fun hK hKK => b.mreg.top_div_anti hK hKK
  σ_pos := b.σ_pos
  σ_ne_one := b.σ_ne_one
  β_lt_one := b.β_lt_one
  δ_nonneg := b.δ_pos.le
  ℓ_nonneg := b.ℓ_nonneg
  ℓ_sum := b.ℓ_sum
  lam_nonneg := fun _ => le_rfl
  lam_le := fun _ => le_rfl
  levy := by
    show D.prod.α + D.prod.γ + 0 < 1
    linarith [αγ_lt_one b.mreg]

/-- **The edges of the range for the votes, below log too
(PROVED).** `votes_edges` composed from
`CompleteLoopNodeRange.fam_edges_exist` through `full_primA`;
curvature enters only through `Prim`. -/
theorem votes_edgesA [Nonempty I] {D : VData I κ J} {lbar q : ℝ} (b : BaseA D lbar)
    (hq : 0 < q) (hq1 : q ≤ 1) (k : ℕ) :
    ∃ m1 M, FamEdges (full D) ((1 - D.topUp) * (D.prod.α - D.thi * lbar))
      (D.prod.ω - (1 - D.tlo) * lbar)
      ((q * (1 - D.P.δ) ^ k) ^ D.prod.g) ((1 - D.P.δ) ^ k) m1 M ∧ m1 ≤ D.P.K0 := by
  have p := full_primA b
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have hd1 : 1 - D.P.δ ≤ 1 := by linarith [b.δ_pos]
  have hs := pow_pos hd k
  have hs1 : (1 - D.P.δ) ^ k ≤ 1 := pow_le_one₀ hd.le hd1
  have ha' : 0 < D.prod.α - D.thi * lbar := by linarith [b.cap_ok]
  have ha : 0 < (1 - D.topUp) * (D.prod.α - D.thi * lbar) :=
    mul_pos (sub_pos.2 D.topUp_ok.2) ha'
  have hw : 0 < D.prod.ω - (1 - D.tlo) * lbar := by linarith [b.wage_ok]
  have haw : (1 - D.topUp) * (D.prod.α - D.thi * lbar)
      + (D.prod.ω - (1 - D.tlo) * lbar) < 1 := by
    have h1 := mul_nonneg (b.tlo_nonneg.trans b.tlo_le) b.lbar_nonneg
    have h2 := mul_nonneg (sub_nonneg.mpr (b.tlo_le.trans b.thi_le_one)) b.lbar_nonneg
    linarith [b.mreg.shares, b.mreg.γ_pos, mul_nonneg D.topUp_ok.1 ha'.le]
  have hqs := mul_pos hq hs
  exact fam_edges_exist p ha hw haw (Real.rpow_pos_of_pos hqs D.prod.g)
    (Real.rpow_le_one hqs.le ((mul_le_of_le_one_left hs.le hq1).trans hs1)
      (b.mreg.γ_pos.le.trans b.mreg.γ_le_g)) hs hs1 b.δ_pos b.δ_lt_one b.top.zero b.top.inf

/-- **One pair of edges for every lower curvature (PROVED).**
`CoreAnyCurvature.edges_sig` with `1 < s j` dropped to `0 < s j`:
once capital is low enough that `β R ≥ 1`, a lower curvature only
makes people want less, below log included. -/
theorem edges_sigA {D : VData I κ J} {lbar a0 w0 η ζ m M : ℝ} (b : BaseA D lbar)
    (ha : 0 < a0) (hη : 0 < η) (e : FamEdges (full D) a0 w0 η ζ m M) :
    ∃ m', 0 < m' ∧ m' ≤ m ∧ ∀ s : I → ℝ, (∀ j, 0 < s j ∧ s j ≤ D.σ j) →
      FamEdges (full (sigD D s)) a0 w0 η ζ m' M := by
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have h1 : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ∀ j, 1 ≤ D.P.β j * (a0 * (η * D.prod.top k) / k + (1 - D.P.δ)) := by
    refine eventually_all.2 fun j => ?_
    have hβ := b.reg.β_pos j
    filter_upwards [b.top.zero.eventually_ge_atTop (1 / (D.P.β j * (a0 * η)))] with k hk
    rw [div_le_iff₀ (mul_pos hβ (mul_pos ha hη))] at hk
    have : D.P.β j * (a0 * (η * D.prod.top k) / k)
        = D.prod.top k / k * (D.P.β j * (a0 * η)) := by ring
    rw [mul_add, this]
    linarith [mul_pos hβ hd]
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have hε0 : (0 : ℝ) < ε := hε
  have hm' : 0 < min m (ε / 2) := lt_min e.m_pos (half_pos hε0)
  refine ⟨min m (ε / 2), hm', min_le_left _ _, fun s hs => ?_⟩
  have e' := e.lower hm' (min_le_left _ _)
  have hw : ∀ j k, 0 < k → k ≤ min m (ε / 2) →
      want (full (sigD D s)) a0 η j k ≤ want (full D) a0 η j k :=
    fun j k hk hkm => by
      have hX := hsub ⟨hk, (hkm.trans (min_le_right _ _)).trans_lt (half_lt_self hε0)⟩ j
      have hf : 0 ≤ fY (full D) k :=
        add_nonneg ((full_primA b).Y_pos hk).le (mul_nonneg hd.le hk.le)
      refine div_le_div_of_nonneg_left hf (Real.rpow_pos_of_pos (one_pos.trans_le hX) _) ?_
      exact Real.rpow_le_rpow_of_exponent_le hX
        (one_div_le_one_div_of_le (hs j).1 (hs j).2)
  exact ⟨hm', e'.m_le, e'.le_M, e'.top,
    fun k hk hkm => (add_le_add le_rfl (Finset.sum_le_sum fun j _ => hw j k hk hkm)).trans
      (e'.drift k hk hkm),
    fun j k hk hkm => (hw j k hk hkm).trans (e'.hold_own j k hk hkm),
    fun j k hk hkm => (hw j k hk hkm).trans (e'.hold_wage j k hk hkm)⟩

end Conditions

/-! ## Standing conditions and the household problem below log -/

section Tree

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable {Nd : Type*} [Fintype Nd] [DecidableEq Nd]

/-- **The standing conditions on a tree (PROVED)**, from
`VoteBaseA` and four constants: `hyp_of_base` with curvature only
positive and not one. -/
theorem hyp_of_baseA {V : VTree Nd I κ J} {lbar m0 M c ch : ℝ} {k : ℕ}
    (b : VoteBaseA V.toVData lbar) (t : TreeOK V.tr V.lam V.kap V.pr lbar k)
    (hcl : V.cl = fun _ => c) (hm : 0 < m0) (hmK : m0 ≤ V.P.K0) (hKM : V.P.K0 ≤ M)
    (hc0 : 0 < c) (hcT : c ≤ capTot V.P) (hTch : capTot V.P ≤ ch)
    (hDch : V.prod.D M ≤ ch) (hcD : c ≤ V.prod.D m0)
    (hrent : ∀ C K, c ≤ C → m0 ≤ K → V.bc * (c - (1 - V.dc) * C) ≤ V.prod.rn C K) :
    VHypTA V lbar M ch (fun _ => m0) where
  reg := b.reg
  mreg := b.mreg
  x0_nonneg := b.x0_nonneg
  x0_sum := b.x0_sum
  work_nonneg := b.work_nonneg
  work_sum := b.work_sum
  σ_pos := b.σ_pos
  σ_ne_one := b.σ_ne_one
  ℓ_nonneg := b.ℓ_nonneg
  able := fun j => (b.able j).imp_right fun hj => ⟨hj, b.δ_lt_one⟩
  ℓ_sum := b.ℓ_sum
  δ_nonneg := b.δ_pos.le
  lam_nonneg := t.lam_nonneg
  lam_le := t.lam_le
  kap_open := t.open_or
  pr_pos := t.pr_pos
  dc_nonneg := b.dc_nonneg
  dc_lt_one := b.dc_lt_one
  bc_pos := b.bc_pos
  tlo_nonneg := b.tlo_nonneg
  tlo_le := b.tlo_le
  thi_le_one := b.thi_le_one
  cap_ok := b.cap_ok
  wage_ok := b.wage_ok
  quota := b.quota
  weights_cont := b.weights_cont
  K0_le := hKM
  ψ_pos := fun _ => hm
  ψ_le := fun _ => hmK.trans hKM
  le_ch := hTch
  demand_ch := hDch
  cl_pos := fun n => by rw [hcl]; exact hc0
  cl_le := fun n => by rw [hcl]; exact hcT.trans hTch
  cl_demand := fun n => by rw [hcl]; exact hcD
  floor_rent := fun n C K hC _ hK _ => by
    rw [hcl]
    refine hrent C K ?_ ?_
    · refine le_trans ?_ hC
      unfold cFl
      rcases V.tr.par n with _ | i
      · exact hcT
      · show c ≤ V.cl i
        rw [hcl]
    · refine le_trans ?_ hK
      unfold kFl
      rcases V.tr.par n with _ | i
      · exact hmK
      · exact le_rfl

omit [DecidableEq Nd] in
/-- **The households' problem is well posed below log (PROVED)**
when every household works and every curvature is below one: one
least income serves every reading on the box, with flat level
zero. The `floor` field of `NHyp` is `Or.inl rfl`; no flattening
above log, no `exists_low`, no upper bound on utility is used.
Per-household flat levels are `flatA (V.σ j)`, value
`-1 / (1 - V.σ j)` at zero. -/
theorem house_hypA {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
    (h : VHypTA V lbar M ch ψ) (hσ : ∀ j, V.σ j < 1) (hℓ : ∀ j, 0 < V.ℓ j) :
    ∃ ybar : ℝ, 0 < ybar ∧
      (∀ j n, ybar ≤ V.lab j n * ((V.prod.ω - (1 - V.tlo) * lbar)
        * V.prod.Y (cFl V n) (kFl V ψ n))) ∧
      NHyp (frame V fun j => flatA (V.σ j)) 0 0 ybar := by
  have hkFl : ∀ n, 0 < kFl V ψ n := fun n => by
    unfold kFl
    rcases V.tr.par n with _ | m
    · exact h.reg.K0_pos
    · exact h.ψ_pos m
  have hcFl : ∀ n, 0 < cFl V n := fun n => by
    unfold cFl
    rcases V.tr.par n with _ | m
    · exact capTot_pos h.reg
    · exact h.cl_pos m
  obtain ⟨ybar, hy0, hy⟩ := CompleteLoopTreeRange.exists_pos_le
    (fun q : I × Nd => V.lab q.1 q.2 * ((V.prod.ω - (1 - V.tlo) * lbar)
      * V.prod.Y (cFl V q.2) (kFl V ψ q.2))) fun q =>
      mul_pos (lab_pos (hℓ q.1) q.2) (mul_pos (sub_pos.mpr h.wage_ok)
        (h.mreg.Y_pos (hcFl q.2) (hkFl q.2)))
  refine ⟨ybar, hy0, fun j n => hy (j, n), ?_⟩
  exact
    { π_pos := fun j n => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n)
      u_cont := fun j => flatA_continuous (hσ j)
      u_mono := fun j => flatA_mono (hσ j)
      u_sconc := fun j => flatA_sconc (h.σ_pos j) (hσ j)
      δ_nonneg := le_rfl
      δ_le := hy0.le
      ybar_pos := hy0
      floor := Or.inl rfl
      K0_nonneg := h.reg.K0_pos.le
      F0_nonneg := fun j => mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
      F0_sum := by
        show ∑ j, V.x0 j * V.P.K0 = V.P.K0
        rw [← Finset.sum_mul, h.x0_sum, one_mul]
      κ_nonneg := fun n => by
        show 0 ≤ V.kap n
        rcases h.kap_open n with e | e <;> rw [e]
        exact zero_le_one
      κ_le := fun n => by
        show V.kap n ≤ 1
        rcases h.kap_open n with e | e <;> rw [e]
        exact zero_le_one
      dep_nonneg := h.δ_nonneg
      dep_le := h.reg.δ_le_one }

omit [DecidableEq Nd] in
/-- **A best plan at given numbers below log (PROVED, PARTIAL).**
At returns and incomes in the range, each household has a best
plan in saved fractions for the flat-level utility `flatA`, and
it consumes at least zero everywhere. Composed from
`house_hypA`, `CompleteLoopVoteTreeHouse.num_hyp` and
`CompleteLoopTree.exists_best`/`best_floor` at `δ = 0`.
Converting consumption at least zero into the positive
consumption `BestN` asks for is `clm_bestN_below` below, by the
safe rival; this flat-level form alone is not spendable. -/
theorem exists_bestA_flat {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
    (h : VHypTA V lbar M ch ψ) (hσ : ∀ j, V.σ j < 1) (hℓ : ∀ j, 0 < V.ℓ j)
    {r : Nd → ℝ} {y : I → Nd → ℝ} {Rb Yb : ℝ} (hRb : 0 ≤ Rb) (hYb : 0 ≤ Yb)
    (hr : ∀ n, 0 ≤ r n ∧ r n ≤ Rb)
    (hy : ∀ j n, V.lab j n * ((V.prod.ω - (1 - V.tlo) * lbar)
        * V.prod.Y (cFl V n) (kFl V ψ n)) ≤ y j n)
    (hyb : ∀ n, ∑ j, y j n ≤ Yb) (S : Nd → ℝ) (hS : S ∈ CBox (topM (frame V fun j => flatA (V.σ j)) Rb Yb))
    (j : I) :
    ∃ s ∈ Frac, (∀ s' ∈ Frac,
        val (atNum (frame V fun j => flatA (V.σ j)) r y) S j s'
          ≤ val (atNum (frame V fun j => flatA (V.σ j)) r y) S j s) ∧
      ∀ n, 0 ≤ cns (atNum (frame V fun j => flatA (V.σ j)) r y) S j s n := by
  obtain ⟨ybar, hy0, hybar, H⟩ := house_hypA h hσ hℓ
  have hp : (r, y) ∈ Num Nd I ybar Rb Yb :=
    ⟨hr, fun j n => (hybar j n).trans (hy j n), hyb⟩
  have HT := num_hyp H hp hRb hYb
  obtain ⟨s, hs, hmax⟩ := CompleteLoopTree.exists_best HT S j
  exact ⟨s, hs, hmax, fun n => CompleteLoopTree.best_floor HT hS j hs hmax n⟩

/-- **The pinned loss bound below log.** For a working household,
`KbA` is the `K` of `best_floor_of_safe` at the goods cap `gTop`
and income floor `low = V.lq * yLow`: the floor
`cLowA σ π (KbA .. j)` is
`(π * (1 - β) * low / gTop ^ (1 - σ)) ^ (1 / σ)`, which carries
the income term and vanishes as `low` does. A free `Kb` parameter,
as first stated, was hollow: with `Kb ≤ 0` the floor is vacuous
(`cLowA_zero_K_NEGATIVE`), and without the income term it is false
for a household with little labour. -/
noncomputable def KbA (V : VTree Nd I κ J) (lbar m0 c M : ℝ) (j : I) : ℝ :=
  gTop V.toVData M ^ (1 - V.σ j)
    / (2 ^ (V.σ j) * (1 - V.P.β j) * (V.lq * yLow V.toVData lbar m0 c j))

omit [Fintype Nd] [DecidableEq Nd] in
/-- The pinned bound is positive for a working household at a
positive goods cap and patience below one. -/
theorem KbA_pos {V : VTree Nd I κ J} {lbar m0 c M : ℝ} {j : I}
    (hg : 0 < gTop V.toVData M) (hβ : V.P.β j < 1) (hlq : 0 < V.lq)
    (hy : 0 < yLow V.toVData lbar m0 c j) :
    0 < KbA V lbar m0 c M j :=
  div_pos (Real.rpow_pos_of_pos hg _)
    (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (sub_pos.mpr hβ))
      (mul_pos hlq hy))

/-- **Bounds at a node below log**, `NodeBounds` with `cLowA` and
the pinned `KbA` in place of `cLow`. The consumption floor is
stated only for working households, and is proved and positive
only where `0 < V.ℓ j` and `0 < V.σ j < 1` with `β j < 1`
(`cons_floor_worker`, `nodeBoundsA_floor_pos`); at `ℓ j = 0` the
floor is zero (`nonworker_floor_zero_NEGATIVE`) and a
non-worker's floor is OPEN. The structure itself does not carry
the curvature hypothesis: `node_boundsA` proves it in an
equilibrium under `∀ j, V.σ j < 1`. -/
structure NodeBoundsA (V : VTree Nd I κ J) (lbar m0 M c ch : ℝ)
    (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) : Prop where
  capital : m0 ≤ kN V plain z n ∧ kN V plain z n ≤ M
  capacity : c ≤ cap V z n ∧ cap V z n ≤ ch
  returns : 0 ≤ (nums V plain z).1 n ∧ (nums V plain z).1 n ≤ RbV V m0 M
  income : ∀ j, V.lq * yLow V.toVData lbar m0 c j ≤ (nums V plain z).2 j n ∧
    (nums V plain z).2 j n ≤ YbV V M
  consumption : ∀ j, (0 < V.ℓ j →
      cLowA (V.σ j) (V.P.β j ^ V.tr.rank n * V.pr n) (KbA V lbar m0 c M j)
        ≤ cons V z a j n) ∧ cons V z a j n ≤ gTop V.toVData M
  claims : ∀ j, 0 ≤ a j n ∧ a j n ≤ gTop V.toVData M

universe u

/-- **Constants that serve every tree below log**, `Bands` with
`VHypTA` and `NodeBoundsA`, at the same universe as `Bands`. It
carries its own hypotheses: `VoteBaseA D lbar` (so `β < 1`,
`0 < σ`, `σ ≠ 1` and the standing conditions are paid, not
supplied from outside), every household working, and every
curvature `0 < σ < 1`. Proved by `bands_sigA` and
`bandsA_of_voteBaseA`. The non-worker, mixed curvature across
log, log itself and infinite-horizon forms are OPEN and are not
this statement. -/
def BandsA (D : VData I κ J) (lbar : ℝ) (k : ℕ) (m0 M c cT ch : ℝ) :
    Prop :=
  VoteBaseA D lbar ∧ (∀ j, 0 < D.ℓ j) ∧
    (∀ j, 0 < D.σ j ∧ D.σ j < 1) ∧
    0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧ c ≤ cT ∧
    (∀ j, 0 < yLow D lbar m0 c j) ∧
    ∀ (Nd : Type u) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J),
      V.toVData = D →
      V.cl = (fun _ => cT) → TreeOK V.tr V.lam V.kap V.pr lbar k →
      ∑ n ∈ Finset.univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1 →
      VHypTA V lbar M ch (fun _ => m0) ∧
      (∃ z a, VoteEq V plain z a ∧ Slopes V plain z a ∧
        ∀ n, Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      ∀ z a, VoteEq V plain z a →
        (∀ n, Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) →
        ∀ n, NodeBoundsA V lbar m0 M c ch z a n

/-- **One band of edges and standing conditions for all lower
curvatures (PROVED).** Constants chosen once serve every
curvature vector `s` with `0 < s j ∧ s j ≠ 1 ∧ s j ≤ D.σ j`,
below log included, for the capital edges at `m` and at `m0`
and for `VHypTA` on every tree at the `Bands` universe
`Type u`. It returns `m ≤ D.P.K0`, `m0 = m * (1 - D.P.δ) ^ k`,
`cT = q * D.prod.D m0` and `q * D.prod.D m0 ≤ capTot D.P`,
which `bands_sigA` spends for the range and the bounds. -/
theorem bands_sigA_hyp [Nonempty I] {D : VData I κ J} {lbar : ℝ}
    (b : VoteBaseA D lbar) (k : ℕ) :
    ∃ m0 M c cT ch q m, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧ c ≤ cT ∧
      0 < q ∧ q ≤ 1 ∧ 0 < m ∧ m0 = m * (1 - D.P.δ) ^ k ∧ m ≤ D.P.K0 ∧
      cT = q * D.prod.D m0 ∧ q * D.prod.D m0 ≤ capTot D.P ∧
      ∀ s : I → ℝ, (∀ j, 0 < s j ∧ s j ≠ 1 ∧ s j ≤ D.σ j) →
        FamEdges (full (sigD D s))
          ((1 - D.topUp) * (D.prod.α - D.thi * lbar))
          (D.prod.ω - (1 - D.tlo) * lbar)
          ((q * (1 - D.P.δ) ^ k) ^ D.prod.g)
          ((1 - D.P.δ) ^ k) m M ∧
        FamEdges (full (sigD D s))
          ((1 - D.topUp) * (D.prod.α - D.thi * lbar))
          (D.prod.ω - (1 - D.tlo) * lbar)
          ((q * (1 - D.P.δ) ^ k) ^ D.prod.g)
          ((1 - D.P.δ) ^ k) m0 M ∧
        ∀ (Nd : Type u) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J),
          V.toVData = sigD D s → V.cl = (fun _ => cT) →
          TreeOK V.tr V.lam V.kap V.pr lbar k →
          VHypTA V lbar M ch (fun _ => m0) := by
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have hs := pow_pos hd k
  have hs1 : (1 - D.P.δ) ^ k ≤ 1 := pow_le_one₀ hd.le (by linarith [b.δ_pos])
  have hK0 := b.reg.K0_pos
  have hD0 := b.mreg.D_pos hK0
  have hct := capTot_pos b.reg
  obtain ⟨q0, h1, h2, hq⟩ :=
    CompleteLoopVoteTreeChain.floor_share b.mreg b.dc_nonneg b.dc_lt_one b.bc_pos
  set q := min q0 (capTot D.P / D.prod.D D.P.K0) with hqd
  have hq0 : 0 < q := lt_min h1 (div_pos hct hD0)
  have hq1 : q ≤ 1 := (min_le_left _ _).trans h2
  obtain ⟨m1, M, e1, h4'⟩ := votes_edgesA b.toBaseA hq0 hq1 k
  obtain ⟨m, h3, hmm, e⟩ := edges_sigA b.toBaseA
    (mul_pos (sub_pos.2 D.topUp_ok.2) (sub_pos.2 b.cap_ok))
    (Real.rpow_pos_of_pos (mul_pos hq0 hs) D.prod.g) e1
  have h4 := hmm.trans h4'
  have h5 := e1.le_M
  set m0 := m * (1 - D.P.δ) ^ k with hm0
  have hm : 0 < m0 := mul_pos h3 hs
  have hmK : m0 ≤ D.P.K0 := (mul_le_of_le_one_right h3.le hs1).trans h4
  have hDm := b.mreg.D_pos hm
  set c := q * D.prod.D m0 with hc
  have hc0 : 0 < c := mul_pos hq0 hDm
  have hcq : c ≤ q0 * D.prod.D m0 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hDm.le
  obtain ⟨hcD, hrent⟩ := hq m0 hm c hc0 hcq
  have hcT : c ≤ capTot D.P := by
    have h6 := mul_le_mul_of_nonneg_left (b.mreg.D_mono hm hmK) hq0.le
    have h7 := mul_le_mul_of_nonneg_right
      (min_le_right q0 (capTot D.P / D.prod.D D.P.K0)) hD0.le
    rw [div_mul_cancel₀ _ hD0.ne'] at h7
    exact h6.trans h7
  have hcm : 0 < min c (capTot D.P) := lt_min hc0 hct
  refine ⟨m0, M, min c (capTot D.P), c, max (capTot D.P) (D.prod.D M), q, m,
    hm, hmK, h5, hcm, min_le_left _ _, hq0, hq1, h3, hm0, h4, hc,
    by rw [← hc]; exact hcT,
    fun s hs' => ⟨e s (fun j => ⟨(hs' j).1, (hs' j).2.2⟩), ?_,
      fun Nd _ _ V hV hcl t => ?_⟩⟩
  · have he := e s (fun j => ⟨(hs' j).1, (hs' j).2.2⟩)
    have hlower := he.lower hm (by
      rw [hm0]
      exact mul_le_of_le_one_right h3.le hs1)
    exact hlower
  · have bV : VoteBaseA V.toVData lbar :=
      hV ▸ voteBaseA_sig b (fun j => ⟨(hs' j).1, (hs' j).2.1⟩)
    obtain ⟨D', tr, lam, kap, pr, cl, lq, lab, lo', hi', rl, keep⟩ := V
    obtain rfl : D' = _ := hV
    set V : VTree Nd I κ J := ⟨sigD D s, tr, lam, kap, pr, cl, lq, lab, lo', hi', rl, keep⟩
      with hVd
    exact hyp_of_baseA bV t hcl hm hmK h5 hc0 hcT (le_max_left _ _) (le_max_right _ _)
      hcD hrent

end Tree

/-- **Witness, round 2.** Curvature `1 / 2`: the flat level at
zero is `-2`, not `0`; at one it is `0`; and the floor
`cLowA (1 / 2) 1 1` is `1 / 2`, each by the headline named. -/
theorem witness_round2 :
    flatA (1 / 2) 0 = -2 ∧ flatA (1 / 2) 1 = 0 ∧ cLowA (1 / 2) 1 1 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := flatA_of_nonpos (σ := (1 / 2 : ℝ)) (by norm_num) le_rfl
    norm_num at h
    exact h
  · rw [flatA_eq_of_nonneg zero_le_one]
    norm_num [crraUtility]
  · unfold cLowA
    norm_num
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

/-! ## Round 3: the safe rival pays for positivity and the floor

The perturbation loss bound `K` of round 2 is not paid by a subtree
perturbation. It is paid by mixing toward a safe rival plan inside
`Limits` that consumes at least `low > 0` at every node (in the tree,
the zero-claims plan, consuming at least its income). At a node where
the best plan eats nothing, mixing in weight `ε` of the safe rival
gains order `ε ^ (1 - σ)` there, by the utility floor at the corner,
while the chord bound below says every other node loses at most
order `ε`. Below log `1 - σ > 0`, so the gain wins for small `ε`.
No return cap and no depreciation slack are spent. -/

section SafeRival

variable {Nd I : Type*} [Fintype Nd] {E : TreeEcon Nd I} {r : Nd → ℝ}
  {y : I → Nd → ℝ} {j : I} {a b : Nd → ℝ} {low : ℝ}

/-- **The chord bound (PROVED)**, from `flatA_sconc`: utility of a mix
is at least the mix of utilities, corner included. -/
theorem crra_chord (hσ0 : 0 < σ) (hσ : σ < 1) {x z ε : ℝ} (hx : 0 ≤ x)
    (hz : 0 ≤ z) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - ε) * crraUtility σ x + ε * crraUtility σ z
      ≤ crraUtility σ ((1 - ε) * x + ε * z) := by
  have h := (flatA_sconc hσ0 hσ).concaveOn.2 (Set.mem_Ici.mpr hx)
    (Set.mem_Ici.mpr hz) (sub_nonneg.mpr hε1) hε0 (by ring)
  simp only [smul_eq_mul] at h
  rw [flatA_eq_of_nonneg hx, flatA_eq_of_nonneg hz,
    flatA_eq_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hε1) hx)
      (mul_nonneg hε0 hz))] at h
  exact h

omit [Fintype Nd] in
/-- Consumption of a mixed plan is the mix of consumptions, composed
from `CompleteLoopVoteTreeHouse.cN_mix`. -/
theorem cN_mix_eq (ε : ℝ) (n : Nd) :
    cN E r y j (fun m => a m + ε * (b m - a m)) n
      = (1 - ε) * cN E r y j a n + ε * cN E r y j b n := by
  rw [cN_mix]
  unfold dir cN
  ring

/-- **Mixing loses at most the chord, plus the excess at one node
(PROVED).** The value of the mix is at least the chord value plus
the excess over the chord at node `n0`. -/
theorem mix_lower (hσ0 : 0 < σ) (hσ : σ < 1) (hπ : ∀ n, 0 < E.π j n)
    (hc : ∀ n, 0 ≤ cN E r y j a n) (hb : ∀ n, 0 ≤ cN E r y j b n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n0 : Nd) :
    (1 - ε) * uN E σ r y j a + ε * uN E σ r y j b
        + E.π j n0 * (crraUtility σ
            (cN E r y j (fun m => a m + ε * (b m - a m)) n0)
          - ((1 - ε) * crraUtility σ (cN E r y j a n0)
            + ε * crraUtility σ (cN E r y j b n0)))
      ≤ uN E σ r y j (fun m => a m + ε * (b m - a m)) := by
  set d : Nd → ℝ := fun m => a m + ε * (b m - a m) with hd
  have hterm : ∀ n, 0 ≤ E.π j n * (crraUtility σ (cN E r y j d n)
      - ((1 - ε) * crraUtility σ (cN E r y j a n)
        + ε * crraUtility σ (cN E r y j b n))) := fun n => by
    rw [hd, cN_mix_eq]
    exact mul_nonneg (hπ n).le (sub_nonneg.mpr
      (crra_chord hσ0 hσ (hc n) (hb n) hε0 hε1))
  have hsingle := Finset.single_le_sum (f := fun n => E.π j n
      * (crraUtility σ (cN E r y j d n)
        - ((1 - ε) * crraUtility σ (cN E r y j a n)
          + ε * crraUtility σ (cN E r y j b n))))
    (fun n _ => hterm n) (Finset.mem_univ n0)
  have hdiff : (∑ n, E.π j n * (crraUtility σ (cN E r y j d n)
        - ((1 - ε) * crraUtility σ (cN E r y j a n)
          + ε * crraUtility σ (cN E r y j b n))))
      = uN E σ r y j d - ((1 - ε) * uN E σ r y j a + ε * uN E σ r y j b) := by
    unfold uN
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  linarith [hsingle, hdiff.le]

/-- **Positivity from a safe rival (PROVED).** A plan best among
plans inside `Limits` consuming at least zero, when some plan inside
`Limits` consumes at least `low > 0` everywhere, consumes a positive
amount at every node. The loss bound is paid by the chord bound and
the utility floor; no supplied `K` remains. -/
theorem best_pos_of_safe (hσ0 : 0 < σ) (hσ : σ < 1) (hπ : ∀ n, 0 < E.π j n)
    (ha : Limits E j a) (hc : ∀ n, 0 ≤ cN E r y j a n)
    (hb : Limits E j b) (hlow0 : 0 < low)
    (hlow : ∀ n, low ≤ cN E r y j b n)
    (hbest : ∀ d : Nd → ℝ, Limits E j d → (∀ n, 0 ≤ cN E r y j d n) →
      uN E σ r y j d ≤ uN E σ r y j a) (n0 : Nd) :
    0 < cN E r y j a n0 := by
  rcases (hc n0).lt_or_eq with hpos | hzero
  · exact hpos
  exfalso
  have hcn : cN E r y j a n0 = 0 := hzero.symm
  have hd1 : (0 : ℝ) < 1 - σ := by linarith
  set Δ : ℝ := uN E σ r y j b - uN E σ r y j a with hΔ
  have hT : (0 : ℝ) < min (1 / 2)
      ((E.π j n0 * low ^ (1 - σ) / (2 * (1 - σ))) / (|Δ| + 1)) :=
    lt_min (by norm_num) (div_pos (div_pos (mul_pos (hπ n0)
      (Real.rpow_pos_of_pos hlow0 _)) (mul_pos two_pos hd1))
      (by positivity))
  have hlim : Tendsto (fun ε : ℝ => ε ^ σ) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 σ (Or.inr hσ0.le)).tendsto
    rw [Real.zero_rpow hσ0.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hε1ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 := by
    filter_upwards [nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx
    exact hx
  obtain ⟨ε, ⟨hεσ, hε1⟩, hε⟩ :=
    (((hlim.eventually (Iio_mem_nhds hT)).and hε1ev).and
      self_mem_nhdsWithin).exists
  have hεσ2 : ε ^ σ ≤ 1 / 2 := (hεσ.trans_le (min_le_left _ _)).le
  have hεσ3 : ε ^ σ
      < (E.π j n0 * low ^ (1 - σ) / (2 * (1 - σ))) / (|Δ| + 1) :=
    hεσ.trans_le (min_le_right _ _)
  set d : Nd → ℝ := fun m => a m + ε * (b m - a m) with hd
  have hdlim : Limits E j d := limits_mix ha hb hε.le hε1.le
  have hdc : ∀ n, 0 ≤ cN E r y j d n := fun n => by
    rw [hd, cN_mix_eq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε1.le) (hc n))
      (mul_nonneg hε.le (hlow0.le.trans (hlow n)))
  have hbestd := hbest d hdlim hdc
  have hmix := mix_lower (a := a) (b := b) hσ0 hσ hπ hc
    (fun n => hlow0.le.trans (hlow n)) hε.le hε1.le n0
  -- the excess over the chord at the zero node
  set z : ℝ := cN E r y j b n0 with hz
  have hzlow : low ≤ z := hlow n0
  have hcd : cN E r y j d n0 = ε * z := by
    rw [hd, cN_mix_eq, hcn]
    ring
  have hexact : crraUtility σ (ε * z)
      = (1 - ε) * crraUtility σ 0 + ε * crraUtility σ z
        + (ε ^ (1 - σ) - ε) * z ^ (1 - σ) / (1 - σ) := by
    unfold crraUtility
    rw [Real.mul_rpow hε.le (hlow0.le.trans hzlow),
      Real.zero_rpow (by linarith : (1 : ℝ) - σ ≠ 0)]
    field_simp
    ring
  have hpow : ε ^ (1 - σ) * ε ^ σ = ε := by
    rw [← Real.rpow_add hε, show (1 : ℝ) - σ + σ = 1 by ring, Real.rpow_one]
  have hexcess : low ^ (1 - σ) * ε ^ (1 - σ) / (2 * (1 - σ))
      ≤ crraUtility σ (cN E r y j d n0)
        - ((1 - ε) * crraUtility σ (cN E r y j a n0)
          + ε * crraUtility σ (cN E r y j b n0)) := by
    rw [hcd, hcn, hexact]
    have h1 : (1 / 2) * low ^ (1 - σ) ≤ (1 - ε ^ σ) * z ^ (1 - σ) :=
      mul_le_mul (by linarith) (Real.rpow_le_rpow hlow0.le hzlow hd1.le)
        (Real.rpow_nonneg hlow0.le _) (by linarith [Real.rpow_nonneg hε.le σ])
    have h2 : ε ^ (1 - σ) * ((1 / 2) * low ^ (1 - σ))
        ≤ (ε ^ (1 - σ) - ε) * z ^ (1 - σ) := by
      have he : (ε ^ (1 - σ) - ε) * z ^ (1 - σ)
          = ε ^ (1 - σ) * ((1 - ε ^ σ) * z ^ (1 - σ)) := by
        linear_combination z ^ (1 - σ) * hpow
      rw [he]
      exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hε.le _)
    rw [div_le_iff₀ (mul_pos two_pos hd1)]
    have h3 : (ε ^ (1 - σ) - ε) * z ^ (1 - σ) / (1 - σ) * (2 * (1 - σ))
        = 2 * ((ε ^ (1 - σ) - ε) * z ^ (1 - σ)) := by
      field_simp
    rw [show (1 - ε) * crraUtility σ 0 + ε * crraUtility σ z
        + (ε ^ (1 - σ) - ε) * z ^ (1 - σ) / (1 - σ)
        - ((1 - ε) * crraUtility σ 0 + ε * crraUtility σ z)
        = (ε ^ (1 - σ) - ε) * z ^ (1 - σ) / (1 - σ) by ring, h3]
    nlinarith [h2]
  -- the excess beats the linear loss for the chosen ε
  have hkey : ε * (|Δ| + 1)
      < (E.π j n0 * low ^ (1 - σ) / (2 * (1 - σ))) * ε ^ (1 - σ) := by
    have h1 : ε ^ σ * (|Δ| + 1)
        < E.π j n0 * low ^ (1 - σ) / (2 * (1 - σ)) := by
      rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < |Δ| + 1)] at hεσ3
    have h2 := mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hε (1 - σ))
    have he : ε ^ (1 - σ) * (ε ^ σ * (|Δ| + 1)) = ε * (|Δ| + 1) := by
      rw [← mul_assoc, hpow]
    rw [he] at h2
    have he2 : (E.π j n0 * low ^ (1 - σ) / (2 * (1 - σ))) * ε ^ (1 - σ)
        = ε ^ (1 - σ) * (E.π j n0 * low ^ (1 - σ) / (2 * (1 - σ))) := by ring
    rw [he2]
    exact h2
  have hπexcess : ε * (|Δ| + 1)
      < E.π j n0 * (low ^ (1 - σ) * ε ^ (1 - σ) / (2 * (1 - σ))) := by
    have he : E.π j n0 * (low ^ (1 - σ) * ε ^ (1 - σ) / (2 * (1 - σ)))
        = (E.π j n0 * low ^ (1 - σ) / (2 * (1 - σ))) * ε ^ (1 - σ) := by
      field_simp
    rw [he]
    exact hkey
  rw [hd, ← hz] at hexcess
  have hπexcess2 := mul_le_mul_of_nonneg_left hexcess (hπ n0).le
  rw [hd] at hbestd
  have hΔge : -(ε * |Δ|) ≤ ε * Δ := by
    have h1 := mul_le_mul_of_nonneg_left (neg_abs_le Δ) hε.le
    linarith [h1]
  have hchord : (1 - ε) * uN E σ r y j a + ε * uN E σ r y j b
      = uN E σ r y j a + ε * Δ := by rw [hΔ]; ring
  linarith [hbestd, hmix, hπexcess, hπexcess2, hΔge, hε, hchord.le]

end SafeRival

section BestBelow

variable {Nd I : Type*} [Fintype Nd] [Fintype I] {E : TreeEcon Nd I}
  {r : Nd → ℝ} {y : I → Nd → ℝ} {j : I} {a : Nd → ℝ}

omit [Fintype Nd] [Fintype I] in
/-- Claims brought into a node under the zero plan are never negative. -/
theorem ain_zero_nonneg (hF : 0 ≤ E.F0 j) (n : Nd) :
    0 ≤ ain E j (0 : Nd → ℝ) n := by
  unfold ain
  rcases E.tr.par n with _ | m
  · exact hF
  · exact le_rfl

omit [Fintype Nd] [Fintype I] in
/-- **The zero-claims plan keeps the limits (PROVED)**, closed nodes
included, when depreciation is at most one. -/
theorem limits_zero (hF : 0 ≤ E.F0 j) (hdep : E.dep ≤ 1) :
    Limits E j (0 : Nd → ℝ) :=
  fun n => ⟨le_rfl, fun _ => mul_nonneg (sub_nonneg.mpr hdep)
    (ain_zero_nonneg hF n)⟩

omit [Fintype Nd] [Fintype I] in
/-- **The zero-claims plan consumes at least its income (PROVED)** at
nonnegative returns. This is the safe rival: `low` is the income
floor, paid by wages, not by utility. -/
theorem cN_zero_ge (hF : 0 ≤ E.F0 j) {ybar : ℝ} (hr : 0 ≤ r n)
    (hy : ybar ≤ y j n) : ybar ≤ cN E r y j (0 : Nd → ℝ) n := by
  unfold cN
  simp only [Pi.zero_apply, sub_zero]
  linarith [mul_nonneg hr (ain_zero_nonneg hF n), hy]

omit [Fintype Nd] [Fintype I] in
/-- A feasible plan keeps the limits, with no positivity needed:
at a closed node the cap is at most the undepreciated claims. -/
theorem limits_of_feasible (_hκ : ∀ n, E.κ n = 0 ∨ E.κ n = 1)
    (h : Feasible (atNum E r y) 0 j a) : Limits E j a :=
  fun n => ⟨(h n).1, fun hk => by
    have h2 := (h n).2
    show a n ≤ (1 - E.dep) * ain E j a n
    have h3 : a n ≤ min (E.κ n * (r n * ain E j a n + y j n)
        + (1 - E.κ n) * (1 - E.dep) * ain E j a n)
        (r n * ain E j a n + y j n) := h2
    rw [hk] at h3
    have h4 := le_trans h3 (min_le_left _ _)
    simpa using h4⟩

omit [Fintype Nd] [Fintype I] in
/-- A plan inside the limits consuming at least zero is feasible,
with no positivity needed. -/
theorem feasible_of_limits_nonneg (hκ : ∀ n, E.κ n = 0 ∨ E.κ n = 1)
    (hb : Limits E j a) (hc : ∀ n, 0 ≤ cN E r y j a n) :
    Feasible (atNum E r y) 0 j a :=
  fun n => ⟨(hb n).1, by
    have hwealth : a n ≤ r n * ain E j a n + y j n := by
      have h1 := hc n
      unfold cN at h1
      linarith
    show a n ≤ min (E.κ n * (r n * ain E j a n + y j n)
        + (1 - E.κ n) * (1 - E.dep) * ain E j a n)
        (r n * ain E j a n + y j n)
    rcases hκ n with hk | hk
    · rw [hk]
      refine le_min ?_ hwealth
      simpa using (hb n).2 hk
    · rw [hk]
      simpa using hwealth⟩

omit [Fintype I] in
/-- With flat level at zero, the value in fractions is the true
expected utility at every plan consuming at least zero, because
`flatA` is utility itself there. -/
theorem valA_flatA_eq_uN {τ : I → ℝ} (hu : E.u j = flatA (τ j))
    (hc : ∀ n, 0 ≤ cN E r y j a n) :
    valA (atNum E r y) 0 j a = uN E (τ j) r y j a := by
  unfold valA uN
  refine Finset.sum_congr rfl fun n _ => ?_
  show E.π j n * E.u j (cnsA (atNum E r y) 0 j a n) = _
  rw [cN_eq, hu, flatA_eq_of_nonneg (hc n)]

/-- **The best plan below log is a `BestN` plan (PROVED).** The
`clm_bestN` analogue at flat level zero: under `NHyp` with
`δ = 0`, flat levels `flatA`, every curvature below one, and numbers
in the range, the best claims consume a positive amount at every
node and are best for true utility among plans inside `Limits`.
Positivity is `best_pos_of_safe` with the zero-claims rival, whose
consumption is at least the income floor `ybar > 0`. Upstream
`clm_bestN` needs `δ > 0`; below log the floor in utility replaces
it. -/
theorem clm_bestN_below {τ : I → ℝ} {ybar Rb Yb : ℝ}
    (H : NHyp E 0 0 ybar) (hτ0 : ∀ j, 0 < τ j) (hτ1 : ∀ j, τ j < 1)
    (hu : ∀ j, E.u j = flatA (τ j))
    (hκ : ∀ n, E.κ n = 0 ∨ E.κ n = 1)
    (hp : (r, y) ∈ Num Nd I ybar Rb Yb) (hRb : 0 ≤ Rb) (hYb : 0 ≤ Yb)
    (j : I) :
    BestN E (τ j) r y j (clm H.u_cont (r, y) j) := by
  have hc : ∀ n, 0 ≤ cN E r y j (clm H.u_cont (r, y) j) n :=
    clm_floor H hp hRb hYb j
  have hlim : Limits E j (clm H.u_cont (r, y) j) :=
    limits_of_feasible hκ (clm_feas H hp hRb hYb j)
  have hbest : ∀ d : Nd → ℝ, Limits E j d →
      (∀ n, 0 ≤ cN E r y j d n) →
      uN E (τ j) r y j d ≤ uN E (τ j) r y j (clm H.u_cont (r, y) j) := by
    intro d hd hdc
    have h1 := clm_best (p := (r, y)) H j (feasible_of_limits_nonneg hκ hd hdc)
    rw [valA_flatA_eq_uN (hu j) hdc, valA_flatA_eq_uN (hu j) hc] at h1
    exact h1
  have hpos : ∀ n, 0 < cN E r y j (clm H.u_cont (r, y) j) n :=
    fun n => best_pos_of_safe (hτ0 j) (hτ1 j) (H.π_pos j) hlim hc
      (limits_zero (H.F0_nonneg j) H.dep_le) H.ybar_pos
      (fun n => cN_zero_ge (H.F0_nonneg j) (hp.1 n).1 (hp.2.1 j n))
      hbest n
  exact ⟨hlim, hpos, fun d hd hdc => hbest d hd fun n => (hdc n).le⟩

end BestBelow

section TreeBest

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable {Nd : Type*} [Fintype Nd] [DecidableEq Nd]

omit [DecidableEq Nd] in
/-- **A `BestN` plan at given numbers below log (PROVED).** Under
`VHypTA`, every curvature below one and every household working, at
returns and incomes in the range each household has a plan that is
best for true utility inside `Limits` and consumes a positive amount
at every node: the `best` field shape of `VoteEq`, at given numbers.
Composed from `house_hypA` and `clm_bestN_below`. The held
equilibrium that produces the numbers is not proved here. -/
theorem exists_bestN_below {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
    (h : VHypTA V lbar M ch ψ) (hσ : ∀ j, V.σ j < 1) (hℓ : ∀ j, 0 < V.ℓ j)
    {r : Nd → ℝ} {y : I → Nd → ℝ} {Rb Yb : ℝ} (hRb : 0 ≤ Rb) (hYb : 0 ≤ Yb)
    (hr : ∀ n, 0 ≤ r n ∧ r n ≤ Rb)
    (hy : ∀ j n, V.lab j n * ((V.prod.ω - (1 - V.tlo) * lbar)
        * V.prod.Y (cFl V n) (kFl V ψ n)) ≤ y j n)
    (hyb : ∀ n, ∑ j, y j n ≤ Yb) (j : I) :
    ∃ a, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) r y j a ∧
      ∀ n, 0 < cN (frame V fun j => crraUtility (V.σ j)) r y j a n := by
  obtain ⟨ybar, hy0, hybar, H⟩ := house_hypA h hσ hℓ
  have hp : (r, y) ∈ Num Nd I ybar Rb Yb :=
    ⟨hr, fun j n => (hybar j n).trans (hy j n), hyb⟩
  have hBest := clm_bestN_below H (fun j => h.σ_pos j) hσ (fun _ => rfl)
    h.kap_open hp hRb hYb j
  exact ⟨clm H.u_cont (r, y) j, hBest, hBest.2.1⟩

end TreeBest

section FloorBelow

variable {Nd I : Type*} [Fintype Nd] {E : TreeEcon Nd I} {r : Nd → ℝ}
  {y : I → Nd → ℝ} {j : I} {a b : Nd → ℝ} {β low cap : ℝ}

/-- **The uniform consumption floor below log (PROVED), with `K`
pinned.** At a `BestN` plan, against a safe rival inside `Limits`
consuming at least `low > 0` everywhere, with consumption at most
`cap` everywhere and discounted chances summing to at most
`1 / (1 - β)`, consumption at `n0` is at least
`cLowA σ (π n0) (cap ^ (1 - σ) / (2 ^ σ * (1 - β) * low))`.
Paid by `CompleteLoopVoteTreeHouse.first_order`, which needs only
`0 < σ`, `σ ≠ 1`: the first-order sum against the safe rival bounds
`π n0 * low * c n0 ^ (-σ)` by `cap ^ (1 - σ) / (1 - β)`, where
`1 - σ > 0` is what bounds `c ^ (1 - σ)` above by the goods cap.
Return caps and depreciation slack are not spent. -/
theorem best_floor_of_safe (hσ0 : 0 < σ) (hσ : σ < 1)
    (hπ : ∀ n, 0 < E.π j n) (hβ : β < 1)
    (hsum : ∑ n, E.π j n ≤ 1 / (1 - β))
    (hBest : BestN E σ r y j a) (hb : Limits E j b)
    (hlow0 : 0 < low) (hlow : ∀ n, low ≤ cN E r y j b n)
    (hcap0 : 0 < cap) (hcap : ∀ n, cN E r y j a n ≤ cap) (n0 : Nd) :
    cLowA σ (E.π j n0) (cap ^ (1 - σ) / (2 ^ σ * (1 - β) * low))
      ≤ cN E r y j a n0 := by
  have hca : ∀ n, 0 < cN E r y j a n := hBest.2.1
  have hfo := first_order hσ0 hσ.ne hπ hBest hb
  have hdir : ∀ n, dir E r j a b n = cN E r y j b n - cN E r y j a n :=
    fun n => by unfold dir cN; ring
  have h1 : (∑ n, E.π j n * (cN E r y j a n ^ (-σ) * cN E r y j b n))
      ≤ ∑ n, E.π j n * (cN E r y j a n ^ (-σ) * cN E r y j a n) := by
    have h2 : (∑ n, E.π j n * (cN E r y j a n ^ (-σ) * dir E r j a b n))
        = (∑ n, E.π j n * (cN E r y j a n ^ (-σ) * cN E r y j b n))
          - ∑ n, E.π j n * (cN E r y j a n ^ (-σ) * cN E r y j a n) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by rw [hdir n]; ring
    linarith [hfo, h2.le]
  have h2 : (∑ n, E.π j n * (cN E r y j a n ^ (-σ) * cN E r y j a n))
      = ∑ n, E.π j n * cN E r y j a n ^ (1 - σ) :=
    Finset.sum_congr rfl fun n _ => by
      have hpow : cN E r y j a n ^ (1 - σ)
          = cN E r y j a n ^ (-σ) * cN E r y j a n := by
        rw [show (1 : ℝ) - σ = -σ + 1 by ring,
          Real.rpow_add_one (hca n).ne']
      rw [hpow]
  have h3 : (∑ n, E.π j n * cN E r y j a n ^ (1 - σ))
      ≤ cap ^ (1 - σ) / (1 - β) := by
    have h4 : (∑ n, E.π j n * cN E r y j a n ^ (1 - σ))
        ≤ (∑ n, E.π j n) * cap ^ (1 - σ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hca n).le (hcap n) (by linarith)) (hπ n).le
    have h5 : (∑ n, E.π j n) * cap ^ (1 - σ)
        ≤ (1 / (1 - β)) * cap ^ (1 - σ) :=
      mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hcap0.le _)
    have h6 : (1 / (1 - β)) * cap ^ (1 - σ) = cap ^ (1 - σ) / (1 - β) := by
      field_simp
    linarith [h4, h5, h6.le]
  have hsingle : E.π j n0 * (cN E r y j a n0 ^ (-σ) * cN E r y j b n0)
      ≤ ∑ n, E.π j n * (cN E r y j a n ^ (-σ) * cN E r y j b n) :=
    Finset.single_le_sum (f := fun n => E.π j n
        * (cN E r y j a n ^ (-σ) * cN E r y j b n))
      (fun n _ => mul_nonneg (hπ n).le (mul_nonneg
        (Real.rpow_nonneg (hca n).le _) (hlow0.le.trans (hlow n))))
      (Finset.mem_univ n0)
  have hlowterm : E.π j n0 * low * cN E r y j a n0 ^ (-σ)
      ≤ E.π j n0 * (cN E r y j a n0 ^ (-σ) * cN E r y j b n0) := by
    have h7 : low * cN E r y j a n0 ^ (-σ)
        ≤ cN E r y j a n0 ^ (-σ) * cN E r y j b n0 := by
      rw [mul_comm low]
      exact mul_le_mul_of_nonneg_left (hlow n0)
        (Real.rpow_nonneg (hca n0).le _)
    calc E.π j n0 * low * cN E r y j a n0 ^ (-σ)
        = E.π j n0 * (low * cN E r y j a n0 ^ (-σ)) := by ring
      _ ≤ E.π j n0 * (cN E r y j a n0 ^ (-σ) * cN E r y j b n0) :=
          mul_le_mul_of_nonneg_left h7 (hπ n0).le
  have hkey : E.π j n0 * low * cN E r y j a n0 ^ (-σ)
      ≤ cap ^ (1 - σ) / (1 - β) := by
    linarith [hlowterm, hsingle, h1, h2.le, h3]
  -- solve for consumption
  set x : ℝ := cN E r y j a n0 with hx
  have hx0 : 0 < x := hca n0
  have hK : (0 : ℝ) < cap ^ (1 - σ) / (2 ^ σ * (1 - β) * low) :=
    div_pos (Real.rpow_pos_of_pos hcap0 _)
      (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos σ) (sub_pos.mpr hβ))
        hlow0)
  have hkey2 : E.π j n0 * ((1 - β) * low) ≤ x ^ σ * cap ^ (1 - σ) := by
    have h8 := mul_le_mul_of_nonneg_right hkey
      (mul_nonneg (sub_nonneg.mpr hβ.le) (Real.rpow_nonneg hx0.le σ))
    have hpow : x ^ (-σ) * x ^ σ = 1 := by
      rw [← Real.rpow_add hx0, show -σ + σ = (0 : ℝ) by ring, Real.rpow_zero]
    have he1 : E.π j n0 * low * x ^ (-σ) * ((1 - β) * x ^ σ)
        = E.π j n0 * ((1 - β) * low) := by
      have : E.π j n0 * low * x ^ (-σ) * ((1 - β) * x ^ σ)
          = (E.π j n0 * ((1 - β) * low)) * (x ^ (-σ) * x ^ σ) := by ring
      rw [this, hpow, mul_one]
    have he2 : cap ^ (1 - σ) / (1 - β) * ((1 - β) * x ^ σ)
        = x ^ σ * cap ^ (1 - σ) := by
      field_simp
    rw [he1, he2] at h8
    exact h8
  have hkey3 : E.π j n0 / (2 ^ σ * (cap ^ (1 - σ) / (2 ^ σ * (1 - β) * low)))
      ≤ x ^ σ := by
    rw [div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos two_pos σ) hK)]
    have he : x ^ σ * (2 ^ σ * (cap ^ (1 - σ) / (2 ^ σ * (1 - β) * low)))
        = (x ^ σ * cap ^ (1 - σ)) / ((1 - β) * low) := by
      field_simp
    rw [he, le_div_iff₀ (mul_pos (sub_pos.mpr hβ) hlow0)]
    linarith [hkey2]
  unfold cLowA
  have h9 := Real.rpow_le_rpow
    (div_nonneg (hπ n0).le (mul_pos (Real.rpow_pos_of_pos two_pos σ) hK).le)
    hkey3 (by positivity : (0 : ℝ) ≤ 1 / σ)
  rwa [← Real.rpow_mul hx0.le, mul_one_div_cancel hσ0.ne', Real.rpow_one] at h9

end FloorBelow

section ConsFloor

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable {Nd : Type*} [Fintype Nd] [DecidableEq Nd]

/-- **The consumption floor of a working household in an equilibrium
(PROVED).** In a vote equilibrium, given the income floor, nonnegative
returns, the goods cap on consumption, and the chance accounting,
a working household below log consumes at least
`cLowA (V.σ j) (β ^ rank * pr) (KbA V lbar m0 c M j)` at every node:
the consumption field of `NodeBoundsA`, proved from its other
fields' bounds. Composed from `best_floor_of_safe` with the
zero-claims rival and `weights_le`. -/
theorem cons_floor_worker {V : VTree Nd I κ J} {lbar M ch m0 c : ℝ} {ψ : Nd → ℝ}
    (h : VHypTA V lbar M ch ψ) {z : Plan Nd} {a : I → Nd → ℝ}
    (hv : VoteEq V plain z a) (hm0 : 0 < m0) (hc : 0 < c) (j : I)
    (hℓ : 0 < V.ℓ j) (hσj : V.σ j < 1) (hβ1 : V.P.β j < 1)
    (hinc : ∀ n, V.lq * yLow V.toVData lbar m0 c j ≤ (nums V plain z).2 j n)
    (hr : ∀ n, 0 ≤ (nums V plain z).1 n)
    (hcap : ∀ n, cons V z a j n ≤ gTop V.toVData M)
    (hsum : ∀ n, (∃ k, V.tr.par k = some n) →
      ∑ k ∈ Finset.univ.filter (fun k => V.tr.par k = some n), V.pr k = V.pr n)
    (hroot : ∑ n ∈ Finset.univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1)
    (n : Nd) :
    cLowA (V.σ j) (V.P.β j ^ V.tr.rank n * V.pr n) (KbA V lbar m0 c M j)
      ≤ cons V z a j n := by
  have hyLow : 0 < yLow V.toVData lbar m0 c j :=
    mul_pos hℓ (mul_pos (sub_pos.mpr h.wage_ok) (h.mreg.Y_pos hc hm0))
  have hF : (0 : ℝ) ≤ V.x0 j * V.P.K0 :=
    mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
  exact best_floor_of_safe (h.σ_pos j) hσj
    (fun n => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n)) hβ1
    (weights_le (h.reg.β_pos j) hβ1 h.pr_pos hsum hroot)
    (hv.best j) (limits_zero hF h.reg.δ_le_one)
    (mul_pos V.keep.lq_pos hyLow)
    (fun n => cN_zero_ge hF (hr n) (hinc n))
    ((hv.best j).2.1 n |>.trans_le (hcap n)) hcap n

end ConsFloor

/-- **NEGATIVE: no income, no positivity.** Dropping the income
floor `low > 0` kills `best_pos_of_safe`: the lone household with
no income and no claims is best at the zero plan and consumes
nothing. Positivity is paid by income, not by utility alone. -/
theorem no_income_no_positivity_NEGATIVE :
    Limits lone () (0 : Fin 2 → ℝ)
      ∧ (∀ n, 0 ≤ cN lone (0 : Fin 2 → ℝ) (0 : Unit → Fin 2 → ℝ) ()
          (0 : Fin 2 → ℝ) n)
      ∧ (∀ d : Fin 2 → ℝ, Limits lone () d →
          (∀ n, 0 ≤ cN lone (0 : Fin 2 → ℝ) (0 : Unit → Fin 2 → ℝ) () d n) →
          uN lone (1 / 2) (0 : Fin 2 → ℝ) (0 : Unit → Fin 2 → ℝ) () d
            ≤ uN lone (1 / 2) (0 : Fin 2 → ℝ) (0 : Unit → Fin 2 → ℝ) ()
              (0 : Fin 2 → ℝ))
      ∧ ¬ 0 < cN lone (0 : Fin 2 → ℝ) (0 : Unit → Fin 2 → ℝ) ()
          (0 : Fin 2 → ℝ) 0 := by
  have hcN : ∀ (d : Fin 2 → ℝ) (n : Fin 2),
      cN lone (0 : Fin 2 → ℝ) (0 : Unit → Fin 2 → ℝ) () d n = -d n := by
    intro d n
    unfold cN
    simp
  refine ⟨fun n => ⟨le_rfl, fun hk => absurd hk one_ne_zero⟩,
    fun n => by rw [hcN]; simp, fun d hd hdc => ?_, by rw [hcN]; simp⟩
  have hd0 : ∀ n, d n = 0 := fun n =>
    le_antisymm (by have h1 := hdc n; rw [hcN] at h1; linarith) (hd n).1
  have : d = 0 := funext hd0
  rw [this]

/-- **Witness, round 3.** The lone household at curvature `1 / 2`,
return zero, income one at both dates: the zero plan is best, and
`best_pos_of_safe` and `best_floor_of_safe`, applied by name with
the zero-claims safe rival at `low = 1`, give positivity and the
pinned floor at the first date. -/
theorem witness_round3 :
    0 < cN lone (fun _ => 0) (fun _ _ => 1) () (0 : Fin 2 → ℝ) 0
      ∧ cLowA (1 / 2) (lone.π () 0)
          ((1 : ℝ) ^ ((1 : ℝ) - 1 / 2) / (2 ^ (1 / 2 : ℝ) * (1 - 1 / 2) * 1))
        ≤ cN lone (fun _ => 0) (fun _ _ => 1) () (0 : Fin 2 → ℝ) 0 := by
  have hcN : ∀ (d : Fin 2 → ℝ) (n : Fin 2),
      cN lone (fun _ => 0) (fun _ _ => 1) () d n = 1 - d n := by
    intro d n
    unfold cN
    simp
  have hπ : ∀ n, 0 < lone.π () n := by
    intro n
    fin_cases n <;> norm_num [lone]
  have hlim : Limits lone () (0 : Fin 2 → ℝ) :=
    fun n => ⟨le_rfl, fun hk => absurd hk one_ne_zero⟩
  have hbest : ∀ d : Fin 2 → ℝ, Limits lone () d →
      (∀ n, 0 ≤ cN lone (fun _ => 0) (fun _ _ => 1) () d n) →
      uN lone (1 / 2) (fun _ => 0) (fun _ _ => 1) () d
        ≤ uN lone (1 / 2) (fun _ => 0) (fun _ _ => 1) () (0 : Fin 2 → ℝ) := by
    intro d hd hdc
    unfold uN
    refine Finset.sum_le_sum fun n _ => ?_
    rw [hcN d n, hcN 0 n]
    simp only [Pi.zero_apply, sub_zero]
    exact mul_le_mul_of_nonneg_left
      (monoOn (σ := (1 / 2 : ℝ)) (by norm_num) (by
        have h1 := hdc n
        rw [hcN] at h1
        exact h1) (Set.mem_Ici.mpr zero_le_one) (by linarith [(hd n).1])) (hπ n).le
  have hpos : ∀ n, 0 < cN lone (fun _ => 0) (fun _ _ => 1) ()
      (0 : Fin 2 → ℝ) n :=
    fun n => best_pos_of_safe (by norm_num) (by norm_num) hπ hlim
      (fun n => by rw [hcN]; simp) hlim one_pos
      (fun n => by rw [hcN]; simp) hbest n
  refine ⟨hpos 0, ?_⟩
  have hsum : ∑ n, lone.π () n ≤ 1 / (1 - 1 / 2) := by
    rw [Fin.sum_univ_two]
    norm_num [lone]
  exact best_floor_of_safe (by norm_num) (by norm_num) hπ (by norm_num)
    hsum ⟨hlim, hpos, fun d hd hdc => hbest d hd fun n => (hdc n).le⟩
    hlim one_pos (fun n => by rw [hcN]; simp) one_pos
    (fun n => by rw [hcN]; simp) 0


/-! ## Round 4: held equilibrium, range, bounds and `BandsA` below log

All working, every curvature `0 < σ < 1`. The non-worker mix limit
and `best_low` are not used. Facts, gains and continuity are ported
with an `A` suffix because their upstream forms take `VHypT`, whose
`σ_gt_one` field is false here; the only places curvature above one
was spent upstream were `house_hyp`, `gains_pos` and `clm_bestN`,
replaced by `house_hypA`, `0 < σ` and `σ ≠ 1` from `VHypTA`, and
`clm_bestN_below`, whose positivity is the safe rival, not
`clm_floor`. -/

section Round4

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable {Nd : Type*} [Fintype Nd] [DecidableEq Nd]

section FactsA


variable {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}
  (h : VHypTA V lbar M ch ψ)
include h

omit [Fintype Nd] [DecidableEq Nd] in
theorem lab_nonnegA (j : I) (n : Nd) : 0 ≤ V.lab j n :=
  (mul_nonneg V.keep.lq_pos.le (h.ℓ_nonneg j)).trans (V.keep.lab_low j n)

omit [Fintype Nd] [DecidableEq Nd] h in
/-- Whoever has some labour has some at every node. -/
theorem lab_posA {j : I} (hj : 0 < V.ℓ j) (n : Nd) : 0 < V.lab j n :=
  (mul_pos V.keep.lq_pos hj).trans_le (V.keep.lab_low j n)

omit [Fintype Nd] [DecidableEq Nd] in
theorem M_posA : 0 < M := h.reg.K0_pos.trans_le h.K0_le

omit [Fintype Nd] [DecidableEq Nd] in
theorem hold_memA (n : Nd) (x : ℝ) : ψ n ≤ hold ψ M n x ∧ hold ψ M n x ≤ M :=
  ⟨le_max_left _ _, max_le (h.ψ_le n) (min_le_right _ _)⟩

omit [Fintype Nd] [DecidableEq Nd] in
theorem hold_posA (n : Nd) (x : ℝ) : 0 < hold ψ M n x := (h.ψ_pos n).trans_le (hold_memA h n x).1

omit [Fintype Nd] [DecidableEq Nd] in
theorem kFl_posA (n : Nd) : 0 < kFl V ψ n := by
  unfold kFl
  rcases V.tr.par n with _ | m
  · exact h.reg.K0_pos
  · exact h.ψ_pos m

omit [Fintype Nd] [DecidableEq Nd] in
theorem cFl_posA (n : Nd) : 0 < cFl V n := by
  unfold cFl
  rcases V.tr.par n with _ | m
  · exact capTot_pos h.reg
  · exact h.cl_pos m

omit [Fintype Nd] [DecidableEq Nd] in
theorem kN_memA (z : Plan Nd) (n : Nd) :
    kFl V ψ n ≤ kN V (hold ψ M) z n ∧ kN V (hold ψ M) z n ≤ M := by
  unfold kN kFl
  rcases V.tr.par n with _ | m
  · exact ⟨le_rfl, h.K0_le⟩
  · exact hold_memA h m _

omit [Fintype Nd] [DecidableEq Nd] in
theorem kN_posA (z : Plan Nd) (n : Nd) : 0 < kN V (hold ψ M) z n :=
  (kFl_posA h n).trans_le (kN_memA h z n).1

omit [Fintype Nd] [DecidableEq Nd] in
theorem lbar_nonnegA [Nonempty Nd] : 0 ≤ lbar := by
  obtain ⟨n⟩ := (inferInstance : Nonempty Nd)
  exact (h.lam_nonneg n).trans (h.lam_le n)

variable {z : Plan Nd} (hz : z ∈ ZBox V MM ch)
include hz

omit [Fintype Nd] [DecidableEq Nd] in
theorem cap_memA (n : Nd) : cFl V n ≤ cap V z n ∧ cap V z n ≤ ch := by
  unfold cap cFl
  rcases V.tr.par n with _ | m
  · exact ⟨le_rfl, h.le_ch⟩
  · exact (hz m).2.1

omit [Fintype Nd] [DecidableEq Nd] in
theorem cap_posA (n : Nd) : 0 < cap V z n := (cFl_posA h n).trans_le (cap_memA h hz n).1

omit [Fintype Nd] [DecidableEq Nd] in
theorem yN_posA (n : Nd) : 0 < yN V (hold ψ M) z n :=
  h.mreg.Y_pos (cap_posA h hz n) (kN_posA h z n)

omit [Fintype Nd] [DecidableEq Nd] in
theorem split_posA (n : Nd) : V.prod.α - V.thi * lbar ≤ V.prod.α - z n 2 * V.lam n ∧
    V.prod.ω - (1 - V.tlo) * lbar ≤ V.prod.ω - (1 - z n 2) * V.lam n ∧
    0 < V.prod.α - z n 2 * V.lam n ∧ 0 < V.prod.ω - (1 - z n 2) * V.lam n := by
  have hτ : z n 2 ∈ Set.Icc V.tlo V.thi :=
    ⟨(V.keep.lo_ge n).trans (hz n).2.2.1.1, (hz n).2.2.1.2.trans (V.keep.hi_le n)⟩
  have hl := h.lam_nonneg n
  have hl' := h.lam_le n
  have hthi := h.thi_le_one
  have h0 : 0 ≤ V.thi := h.tlo_nonneg.trans h.tlo_le
  have h1 : z n 2 * V.lam n ≤ V.thi * lbar := mul_le_mul hτ.2 hl' hl h0
  have h2 : (1 - z n 2) * V.lam n ≤ (1 - V.tlo) * lbar :=
    mul_le_mul (by linarith [hτ.1]) hl' hl (by linarith [h.tlo_le])
  exact ⟨by linarith, by linarith, by linarith [h.cap_ok], by linarith [h.wage_ok]⟩

omit [Fintype Nd] [DecidableEq Nd] in
theorem rnN_boundsA (n : Nd) : 0 ≤ rnN V (hold ψ M) z n ∧
    rnN V (hold ψ M) z n ≤ V.prod.γ * yN V (hold ψ M) z n :=
  ⟨h.mreg.rn_nonneg (cap_posA h hz n) (kN_posA h z n), rn_le h.mreg (cap_posA h hz n) (kN_posA h z n)⟩

omit [Fintype Nd] [DecidableEq Nd] in
theorem topUpN_nonnegA (n : Nd) : 0 ≤ topUpN V (hold ψ M) z n := by
  exact mul_nonneg V.topUp_ok.1 (mul_nonneg (le_max_left _ _) (yN_posA h hz n).le)

omit [Fintype Nd] [DecidableEq Nd] in
/-- The part of what claims earn that stays theirs, whatever is built and whatever the split. -/
theorem topUp_leA (n : Nd) : (1 - V.topUp) * (V.prod.α - V.thi * lbar) * yN V (hold ψ M) z n
    ≤ (V.prod.α - z n 2 * V.lam n) * yN V (hold ψ M) z n - topUpN V (hold ψ M) z n := by
  have h1 := mul_le_mul_of_nonneg_left (h.lam_le n) (h.tlo_nonneg.trans h.tlo_le)
  have h2 := mul_le_mul_of_nonneg_right ((hz n).2.2.1.2.trans (V.keep.hi_le n)) (h.lam_nonneg n)
  have h3 := mul_le_mul_of_nonneg_left (show V.prod.α - V.thi * lbar ≤ V.prod.α - V.thi * V.lam n by linarith)
    (sub_nonneg.2 V.topUp_ok.2.le)
  have h5 : max 0 (V.prod.α - V.lam n) ≤ V.prod.α - V.thi * V.lam n :=
    max_le (by linarith [h.cap_ok]) (by linarith [mul_le_mul_of_nonneg_right h.thi_le_one (h.lam_nonneg n)])
  have h6 := mul_le_mul_of_nonneg_left h5 V.topUp_ok.1
  have h4 := mul_le_mul_of_nonneg_right (show (1 - V.topUp) * (V.prod.α - V.thi * lbar)
      ≤ V.prod.α - z n 2 * V.lam n - V.topUp * max 0 (V.prod.α - V.lam n) by linarith) (yN_posA h hz n).le
  unfold topUpN
  linarith

omit hz [Fintype Nd] [DecidableEq Nd] in
theorem baseN_nonnegA (z : Plan Nd) (n : Nd) : 0 ≤ baseN V z n :=
  mul_nonneg h.bc_pos.le (le_max_left _ _)

omit [Fintype Nd] [DecidableEq Nd] in
/-- **The rent covers the floor** at every node. -/
theorem base_le_rentA (n : Nd) : baseN V z n ≤ rnN V (hold ψ M) z n := by
  unfold baseN
  rcases le_total (V.cl n - (1 - V.dc) * cap V z n) 0 with hs | hs
  · rw [max_eq_left hs, mul_zero]; exact (rnN_boundsA h hz n).1
  · rw [max_eq_right hs]
    exact h.floor_rent n _ _ (cap_memA h hz n).1 (cap_memA h hz n).2 (kN_memA h z n).1
      (kN_memA h z n).2

omit [Fintype Nd] [DecidableEq Nd] in
theorem base_le_topA (n : Nd) : baseN V z n ≤ topN V (hold ψ M) z n := by
  refine le_min ((base_le_rentA h hz n).trans (le_add_of_nonneg_right (topUpN_nonnegA h hz n))) (mul_le_mul_of_nonneg_left ?_ h.bc_pos.le)
  exact max_le_max le_rfl (sub_le_sub_right
    ((h.cl_demand n).trans (h.mreg.D_mono (h.ψ_pos n) (hold_memA h n _).1)) _)

omit [Fintype Nd] [DecidableEq Nd] in
theorem spN_boundsA (n : Nd) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ spN V (hold ψ M) z n θ ∧ spN V (hold ψ M) z n θ ≤ rnN V (hold ψ M) z n + topUpN V (hold ψ M) z n ∧
      (Inner V n → baseN V z n ≤ spN V (hold ψ M) z n θ ∧
        spN V (hold ψ M) z n θ ≤ topN V (hold ψ M) z n) := by
  have h1 := base_le_topA h hz n
  have h2 := baseN_nonnegA h z n
  have h3 : topN V (hold ψ M) z n ≤ rnN V (hold ψ M) z n + topUpN V (hold ψ M) z n := min_le_left _ _
  have h4 := mul_nonneg hθ.1 (sub_nonneg.mpr h1)
  have h5 := mul_le_mul_of_nonneg_right hθ.2 (sub_nonneg.mpr h1)
  by_cases hi : Inner V n
  · have e : spN V (hold ψ M) z n θ
        = baseN V z n + θ * (topN V (hold ψ M) z n - baseN V z n) := by
      unfold spN; exact ite_eq_left hi
    rw [e]
    exact ⟨by linarith, by linarith, fun _ => ⟨by linarith, by linarith⟩⟩
  · have e : spN V (hold ψ M) z n θ = 0 := by unfold spN; exact ite_eq_right hi
    rw [e]
    exact ⟨le_rfl, add_nonneg (rnN_boundsA h hz n).1 (topUpN_nonnegA h hz n), fun hh => absurd hh hi⟩

omit [Fintype Nd] [DecidableEq Nd] in
/-- **Claims always pay something out of output**, at any investment on the ballot. -/
theorem pay_lowA (n : Nd) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - V.topUp) * (V.prod.α - V.thi * lbar) * yN V (hold ψ M) z n
      ≤ (V.prod.α - z n 2 * V.lam n) * yN V (hold ψ M) z n + (rnN V (hold ψ M) z n - spN V (hold ψ M) z n θ) := by
  have h1 := topUp_leA h hz n
  have h2 := (spN_boundsA h hz n hθ).2.1
  linarith

omit [Fintype Nd] [DecidableEq Nd] in
theorem pay_posA (n : Nd) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 < (V.prod.α - z n 2 * V.lam n) * yN V (hold ψ M) z n + (rnN V (hold ψ M) z n - spN V (hold ψ M) z n θ) :=
  (mul_pos (mul_pos (sub_pos.2 V.topUp_ok.2) (sub_pos.2 h.cap_ok)) (yN_posA h hz n)).trans_le (pay_lowA h hz n hθ)

omit [Fintype Nd] [DecidableEq Nd] in
/-- Capacity carried out stays in its range. -/
theorem capOut_memA (n : Nd) : V.cl n ≤ capOut V (hold ψ M) z n ∧ capOut V (hold ψ M) z n ≤ ch := by
  have hb := h.bc_pos
  by_cases hi : Inner V n
  · have e : capOut V (hold ψ M) z n
        = (1 - V.dc) * cap V z n + iN V (hold ψ M) z n / V.bc := by
      unfold capOut; exact ite_eq_left hi
    obtain ⟨-, -, h3⟩ := spN_boundsA h hz n (hz n).2.2.2
    obtain ⟨h3, h4⟩ := h3 hi
    rw [e]
    constructor
    · have h5 : V.cl n - (1 - V.dc) * cap V z n ≤ iN V (hold ψ M) z n / V.bc := by
        rw [le_div_iff₀ hb]
        refine le_trans ?_ h3
        unfold baseN
        have := mul_le_mul_of_nonneg_left (le_max_right 0 (V.cl n - (1 - V.dc) * cap V z n)) hb.le
        linarith
      linarith
    · have h5 : iN V (hold ψ M) z n / V.bc
          ≤ max 0 (V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n) := by
        rw [div_le_iff₀ hb]
        have h6 : topN V (hold ψ M) z n ≤ V.bc * _ := min_le_right _ _
        unfold iN
        linarith
      have hD : V.prod.D (hold ψ M n (z n 0)) ≤ ch :=
        (h.mreg.D_mono (hold_posA h n _) (hold_memA h n _).2).trans h.demand_ch
      rcases le_total (V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n) 0 with h7 | h7
      · rw [max_eq_left h7] at h5
        have := mul_nonneg h.dc_nonneg (cap_posA h hz n).le
        linarith [(cap_memA h hz n).2]
      · rw [max_eq_right h7] at h5
        linarith
  · have e : capOut V (hold ψ M) z n = V.cl n := by unfold capOut; exact ite_eq_right hi
    rw [e]; exact ⟨le_rfl, h.cl_le n⟩

omit [Fintype Nd] [DecidableEq Nd] in
/-- Less capacity than the next nodes want, if there is anything useful to
build. -/
theorem capTh_demA {n : Nd} (hi : Inner V n)
    (hJ : 0 < topN V (hold ψ M) z n - baseN V z n) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 < capTh V (hold ψ M) z n θ ∧
      capTh V (hold ψ M) z n θ ≤ V.prod.D (hold ψ M n (z n 0)) := by
  have hb := h.bc_pos
  obtain ⟨h1, -, h2⟩ := spN_boundsA h hz n hθ
  obtain ⟨-, h2⟩ := h2 hi
  have h3 : topN V (hold ψ M) z n
      ≤ V.bc * max 0 (V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n) := min_le_right _ _
  have hpos : 0 < V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n := by
    by_contra hn
    rw [max_eq_left (not_lt.mp hn), mul_zero] at h3
    linarith [baseN_nonnegA h z n]
  rw [max_eq_right hpos.le] at h3
  constructor
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [h.dc_lt_one]) (cap_posA h hz n))
      (div_nonneg h1 hb.le)
  · have : spN V (hold ψ M) z n θ / V.bc
        ≤ V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n := by
      rw [div_le_iff₀ hb]; linarith
    unfold capTh; linarith

end FactsA

section NumbersA

variable {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}
variable (h : VHypTA V lbar M ch ψ)
include h

omit [Fintype Nd] [DecidableEq Nd] in
theorem top_posA : 0 < V.prod.top M := by
  have hC := capTot_pos h.reg
  exact (h.mreg.Y_pos hC (M_posA h)).trans_le (h.mreg.Y_le_top hC (M_posA h))

omit [Fintype Nd] [DecidableEq Nd] in
theorem RbV_nonnegA {mm : ℝ} (hmm : 0 < mm) : 0 ≤ RbV V mm M := by
  have := top_posA h
  have := h.mreg.α_pos
  have := h.mreg.γ_pos
  unfold RbV; positivity

omit [Fintype Nd] [DecidableEq Nd] in
theorem YbV_nonnegA : 0 ≤ YbV V M := mul_nonneg h.mreg.ω_pos.le (top_posA h).le

omit [Fintype Nd] [DecidableEq Nd] in
theorem yN_le_topA {z : Plan Nd} (hz : z ∈ ZBox V MM ch) (n : Nd) :
    yN V (hold ψ M) z n ≤ V.prod.top M :=
  (h.mreg.Y_le_top (cap_posA h hz n) (kN_posA h z n)).trans
    (h.mreg.top_mono (kN_posA h z n) (kN_memA h z n).2)

omit [Fintype Nd] [DecidableEq Nd] in
theorem capI_nonnegA {z : Plan Nd} (hz : z ∈ ZBox V MM ch) (n : Nd) :
    0 ≤ capI V (hold ψ M) z n := by
  have h1 := pay_posA h hz n (hz n).2.2.2
  have h3 := mul_nonneg (sub_nonneg.mpr h.reg.δ_le_one) (kN_posA h z n).le
  unfold capI iN
  linarith

omit [Fintype Nd] [DecidableEq Nd] in
/-- **The numbers stay in one range (PROVED).** -/
theorem nums_memA {mm ybar : ℝ} (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n)
    (hy : ∀ j n, ybar ≤ V.lab j n * ((V.prod.ω - (1 - V.tlo) * lbar)
      * V.prod.Y (cFl V n) (kFl V ψ n)))
    {z : Plan Nd} (hz : z ∈ ZBox V MM ch) :
    nums V (hold ψ M) z ∈ Num Nd I ybar (RbV V mm M) (YbV V M) := by
  refine ⟨fun n => ?_, fun j n => ?_, fun n => ?_⟩
  · have hK := kN_posA h z n
    have hKm := (hm n).trans (kN_memA h z n).1
    refine ⟨div_nonneg (capI_nonnegA h hz n) hK.le, ?_⟩
    show capI V (hold ψ M) z n / kN V (hold ψ M) z n ≤ _
    have ht := top_posA h
    have hαγ : 0 < V.prod.α + V.prod.γ := add_pos h.mreg.α_pos h.mreg.γ_pos
    have h1 : capI V (hold ψ M) z n
        ≤ (V.prod.α + V.prod.γ) * V.prod.top M + kN V (hold ψ M) z n := by
      have h2 := (rnN_boundsA h hz n).2
      have h3 := (spN_boundsA h hz n (hz n).2.2.2).1
      have h4 := mul_nonneg h.δ_nonneg hK.le
      have h5 := mul_nonneg (mul_nonneg (h.tlo_nonneg.trans ((V.keep.lo_ge n).trans (hz n).2.2.1.1)) (h.lam_nonneg n))
        (yN_posA h hz n).le
      have h6 := mul_le_mul_of_nonneg_left (yN_le_topA h hz n) hαγ.le
      unfold capI iN
      linarith
    rw [div_le_iff₀ hK]
    refine h1.trans ?_
    unfold RbV
    rw [add_mul (_ / mm), one_mul]
    refine add_le_add ?_ le_rfl
    rw [div_mul_eq_mul_div, le_div_iff₀ hmm]
    exact mul_le_mul_of_nonneg_left hKm (mul_pos hαγ ht).le
  · refine (hy j n).trans (mul_le_mul_of_nonneg_left ?_ (lab_nonnegA h j n))
    have h1 := (split_posA h hz n).2.1
    have h2 : V.prod.Y (cFl V n) (kFl V ψ n) ≤ yN V (hold ψ M) z n :=
      h.mreg.Y_mono (cFl_posA h n) (cap_memA h hz n).1 (kFl_posA h n) (kN_memA h z n).1
    exact mul_le_mul h1 h2 (h.mreg.Y_pos (cFl_posA h n) (kFl_posA h n)).le (split_posA h hz n).2.2.2.le
  · show ∑ j, V.lab j n * wgN V (hold ψ M) z n ≤ _
    rw [← sum_mul, V.keep.lab_sum h.ℓ_sum n, one_mul]
    have h1 : V.prod.ω - (1 - z n 2) * V.lam n ≤ V.prod.ω := by
      have := mul_nonneg (sub_nonneg.mpr (((hz n).2.2.1.2.trans (V.keep.hi_le n)).trans h.thi_le_one)) (h.lam_nonneg n)
      linarith
    exact mul_le_mul h1 (yN_le_topA h hz n) (yN_posA h hz n).le h.mreg.ω_pos.le

end NumbersA

section GainsA

variable {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}
  (h : VHypTA V lbar M ch ψ) {z : Plan Nd} (hz : z ∈ ZBox V MM ch) {a : I → Nd → ℝ}
  (hb : ∀ j, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums V (hold ψ M) z).1
    (nums V (hold ψ M) z).2 j (a j))
include h hb

omit [DecidableEq Nd] in
/-- **A household that gains has a positive income gain at its own marginal
utility (PROVED).** -/
theorem gains_posA {j : I} {n : Nd} {y' : I → Nd → ℝ}
    (hg : Gains V a j n (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 y') :
    0 < ∑ k, mu V (hold ψ M) z a j k * (y' j k - (nums V (hold ψ M) z).2 j k) := by
  obtain ⟨b, hbl, -, hbc, hlt⟩ := hg
  have hσ0 := h.σ_pos j
  have h1 := gain_le hσ0 (h.σ_ne_one j)
    (fun k => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos k)) (hb j) hbl hbc
  refine lt_of_lt_of_le (sub_pos.mpr hlt) (h1.trans (le_of_eq (sum_congr rfl fun k _ => ?_)))
  unfold mu
  show V.P.β j ^ V.tr.rank k * V.pr k * _ = _
  ring

omit [DecidableEq Nd] in
/-- **Who gains from another split (PROVED).** -/
theorem split_gainA {j : I} {n : Nd} {τ : ℝ}
    (hg : Gains V a j n (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2
      (ySplit V (hold ψ M) z a n τ)) :
    0 < (τ - z n 2) * (V.lam n * yN V (hold ψ M) z n * dSplit V (hold ψ M) z a n j) := by
  classical
  have h1 := gains_posA h hb hg
  have e : ∑ k, mu V (hold ψ M) z a j k
        * (ySplit V (hold ψ M) z a n τ j k - (nums V (hold ψ M) z).2 j k)
      = (τ - z n 2) * (V.lam n * yN V (hold ψ M) z n * dSplit V (hold ψ M) z a n j) := by
    rw [sum_eq_single n]
    · unfold ySplit dSplit; rw [ite_eq_left rfl]; ring
    · intro k _ hk; unfold ySplit; rw [ite_eq_right hk]; ring
    · intro hn; exact absurd (mem_univ n) hn
  rwa [e] at h1

omit [DecidableEq Nd] in
theorem mu_posA (j : I) (n : Nd) : 0 < mu V (hold ψ M) z a j n :=
  mul_pos (mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n))
    (Real.rpow_pos_of_pos ((hb j).2.1 n) _)

omit [DecidableEq Nd] in
theorem xN_nonnegA (n : Nd) (j : I) : 0 ≤ xN V (hold ψ M) z a n j := by
  refine div_nonneg ?_ (kN_posA h z n).le
  unfold ain
  show 0 ≤ (match V.tr.par n with
    | none => V.x0 j * V.P.K0
    | some m => a j m)
  rcases V.tr.par n with _ | m
  · exact mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
  · exact ((hb j).1 m).1

include hz

omit [DecidableEq Nd] in
/-- More capacity at a next node adds at most its marginal income there. -/
theorem inc_leA (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n) {n k : Nd}
    (hk : V.tr.par k = some n) (hJ : 0 < topN V (hold ψ M) z n - baseN V z n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (j : I) :
    incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n θ)
        - incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n (z n 3))
      ≤ mInc V (hold ψ M) z a k j
        * ((θ - z n 3) * (topN V (hold ψ M) z n - baseN V z n) / V.bc) := by
  have hi : Inner V n := ⟨k, hk⟩
  have hP := h.mreg
  have hK := kN_posA h z k
  have hKe : kN V (hold ψ M) z k = hold ψ M n (z n 0) := by unfold kN; rw [hk]
  have hCe : cap V z k = capTh V (hold ψ M) z n (z n 3) := by
    have e1 : cap V z k = z n 1 := by unfold cap; rw [hk]
    have e2 : capOut V (hold ψ M) z n = capTh V (hold ψ M) z n (z n 3) := by
      unfold capOut; exact ite_eq_left hi
    rw [e1, hcap n, e2]
  obtain ⟨hC, hD⟩ := capTh_demA h hz hi hJ hθ
  obtain ⟨hC2, hD2⟩ := capTh_demA h hz hi hJ (hz n).2.2.2
  rw [← hKe] at hD hD2
  have hsp : ∀ t, spN V (hold ψ M) z n t
      = baseN V z n + t * (topN V (hold ψ M) z n - baseN V z n) := fun t => by
    unfold spN; exact ite_eq_left hi
  set dC := capTh V (hold ψ M) z n θ - capTh V (hold ψ M) z n (z n 3) with hdC
  have hdC' : dC = (θ - z n 3) * (topN V (hold ψ M) z n - baseN V z n) / V.bc := by
    rw [hdC]; unfold capTh; rw [hsp, hsp]; ring
  have hbse := hP.bs_pos hK
  have o1 := hP.Y_binding hC hK hD
  have o2 := hP.Y_binding hC2 hK hD2
  have r1 := hP.rn_eq hC hK
  have r2 := hP.rn_eq hC2 hK
  rw [min_eq_right hD] at r1
  rw [min_eq_right hD2] at r2
  have hY : V.prod.Y (capTh V (hold ψ M) z n θ) (kN V (hold ψ M) z k)
      - V.prod.Y (capTh V (hold ψ M) z n (z n 3)) (kN V (hold ψ M) z k)
      ≤ mpc V (hold ψ M) z k * dC := by
    have ht := CompleteLoopVoteBallot.rpow_tangent (hP.γ_pos.trans_le hP.γ_le_g) hP.g_lt_one hC2 hC
    have := mul_le_mul_of_nonneg_left ht hbse.le
    rw [o1, o2]
    unfold mpc
    rw [hCe, hdC]
    linarith
  set Y1 := V.prod.Y (capTh V (hold ψ M) z n θ) (kN V (hold ψ M) z k)
  set Y2 := V.prod.Y (capTh V (hold ψ M) z n (z n 3)) (kN V (hold ψ M) z k)
  have hx := xN_nonnegA h hb k j
  obtain ⟨-, -, hc1, hc2⟩ := split_posA h hz k
  rw [← hdC']
  have e : incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n θ)
        - incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n (z n 3))
      = (xN V (hold ψ M) z a k j * ((V.prod.α - z k 2 * V.lam k) + V.prod.γ)
          + V.lab j k * (V.prod.ω - (1 - z k 2) * V.lam k)) * (Y1 - Y2)
        - xN V (hold ψ M) z a k j * V.prod.uc * dC := by
    unfold incN; rw [r1, r2, hdC]; ring
  rw [e]
  have hcoef : 0 ≤ xN V (hold ψ M) z a k j * ((V.prod.α - z k 2 * V.lam k) + V.prod.γ)
      + V.lab j k * (V.prod.ω - (1 - z k 2) * V.lam k) :=
    add_nonneg (mul_nonneg hx (by linarith [hP.γ_pos])) (mul_nonneg (lab_nonnegA h j k) hc2.le)
  have h1 := mul_le_mul_of_nonneg_left hY hcoef
  refine (sub_le_sub_right h1 _).trans (le_of_eq ?_)
  unfold mInc; ring

/-- **Who gains from another investment share (PROVED).** -/
theorem invest_gainA (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n) {j : I} {n : Nd} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hg : Gains V a j n (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2
      (yInv V (hold ψ M) z a n θ)) :
    0 < (θ - z n 3)
      * (max 0 (topN V (hold ψ M) z n - baseN V z n) * dInv V (hold ψ M) z a n j) := by
  classical
  have h1 := gains_posA h hb hg
  have hgap := sub_nonneg.mpr (base_le_topA h hz n)
  rw [max_eq_right hgap]
  by_cases hi : Inner V n
  · have hsp : ∀ t, spN V (hold ψ M) z n t
        = baseN V z n + t * (topN V (hold ψ M) z n - baseN V z n) := fun t => by
      unfold spN; exact ite_eq_left hi
    rcases hgap.eq_or_lt with hJ | hJ
    · exfalso
      have hs : ∀ t, spN V (hold ψ M) z n t = spN V (hold ψ M) z n (z n 3) := fun t => by
        rw [hsp, hsp, ← hJ]; ring
      refine absurd h1 (not_lt.mpr (le_of_eq (sum_eq_zero fun k _ => ?_)))
      have e : yInv V (hold ψ M) z a n θ j k = (nums V (hold ψ M) z).2 j k := by
        unfold yInv capTh iN; rw [hs θ]; simp
      rw [e, sub_self, mul_zero]
    · set Jn := topN V (hold ψ M) z n - baseN V z n with hJn
      have h2 : ∀ k, mu V (hold ψ M) z a j k
            * (yInv V (hold ψ M) z a n θ j k - (nums V (hold ψ M) z).2 j k)
          ≤ (if k = n then -((θ - z n 3) * Jn * (mu V (hold ψ M) z a j n
              * xN V (hold ψ M) z a n j)) else 0)
            + (θ - z n 3) * Jn * (if V.tr.par k = some n then
              mu V (hold ψ M) z a j k * mInc V (hold ψ M) z a k j / V.bc else 0) := fun k => by
        have hm := (mu_posA h hb j k).le
        have e : yInv V (hold ψ M) z a n θ j k - (nums V (hold ψ M) z).2 j k
            = (if k = n then xN V (hold ψ M) z a n j
                * (iN V (hold ψ M) z n - spN V (hold ψ M) z n θ) else 0)
              + if V.tr.par k = some n then
                incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n θ)
                  - incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n (z n 3)) else 0 := by
          unfold yInv; ring
        rw [e, mul_add]
        refine add_le_add (le_of_eq ?_) ?_
        · by_cases hkn : k = n
          · rw [ite_eq_left hkn, ite_eq_left hkn, hkn]; unfold iN; rw [hsp, hsp]; ring
          · rw [ite_eq_right hkn, ite_eq_right hkn, mul_zero]
        · by_cases hkn : V.tr.par k = some n
          · rw [ite_eq_left hkn, ite_eq_left hkn]
            refine (mul_le_mul_of_nonneg_left (inc_leA h hz hb hcap hkn hJ hθ j) hm).trans
              (le_of_eq ?_)
            ring
          · rw [ite_eq_right hkn, ite_eq_right hkn, mul_zero, mul_zero]
      have h3 := h1.trans_le (sum_le_sum fun k (_ : k ∈ univ) => h2 k)
      rw [sum_add_distrib, sum_ite_eq' univ n, ite_eq_left (mem_univ n), ← mul_sum] at h3
      refine h3.trans_le (le_of_eq ?_)
      unfold dInv
      have hS : (∑ k, if V.tr.par k = some n then
            mu V (hold ψ M) z a j k * mInc V (hold ψ M) z a k j / V.bc else 0)
          = ∑ k, if V.tr.par k = some n then
            V.bc⁻¹ * mu V (hold ψ M) z a j k * mInc V (hold ψ M) z a k j else 0 :=
        Finset.sum_congr rfl fun k _ => by
          by_cases hk : V.tr.par k = some n
          · rw [ite_eq_left hk, ite_eq_left hk]; ring
          · rw [ite_eq_right hk, ite_eq_right hk]
      rw [hS]; ring
  · exfalso
    have hs : ∀ t, spN V (hold ψ M) z n t = 0 := fun t => by unfold spN; exact ite_eq_right hi
    refine absurd h1 (not_lt.mpr (le_of_eq (sum_eq_zero fun k _ => ?_)))
    have e : yInv V (hold ψ M) z a n θ j k = (nums V (hold ψ M) z).2 j k := by
      unfold yInv iN
      rw [hs, hs, ite_eq_right (fun hk => hi ⟨k, hk⟩)]; simp
    rw [e, sub_self, mul_zero]

end GainsA

/-- **From slopes to ballots (PROVED).** Best plans, clearing, the rule for
capacity and the slope conditions make a vote equilibrium. -/
theorem voteEq_of_slopesA {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}
    (h : VHypTA V lbar M ch ψ) {z : Plan Nd} (hz : z ∈ ZBox V MM ch) {a : I → Nd → ℝ}
    (hb : ∀ j, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums V (hold ψ M) z).1
      (nums V (hold ψ M) z).2 j (a j)) (hc : ∀ n, z n 0 = ∑ j, a j n)
    (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n) (hs : Slopes V (hold ψ M) z a) :
    VoteEq V (hold ψ M) z a := by
  refine ⟨hb, hc, hcap, fun n => (hz n).2.2.1, fun n => (hz n).2.2.2, fun n τ hτ => ?_,
    fun n θ hθ => ?_⟩
  · rintro ⟨G, hG, hg⟩
    exact ballot_of_slopes (decisive_nonempty (V.keep.quota h.quota n) (xN_nonnegA h hb n) hG) hτ
      (mul_nonneg (h.lam_nonneg n) (yN_posA h hz n).le) (hs.split_up n G hG) (hs.split_down n G hG)
      fun i hi => split_gainA h hb (hg i hi)
  · rintro ⟨G, hG, hg⟩
    exact ballot_of_slopes (decisive_nonempty (V.keep.quota h.quota n) (xN_nonnegA h hb n) hG) hθ
      (le_max_left _ _) (hs.invest_up n G hG) (hs.invest_down n G hG)
      fun i hi => invest_gainA h hz hb hcap hθ (hg i hi)


section ContA
variable {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}

omit [Fintype Nd] [DecidableEq Nd] in
theorem zcA (n : Nd) (i : Fin 4) {S : Set (Plan Nd)} : ContinuousOn (fun z : Plan Nd => z n i) S :=
  ((continuous_apply i).comp (continuous_apply n)).continuousOn

omit [Fintype Nd] [DecidableEq Nd] in
theorem hold_contA (n : Nd) (i : Fin 4) {S : Set (Plan Nd)} :
    ContinuousOn (fun z : Plan Nd => hold ψ M n (z n i)) S :=
  continuousOn_const.sup ((zcA n i).inf continuousOn_const)

omit [Fintype Nd] [DecidableEq Nd] in
theorem kN_contA (n : Nd) {S : Set (Plan Nd)} : ContinuousOn (fun z => kN V (hold ψ M) z n) S := by
  unfold kN
  rcases V.tr.par n with _ | m
  · exact continuousOn_const
  · exact hold_contA m 0

omit [Fintype Nd] [DecidableEq Nd] in
theorem cap_contA (n : Nd) {S : Set (Plan Nd)} : ContinuousOn (fun z => cap V z n) S := by
  unfold cap
  rcases V.tr.par n with _ | m
  · exact continuousOn_const
  · exact zcA m 1

variable (h : VHypTA V lbar M ch ψ)
include h

omit [Fintype Nd] [DecidableEq Nd] in
theorem yN_contA (n : Nd) : ContinuousOn (fun z => yN V (hold ψ M) z n) (ZBox V MM ch) :=
  h.mreg.Y_cont.comp ((cap_contA n).prodMk (kN_contA n)) fun z hz => ⟨cap_posA h hz n, kN_posA h z n⟩

omit [Fintype Nd] [DecidableEq Nd] in
theorem rnN_contA (n : Nd) : ContinuousOn (fun z => rnN V (hold ψ M) z n) (ZBox V MM ch) :=
  (rn_cont h.mreg).comp ((cap_contA n).prodMk (kN_contA n)) fun z hz =>
    ⟨cap_posA h hz n, kN_posA h z n⟩

omit [Fintype Nd] [DecidableEq Nd] in
theorem topUpN_contA (n : Nd) : ContinuousOn (fun z => topUpN V (hold ψ M) z n) (ZBox V MM ch) :=
  continuousOn_const.mul (continuousOn_const.mul (yN_contA h n))

omit h [Fintype Nd] [DecidableEq Nd] in
theorem baseN_contA (n : Nd) {S : Set (Plan Nd)} : ContinuousOn (fun z => baseN V z n) S :=
  continuousOn_const.mul (continuousOn_const.sup
    (continuousOn_const.sub (continuousOn_const.mul (cap_contA n))))

omit [Fintype Nd] [DecidableEq Nd] in
theorem topN_contA (n : Nd) : ContinuousOn (fun z => topN V (hold ψ M) z n) (ZBox V MM ch) :=
  ((rnN_contA h n).add (topUpN_contA h n)).inf (continuousOn_const.mul (continuousOn_const.sup
    ((h.mreg.D_cont.comp (hold_contA n 0) fun _ _ => hold_posA h n _).sub
      (continuousOn_const.mul (cap_contA n)))))

omit [Fintype Nd] [DecidableEq Nd] in
theorem iN_contA (n : Nd) : ContinuousOn (fun z => iN V (hold ψ M) z n) (ZBox V MM ch) := by
  unfold iN spN
  by_cases hi : Inner V n
  · simp only [ite_eq_left hi]
    exact (baseN_contA n).add ((zcA n 3).mul ((topN_contA h n).sub (baseN_contA n)))
  · simp only [ite_eq_right hi]
    exact continuousOn_const

omit [Fintype Nd] [DecidableEq Nd] in
theorem capOut_contA (n : Nd) : ContinuousOn (fun z => capOut V (hold ψ M) z n) (ZBox V MM ch) := by
  unfold capOut
  by_cases hi : Inner V n
  · simp only [ite_eq_left hi]
    exact (continuousOn_const.mul (cap_contA n)).add ((iN_contA h n).div_const _)
  · simp only [ite_eq_right hi]
    exact continuousOn_const

omit [Fintype Nd] [DecidableEq Nd] in
theorem capI_contA (n : Nd) : ContinuousOn (fun z => capI V (hold ψ M) z n) (ZBox V MM ch) :=
  (((continuousOn_const.sub ((zcA n 2).mul continuousOn_const)).mul (yN_contA h n)).add
    ((rnN_contA h n).sub (iN_contA h n))).add (continuousOn_const.mul (kN_contA n))

omit [Fintype Nd] [DecidableEq Nd] in
theorem wgN_contA (n : Nd) : ContinuousOn (fun z => wgN V (hold ψ M) z n) (ZBox V MM ch) :=
  (continuousOn_const.sub ((continuousOn_const.sub (zcA n 2)).mul continuousOn_const)).mul
    (yN_contA h n)

omit [Fintype Nd] [DecidableEq Nd] in
/-- The numbers move continuously with the whole plan. -/
theorem nums_contA : ContinuousOn (fun z => nums V (hold ψ M) z) (ZBox V MM ch) :=
  (continuousOn_pi.mpr fun n => (capI_contA h n).div (kN_contA n) fun z _ => (kN_posA h z n).ne').prodMk
    (continuousOn_pi.mpr fun _ => continuousOn_pi.mpr fun n => continuousOn_const.mul (wgN_contA h n))

omit [Fintype Nd] [DecidableEq Nd] in
theorem mpc_contA (k : Nd) : ContinuousOn (fun z => mpc V (hold ψ M) z k) (ZBox V MM ch) :=
  continuousOn_const.mul ((h.mreg.bs_cont.comp (kN_contA k) fun z _ => kN_posA h z k).mul
    ((cap_contA k).rpow_const fun _ hz => Or.inl (cap_posA h hz k).ne'))

variable {a : Plan Nd → I → Nd → ℝ}
  (ha : ∀ j n, ContinuousOn (fun z => a z j n) (ZBox V MM ch))
include ha

omit [Fintype Nd] [DecidableEq Nd] h in
theorem ain_contA (j : I) (n : Nd) : ContinuousOn (fun z =>
    ain (frame V fun j => crraUtility (V.σ j)) j (a z j) n) (ZBox V MM ch) := by
  show ContinuousOn (fun z => match V.tr.par n with
    | none => V.x0 j * V.P.K0
    | some m => a z j m) _
  rcases V.tr.par n with _ | m
  · exact continuousOn_const
  · exact ha j m

omit [Fintype Nd] [DecidableEq Nd] in
theorem xN_contA (n : Nd) (j : I) :
    ContinuousOn (fun z => xN V (hold ψ M) z (a z) n j) (ZBox V MM ch) :=
  (ain_contA ha j n).div (kN_contA n) fun z _ => (kN_posA h z n).ne'

omit [Fintype Nd] [DecidableEq Nd] in
theorem mInc_contA (k : Nd) (j : I) :
    ContinuousOn (fun z => mInc V (hold ψ M) z (a z) k j) (ZBox V MM ch) := by
  have hm := mpc_contA (MM := MM) h k
  exact ((xN_contA h ha k j).mul (((continuousOn_const.sub ((zcA k 2).mul continuousOn_const)).mul
    hm).add ((continuousOn_const.mul hm).sub continuousOn_const))).add
      (continuousOn_const.mul ((continuousOn_const.sub
        ((continuousOn_const.sub (zcA k 2)).mul continuousOn_const)).mul hm))

variable (hpos : ∀ z ∈ ZBox V MM ch, ∀ j n, 0 < cN (frame V fun j => crraUtility (V.σ j))
  (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j (a z j) n)
include hpos

omit [Fintype Nd] [DecidableEq Nd] in
theorem mu_contA (j : I) (n : Nd) :
    ContinuousOn (fun z => mu V (hold ψ M) z (a z) j n) (ZBox V MM ch) := by
  have h1 : ContinuousOn (fun z => (nums V (hold ψ M) z).1 n) (ZBox V MM ch) :=
    continuousOn_pi.mp (nums_contA h).fst n
  have h2 : ContinuousOn (fun z => (nums V (hold ψ M) z).2 j n) (ZBox V MM ch) :=
    continuousOn_pi.mp (continuousOn_pi.mp (nums_contA h).snd j) n
  exact continuousOn_const.mul ((((h1.mul (ain_contA ha j n)).add h2).sub (ha j n)).rpow_const
    fun z hz => Or.inl (hpos z hz j n).ne')

omit [Fintype Nd] [DecidableEq Nd] in
theorem dSplit_contA (n : Nd) (j : I) :
    ContinuousOn (fun z => dSplit V (hold ψ M) z (a z) n j) (ZBox V MM ch) :=
  (mu_contA h ha hpos j n).mul (continuousOn_const.sub (xN_contA h ha n j))

theorem dInv_contA (n : Nd) (j : I) :
    ContinuousOn (fun z => dInv V (hold ψ M) z (a z) n j) (ZBox V MM ch) := by
  classical
  unfold dInv
  refine ((mu_contA h ha hpos j n).mul (xN_contA h ha n j)).neg.add
    (continuousOn_finsetSum _ fun k _ => ?_)
  by_cases hk : V.tr.par k = some n
  · simp only [ite_eq_left hk]
    exact ((mu_contA h ha hpos j k).mul (mInc_contA h ha k j)).div_const _
  · simp only [ite_eq_right hk]
    exact continuousOn_const

end ContA

section ExistsA

variable {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}
omit [Fintype Nd] [DecidableEq Nd] in
theorem zbox_eqA : ZBox V MM ch = Set.pi Set.univ fun n : Nd => Set.pi Set.univ
    fun i : Fin 4 => Set.Icc (![0, V.cl n, V.lo n, 0] i) (![MM, ch, V.hi n, 1] i) := by
  ext z
  simp only [ZBox, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
  refine forall_congr' fun n => ⟨fun hh i => ?_, fun hh => ⟨hh 0, hh 1, hh 2, hh 3⟩⟩
  fin_cases i
  exacts [hh.1, hh.2.1, hh.2.2.1, hh.2.2.2]

/-- **A vote equilibrium under the reading when every household works
below log (PROVED).** The household side is `house_hypA` at flat
level zero and `clm_bestN_below`; no mix limit, no `best_low`. -/
theorem held_exists_workersA (h : VHypTA V lbar M ch ψ) (hσ : ∀ j, V.σ j < 1)
    (hℓ : ∀ j, 0 < V.ℓ j) {mm : ℝ}
    (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n) :
    ∃ z a, z ∈ ZBox V (claimTop V mm M) ch ∧ VoteEq V (hold ψ M) z a ∧
      Slopes V (hold ψ M) z a := by
  classical
  obtain ⟨ybar, hy0, hy, H⟩ := house_hypA h hσ hℓ
  have hRb := RbV_nonnegA h hmm
  have hYb := YbV_nonnegA h
  set MM := claimTop V mm M with hMM
  have hnum : ∀ {z}, z ∈ ZBox V MM ch → nums V (hold ψ M) z ∈ Num Nd I ybar _ _ := fun hz =>
    nums_memA h hmm hm hy hz
  set a : Plan Nd → I → Nd → ℝ := fun z j => clm H.u_cont (nums V (hold ψ M) z) j with hadef
  have ha : ∀ j n, ContinuousOn (fun z => a z j n) (ZBox V MM ch) := fun j n =>
    (clm_cont H hRb hYb j n).comp (nums_contA h) fun z hz => hnum hz
  have hbest : ∀ z ∈ ZBox V MM ch, ∀ j, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j)
      (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j (a z j) := fun z hz j =>
    clm_bestN_below H h.σ_pos hσ (fun _ => rfl) h.kap_open (hnum hz) hRb hYb j
  have hpos : ∀ z ∈ ZBox V MM ch, ∀ j n, 0 < cN (frame V fun j => crraUtility (V.σ j))
      (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j (a z j) n := fun z hz j =>
    (hbest z hz j).2.1
  have hx : ∀ z ∈ ZBox V MM ch, ∀ n j, 0 ≤ xN V (hold ψ M) z (a z) n j := fun z hz n j =>
    xN_nonnegA h (hbest z hz) n j
  have hwc : ∀ n j, ContinuousOn (fun z => (V.rl n).weights (xN V (hold ψ M) z (a z) n) j)
      (ZBox V MM ch) := fun n j =>
    (V.keep.cont h.weights_cont n j).comp_continuousOn (continuousOn_pi.mpr fun i => xN_contA h ha n i)
  have hcl : ∀ lo hi : ℝ, Continuous (CompleteLoopVoteBallot.clamp lo hi) := fun lo hi =>
    continuous_const.max (continuous_const.min continuous_id)
  have hstep : ∀ N n i, ContinuousOn (fun z => step V (hold ψ M) a N z n i) (ZBox V MM ch) := by
    intro N n i
    fin_cases i
    · exact continuousOn_finsetSum _ fun j _ => ha j n
    · exact capOut_contA h n
    · exact (hcl _ _).comp_continuousOn ((zcA n 2).add (continuousOn_finsetSum _ fun j _ =>
        (hwc n j).mul ((CompleteLoopVoteBallot.sg_cont N).comp_continuousOn (dSplit_contA h ha hpos n j))))
    · exact (hcl _ _).comp_continuousOn ((zcA n 3).add (continuousOn_finsetSum _ fun j _ =>
        (hwc n j).mul ((CompleteLoopVoteBallot.sg_cont N).comp_continuousOn (dInv_contA h ha hpos n j))))
  have hmaps : ∀ N, ∀ z ∈ ZBox V MM ch, step V (hold ψ M) a N z ∈ ZBox V MM ch := by
    intro N z hz n
    exact ⟨⟨sum_nonneg fun j _ => clm_nonneg H (hnum hz) hRb hYb j n,
      clm_sum_le H (hnum hz) hRb hYb n⟩, capOut_memA h hz n, CompleteLoopVoteBallot.clamp_mem (V.keep.lo_le h.tlo_le n) _,
      CompleteLoopVoteBallot.clamp_mem zero_le_one _⟩
  have hcomp : IsCompact (ZBox V MM ch) := by
    rw [zbox_eqA]; exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hconv : Convex ℝ (ZBox V MM ch) := by
    rw [zbox_eqA]; exact convex_pi fun _ _ => convex_pi fun _ _ => convex_Icc _ _
  have hMM0 : 0 ≤ MM := add_nonneg H.K0_nonneg
    (sum_nonneg fun n _ => Btop_nonneg hRb hYb H.K0_nonneg _)
  have hne : (ZBox V MM ch).Nonempty := ⟨fun n => ![0, V.cl n, V.lo n, 0], fun n =>
    ⟨⟨le_rfl, hMM0⟩, ⟨le_rfl, h.cl_le n⟩, ⟨le_rfl, V.keep.lo_le h.tlo_le n⟩, le_rfl, zero_le_one⟩⟩
  have hfix : ∀ N, ∃ z ∈ ZBox V MM ch, step V (hold ψ M) a N z = z := by
    intro N
    obtain ⟨x, hx⟩ := FixedPointToolkit.brouwer_interface (ZBox V MM ch) hconv hcomp hne
      ⟨fun z => ⟨step V (hold ψ M) a N z, hmaps N z z.2⟩,
        ((continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_pi.mpr fun n => continuousOn_pi.mpr fun i => hstep N n i))).subtype_mk _⟩
    exact ⟨x, x.2, congrArg Subtype.val hx⟩
  choose w hw hwf using hfix
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hw
  have lim : ∀ {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) →
      Tendsto (fun n => f (w (φ n))) atTop (𝓝 (f z)) := fun hf =>
    (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => hw _⟩)
  have pass : ∀ (n : Nd) (i : Fin 4) {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) →
      (∀ N, w N n i = f (w N)) → z n i = f z := fun n i f hf he =>
    tendsto_nhds_unique (lim (zcA n i)) ((lim hf).congr fun N => (he (φ N)).symm)
  have e0 : ∀ n, z n 0 = ∑ j, a z j n := fun n =>
    pass n 0 (continuousOn_finsetSum _ fun j _ => ha j n) fun N =>
      (congrFun (congrFun (hwf N) n) 0).symm
  have e1 : ∀ n, z n 1 = capOut V (hold ψ M) z n := fun n =>
    pass n 1 (capOut_contA h n) fun N => (congrFun (congrFun (hwf N) n) 1).symm
  have hsp := fun n G => slopes_limit (N := φ) hφ.tendsto_atTop (V.rl n) (V.keep.quota h.quota n) (V.keep.lo_le h.tlo_le n)
      (lim (zcA n 2)) (hz n).2.2.1 (x := fun N => xN V (hold ψ M) (w (φ N)) (a (w (φ N))) n)
      (fun N j => hx _ (hw _) n j) (hx z hz n) (fun j => lim (hwc n j))
      (d := fun N j => dSplit V (hold ψ M) (w (φ N)) (a (w (φ N))) n j)
      (d0 := dSplit V (hold ψ M) z (a z) n) (fun j => lim (dSplit_contA h ha hpos n j))
      (Eventually.of_forall fun N => (congrFun (congrFun (hwf (φ N)) n) 2).symm) (G := G)
  have hin := fun n G => slopes_limit (N := φ) hφ.tendsto_atTop (V.rl n) (V.keep.quota h.quota n) zero_le_one
      (lim (zcA n 3)) (hz n).2.2.2 (x := fun N => xN V (hold ψ M) (w (φ N)) (a (w (φ N))) n)
      (fun N j => hx _ (hw _) n j) (hx z hz n) (fun j => lim (hwc n j))
      (d := fun N j => dInv V (hold ψ M) (w (φ N)) (a (w (φ N))) n j)
      (d0 := dInv V (hold ψ M) z (a z) n) (fun j => lim (dInv_contA h ha hpos n j))
      (Eventually.of_forall fun N => (congrFun (congrFun (hwf (φ N)) n) 3).symm) (G := G)
  have hs : Slopes V (hold ψ M) z (a z) :=
    ⟨fun n G hG => (hsp n G hG).1, fun n G hG => (hsp n G hG).2,
      fun n G hG => (hin n G hG).1, fun n G hG => (hin n G hG).2⟩
  exact ⟨z, a z, hz, voteEq_of_slopesA h hz (hbest z hz) e0 e1 hs, hs⟩

/-- **Votes on the event tree below log (PROVED, range as input).**
All working, every curvature below one: a held equilibrium from
`held_exists_workersA`, read plain by `voteEq_hold_iff` once
`RangeIn` says capital stays in the band. -/
theorem vote_equilibrium_on_treeA {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
    (h : VHypTA V lbar M ch ψ) (hσ : ∀ j, V.σ j < 1) (hℓ : ∀ j, 0 < V.ℓ j)
    (hrange : RangeIn V ψ M) :
    ∃ z a, VoteEq V plain z a ∧ Slopes V plain z a ∧
      ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M := by
  obtain ⟨mm, hmm, hm⟩ := CompleteLoopTreeRange.exists_pos_le (kFl V ψ) (kFl_posA h)
  obtain ⟨z, a, -, hv, hs⟩ := held_exists_workersA h hσ hℓ hmm hm
  have hr := hrange z a hv
  exact ⟨z, a, (voteEq_hold_iff hr).1.mp hv, (voteEq_hold_iff hr).2.mp hs, hr⟩

end ExistsA

section InBoxA

variable {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
  (h : VHypTA V lbar M ch ψ) {z : Plan Nd} {a : I → Nd → ℝ}
include h

omit [DecidableEq Nd] in
/-- The capacity, the split and the share are in the box, whatever carried
capital does. -/
theorem in_boxA (hv : VoteEq V (hold ψ M) z a) : ∃ MM, z ∈ ZBox V MM ch := by
  have hS : ∀ n, 0 ≤ z n 0 := fun n => by
    rw [hv.clear n]; exact sum_nonneg fun j _ => ((hv.best j).1 n).1
  -- up the ranks: capacity below rank `r` is in its range, so at `r` too
  have key : ∀ r n, V.tr.rank n = r → z n 1 ∈ Set.Icc (V.cl n) ch := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro n hn
      classical
      set w : Plan Nd := fun m => if V.tr.rank m < r then z m else ![0, V.cl m, z m 2, z m 3] with hw
      set z' : Plan Nd := fun m => ![z m 0, w m 1, z m 2, z m 3] with hz'
      have hz'b : z' ∈ ZBox V (∑ m, z m 0) ch := fun m => by
        refine ⟨⟨hS m, single_le_sum (f := fun m => z m 0) (fun i _ => hS i) (mem_univ m)⟩, ?_,
          hv.split_mem m, hv.share_mem m⟩
        show w m 1 ∈ _
        by_cases hm : V.tr.rank m < r
        · rw [hw]; simp only [ite_eq_left hm]; exact ih _ hm m rfl
        · rw [hw]; simp only [ite_eq_right hm]
          exact ⟨le_rfl, h.cl_le m⟩
      have hk : ∀ m, kN V (hold ψ M) z' m = kN V (hold ψ M) z m := fun m => rfl
      have hc : cap V z' n = cap V z n := by
        unfold cap
        rcases hp : V.tr.par n with _ | m
        · rfl
        · have : V.tr.rank m < r := by have := V.tr.rank_par n m hp; omega
          show w m 1 = z m 1
          rw [hw]; simp only [ite_eq_left this]
      have ho : capOut V (hold ψ M) z' n = capOut V (hold ψ M) z n := by
        unfold capOut iN spN topN topUpN yN rnN baseN
        rw [hc, hk]
        rfl
      rw [hv.build n, ← ho]
      exact capOut_memA h hz'b n
  exact ⟨∑ m, z m 0, fun n => ⟨⟨hS n, single_le_sum (f := fun m => z m 0) (fun i _ => hS i)
    (mem_univ n)⟩, key _ n rfl, hv.split_mem n, hv.share_mem n⟩⟩
end InBoxA

section RangeA

variable {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}

omit [Fintype Nd] [DecidableEq Nd] in
/-- The capital that the votes read is the capital of the general result. -/
theorem read_eqA (h : VHypTA V lbar M ch ψ) {z : Plan Nd} {a : I → Nd → ℝ}
    (hc : ∀ n, z n 0 = ∑ j, a j n) (n : Nd) :
    readK (full V.toVData) V.tr ψ M (fun n => ∑ j, a j n) n = kN V (hold ψ M) z n := by
  unfold readK capAt floorAt kN
  rcases V.tr.par n with _ | i
  · show max V.P.K0 (min V.P.K0 M) = V.P.K0
    rw [min_eq_left h.K0_le, max_self]
  · show max (ψ i) (min (∑ j, a j i) M) = hold ψ M i (z i 0)
    rw [hc]; rfl

end RangeA

section BallotA


/-- **The capital range for the votes, from any start (PROVED).** Edges found once
serve every start. It may be as low as `m (1-δ)^k` when financing is open there.
Capital read above that floor and capacity above the part `q` of the demand at
it never leave the band. The edges may be those of a wider ballot, from `lo` to `hi`, so
one pair serves every ballot inside it. -/
theorem ballot_range_fromA {V : VTree Nd I κ J} {lbar q m1 M ch m lo hi : ℝ} {k : ℕ}
    (b : BaseA V.toVData lbar) (hlo : lo ≤ V.tlo) (hhi : V.thi ≤ hi) (hha : hi * lbar < V.prod.α)
    (hwa : (1 - lo) * lbar < V.prod.ω) (hq : 0 < q) (hq1 : q ≤ 1)
    (e : FamEdges (full V.toVData) ((1 - V.topUp) * (V.prod.α - hi * lbar)) (V.prod.ω - (1 - lo) * lbar)
      ((q * (1 - V.P.δ) ^ k) ^ V.prod.g) ((1 - V.P.δ) ^ k) m1 M)
    (hm : 0 < m) (hmm : m ≤ m1) (h : VHypTA V lbar M ch (fun _ => m * (1 - V.P.δ) ^ k))
    (h0 : ∀ n, V.tr.par n = none → m ≤ V.P.K0 ∨ V.kap n = 1 ∧ (1 - V.P.δ) ^ k * m ≤ V.P.K0)
    (hrow : ∀ n, row V.tr V.kap n ≤ k)
    (hsum : ∀ n, (∃ c, V.tr.par c = some n) →
      ∑ c ∈ univ.filter (fun c => V.tr.par c = some n), V.pr c = V.pr n)
    (hroot : q * V.prod.D (m * (1 - V.P.δ) ^ k) ≤ capTot V.P)
    (hcl : ∀ n, q * V.prod.D (m * (1 - V.P.δ) ^ k) ≤ V.cl n) :
    RangeIn V (fun _ => m * (1 - V.P.δ) ^ k) M := by
  intro z a hv n hn
  have p := full_primA b
  have hd : 0 < 1 - V.P.δ := by linarith [b.δ_lt_one]
  have hd1 : 1 - V.P.δ ≤ 1 := by linarith [b.δ_pos]
  have hs := pow_pos hd k
  have hs1 : (1 - V.P.δ) ^ k ≤ 1 := pow_le_one₀ hd.le hd1
  have ha' : 0 < V.prod.α - hi * lbar := by linarith
  have ha : 0 < (1 - V.topUp) * (V.prod.α - hi * lbar) := mul_pos (sub_pos.2 V.topUp_ok.2) ha'
  have hw : 0 < V.prod.ω - (1 - lo) * lbar := by linarith
  have hhl := mul_le_mul_of_nonneg_right hhi b.lbar_nonneg
  have hll := mul_le_mul_of_nonneg_right (sub_le_sub_left hlo 1) b.lbar_nonneg
  have hη := Real.rpow_pos_of_pos (mul_pos hq hs) V.prod.g
  obtain ⟨MM, hz⟩ := in_boxA h hv
  have hread := read_eqA h hv.clear
  have hψ : ∀ n, m * (1 - V.P.δ) ^ k ≤ m * (1 - V.P.δ) ^ row V.tr V.kap n := fun n =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le hd1 (hrow n)) hm.le
  have hcapq : ∀ n, q * V.prod.D ((1 - V.P.δ) ^ k * m) ≤ cap V z n := fun n => by
    rw [mul_comm _ m]
    unfold cap
    rcases V.tr.par n with _ | i
    · exact hroot
    · exact (hcl i).trans (hz i).2.1.1
  have hF : FamOn (full V.toVData) V.x0 V.tr V.kap V.pr ((1 - V.topUp) * (V.prod.α - hi * lbar))
      (V.prod.ω - (1 - lo) * lbar) ((q * (1 - V.P.δ) ^ k) ^ V.prod.g) m M
      (fun _ => m * (1 - V.P.δ) ^ k) (fun n => m * (1 - V.P.δ) ^ row V.tr V.kap n)
      (yN V (hold (fun _ => m * (1 - V.P.δ) ^ k) M) z)
      (nums V (hold (fun _ => m * (1 - V.P.δ) ^ k) M) z).1
      (nums V (hold (fun _ => m * (1 - V.P.δ) ^ k) M) z).2 a V.lab :=
    { lab := ⟨lab_nonnegA h, V.keep.lab_sum h.ℓ_sum, V.keep.lab_shut⟩
      x0_nonneg := h.x0_nonneg
      x0_sum := h.x0_sum
      θ_pos := fun _ => mul_pos hm hs
      θ_le := hψ
      open_or := h.kap_open
      p_pos := h.pr_pos
      p_sum := hsum
      best := hv.best
      nums :=
        { out := fun n x hx _ hxK hxm => by
            rw [hread] at hxK
            exact least_output b.mreg b.top hx hxK hxm hq hq1 hs hs1 (hcapq n)
          ret := fun n => by
            rw [hread]
            have hK := kN_posA h z n
            have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show V.prod.α - hi * lbar ≤ V.prod.α - V.thi * lbar by
              linarith) (sub_nonneg.2 V.topUp_ok.2.le)) (yN_posA h hz n).le
            have h6 := pay_lowA h hz n (hz n).2.2.2
            show _ + (1 - V.P.δ) ≤ capI V _ z n / kN V _ z n
            rw [le_div_iff₀ hK, add_mul, div_mul_cancel₀ _ hK.ne']
            unfold CompleteLoopVoteTree.capI iN
            linarith
          wage := fun j n => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (show V.prod.ω - (1 - lo) * lbar ≤ V.prod.ω - (1 - z n 2) * V.lam n by
              linarith [(split_posA h hz n).2.1]) (yN_posA h hz n).le) (lab_nonnegA h j n)
          pay := fun j n => by
            rw [hread]
            have hK := kN_posA h z n
            have hY := (yN_posA h hz n).le
            have hd' := mul_nonneg hd.le hK.le
            have h5 : V.prod.ω - (1 - z n 2) * V.lam n ≤ 1 := by
              have := mul_nonneg (sub_nonneg.mpr (((hz n).2.2.1.2.trans (V.keep.hi_le n)).trans h.thi_le_one))
                (h.lam_nonneg n)
              linarith [b.mreg.shares, b.mreg.α_pos, b.mreg.γ_pos]
            have h6 := mul_le_mul_of_nonneg_right h5 hY
            have h7 := b.mreg.Y_le_top (cap_posA h hz n) hK
            refine mul_le_mul_of_nonneg_left ?_ (lab_nonnegA h j n)
            show wgN V _ z n ≤ V.prod.top (kN V _ z n) + (1 - V.P.δ) * kN V _ z n
            unfold wgN
            unfold yN at h6 hY ⊢
            linarith
          goods := fun n => by
            rw [hread]
            have hK := kN_posA h z n
            have hY := yN_posA h hz n
            show CompleteLoopVoteTree.capI V _ z n / kN V _ z n * kN V _ z n + ∑ j, V.lab j n * wgN V _ z n ≤ _
            rw [div_mul_cancel₀ _ hK.ne', ← sum_mul, V.keep.lab_sum h.ℓ_sum n, one_mul]
            have h5 := (spN_boundsA h hz n (hz n).2.2.2).1
            have h6 := (rnN_boundsA h hz n).2
            have h7 := mul_nonneg (h.lam_nonneg n) hY.le
            have h8 := mul_le_mul_of_nonneg_right b.mreg.shares hY.le
            have h9 := b.mreg.Y_le_top (cap_posA h hz n) hK
            show CompleteLoopVoteTree.capI V _ z n + wgN V _ z n ≤ V.prod.top (kN V _ z n) + (1 - V.P.δ) * kN V _ z n
            unfold CompleteLoopVoteTree.capI wgN iN
            unfold yN at h6 h7 h8 ⊢
            linarith } }
  have h4 := family_range_from p ha hw hη b.δ_lt_one e hm hmm h0 hrow hF n hn
  rw [hv.clear n]
  exact ⟨(hψ n).trans h4.1, h4.2⟩

end BallotA

section NodeBoundsRound4

variable {V : VTree Nd I κ J} {lbar M ch m0 c : ℝ} {ψ : Nd → ℝ}
/-- **Every vote equilibrium in the band has these bounds below log
(PROVED).** Capital, capacity, returns, income and claims as
upstream; the consumption floor is `cons_floor_worker` for a
working household, paid by the goods cap hoisted to every node
below, the income floor and `first_order` against the zero-claims
rival. The floor is stated only where `0 < V.ℓ j`; a non-worker's
floor is not claimed. -/
theorem node_boundsA (h : VHypTA V lbar M ch ψ) (hm : 0 < m0) (hmK : m0 ≤ V.P.K0)
    (hψ : ∀ n, m0 ≤ ψ n) (hc : 0 < c) (hcT : c ≤ capTot V.P) (hcl : ∀ n, c ≤ V.cl n)
    (hβ1 : ∀ j, V.P.β j < 1) (hσ : ∀ j, V.σ j < 1)
    (hsum : ∀ n, (∃ k, V.tr.par k = some n) →
      ∑ k ∈ univ.filter (fun k => V.tr.par k = some n), V.pr k = V.pr n)
    (hroot : ∑ n ∈ univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1) {z : Plan Nd}
    {a : I → Nd → ℝ} (hv : VoteEq V plain z a)
    (hr : ∀ n, CompleteLoopVoteTree.Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) (n : Nd) :
    NodeBoundsA V lbar m0 M c ch z a n := by
  obtain ⟨MM, hz⟩ := in_boxA h ((voteEq_hold_iff hr).1.mpr hv)
  have ek := kN_plain (V := V) hr
  have es := spN_plain (V := V) hr
  have hk : ∀ n, m0 ≤ kFl V ψ n := fun n => by
    unfold kFl
    rcases V.tr.par n with _ | i
    · exact hmK
    · exact hψ i
  have hcf : ∀ n, c ≤ cFl V n := fun n => by
    unfold cFl
    rcases V.tr.par n with _ | i
    · exact hcT
    · exact hcl i
  have hn := nums_plain hr
  have hw0 : 0 < V.prod.ω - (1 - V.tlo) * lbar := sub_pos.mpr h.wage_ok
  have hY0 := h.mreg.Y_pos hc hm
  have hylow : ∀ j, 0 ≤ V.lq * yLow V.toVData lbar m0 c j := fun j =>
    mul_nonneg V.keep.lq_pos.le (mul_nonneg (h.ℓ_nonneg j) (mul_pos hw0 hY0).le)
  have hinc : ∀ j n, V.lq * yLow V.toVData lbar m0 c j ≤ (nums V plain z).2 j n := fun j n => by
    have h1 := (split_posA h hz n).2.1
    have h2 : V.prod.Y c m0 ≤ yN V (hold ψ M) z n :=
      h.mreg.Y_mono hc ((hcf n).trans (cap_memA h hz n).1) hm ((hk n).trans (kN_memA h z n).1)
    rw [← hn]
    show V.lq * (V.ℓ j * _) ≤ V.lab j n * _
    rw [← mul_assoc]
    exact mul_le_mul (V.keep.lab_low j n) (mul_le_mul h1 h2 hY0.le (split_posA h hz n).2.2.2.le)
      (mul_pos hw0 hY0).le (lab_nonnegA h j n)
  have hnum : ∀ n, (0 ≤ (nums V plain z).1 n ∧ (nums V plain z).1 n ≤ RbV V m0 M) ∧
      ∑ j, (nums V plain z).2 j n ≤ YbV V M := fun n => by
    have h1 := nums_memA (ybar := 0) h hm hk (fun j n => mul_nonneg (lab_nonnegA h j n) (mul_nonneg hw0.le
      (h.mreg.Y_pos (cFl_posA h n) (kFl_posA h n)).le)) hz
    rw [hn] at h1
    exact ⟨h1.1 n, h1.2.2 n⟩
  have hK := kN_memA h z n
  rw [ek] at hK
  have hK0 : 0 < kN V plain z n := by rw [← ek]; exact kN_posA h z n
  have hclaim : ∀ j n, 0 ≤ a j n := fun j n => ((hv.best j).1 n).1
  have hcons : ∀ j n, 0 < cons V z a j n := fun j n => (hv.best j).2.1 n
  -- all consumption and all claims carried out are at most the goods
  -- there, at every node: the cap `cons_floor_worker` spends
  have hgoods : ∀ n, ∑ j, cons V z a j n + ∑ j, a j n ≤ gTop V.toVData M := fun n => by
    have hK := kN_memA h z n
    rw [ek] at hK
    have hK0 : 0 < kN V plain z n := by rw [← ek]; exact kN_posA h z n
    have h1 := goods_cons h.x0_sum h.ℓ_sum h.mreg hv n hK0 (cap_posA h hz n)
    have h2 := spN_boundsA h hz n (hz n).2.2.2
    rw [es] at h2
    have hY : 0 < yN V plain z n := h.mreg.Y_pos (cap_posA h hz n) hK0
    have h3 := mul_nonneg (h.lam_nonneg n) hY.le
    have h4 := mul_nonneg h.mreg.uc_pos.le (lt_min (h.mreg.D_pos hK0) (cap_posA h hz n)).le
    have h5 := mul_nonneg (show 0 ≤ 1 - V.prod.α - V.prod.γ - V.prod.ω by linarith [h.mreg.shares]) hY.le
    have h6 : yN V plain z n ≤ V.prod.top M :=
      (h.mreg.Y_le_top (cap_posA h hz n) hK0).trans (h.mreg.top_mono hK0 hK.2)
    have h7 := mul_le_mul_of_nonneg_left hK.2 (sub_nonneg.mpr h.reg.δ_le_one)
    have h8 : 0 ≤ iN V plain z n := h2.1
    rw [← hv.clear n]
    unfold gTop
    linarith
  have hScons : ∀ n, 0 ≤ ∑ j, cons V z a j n :=
    fun n => sum_nonneg fun i _ => (hcons i n).le
  have hSclaim : ∀ n, 0 ≤ ∑ j, a j n :=
    fun n => sum_nonneg fun i _ => hclaim i n
  have hcapCons : ∀ j n, cons V z a j n ≤ gTop V.toVData M := fun j n =>
    le_trans (single_le_sum (f := fun j => cons V z a j n)
      (fun i _ => (hcons i n).le) (mem_univ j))
      (by linarith [hgoods n, hSclaim n])
  have hcapClaim : ∀ j n, a j n ≤ gTop V.toVData M := fun j n =>
    le_trans (single_le_sum (f := fun j => a j n)
      (fun i _ => hclaim i n) (mem_univ j))
      (by linarith [hgoods n, hScons n])
  refine ⟨⟨(hk n).trans hK.1, hK.2⟩, ⟨(hcf n).trans (cap_memA h hz n).1, (cap_memA h hz n).2⟩,
    (hnum n).1, fun j => ⟨hinc j n, ?_⟩,
    fun j => ⟨fun hℓ => cons_floor_worker h hv hm hc j hℓ (hσ j) (hβ1 j)
      (hinc j) (fun n => (hnum n).1.1) (fun n => hcapCons j n) hsum hroot n,
      hcapCons j n⟩,
    fun j => ⟨hclaim j n, hcapClaim j n⟩⟩
  · exact (single_le_sum (f := fun j => (nums V plain z).2 j n)
      (fun i _ => (hylow i).trans (hinc i n)) (mem_univ j)).trans (hnum n).2

end NodeBoundsRound4

section BandsRound4

variable {D : VData I κ J} {lbar : ℝ}

omit [Fintype Nd] [DecidableEq Nd] in
/-- **The consumption floor in `NodeBoundsA` is positive (PROVED)**
for a working household below log, by `cLowA_pos` and `KbA_pos`
applied by name: the floor is not hollow. Patience below one is
the `β < 1` that `VoteBaseA` carries into `bands_sigA`. -/
theorem nodeBoundsA_floor_pos {V : VTree Nd I κ J} {m0 c M ch : ℝ} {j : I} {n : Nd}
    (h : VHypTA V lbar M ch (fun _ => m0)) (hm0 : 0 < m0) (hc : 0 < c)
    (hM : 0 ≤ M) (hℓ : 0 < V.ℓ j) (hβ1 : V.P.β j < 1) :
    0 < cLowA (V.σ j) (V.P.β j ^ V.tr.rank n * V.pr n) (KbA V lbar m0 c M j) := by
  have hyLow : 0 < yLow V.toVData lbar m0 c j :=
    mul_pos hℓ (mul_pos (sub_pos.mpr h.wage_ok) (h.mreg.Y_pos hc hm0))
  have hg : 0 < gTop V.toVData M := by
    unfold gTop
    exact add_pos_of_pos_of_nonneg (top_posA h)
      (mul_nonneg (sub_nonneg.mpr h.reg.δ_le_one) hM)
  exact cLowA_pos (h.σ_pos j)
    (mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n))
    (KbA_pos hg hβ1 V.keep.lq_pos hyLow)

omit [Fintype Nd] [DecidableEq Nd] in
/-- **NEGATIVE: no labour, no floor.** Dropping `0 < ℓ j` kills the
consumption floor of `NodeBoundsA`: at `ℓ j = 0` the income floor
`yLow` is zero, the pinned `KbA` is zero, and `cLowA` at `K = 0`
is zero. That is why `BandsA` carries every household working; a
non-worker's floor and equilibrium are OPEN and not claimed. -/
theorem nonworker_floor_zero_NEGATIVE {V : VTree Nd I κ J} {m0 c M π : ℝ} {j : I}
    (hσ0 : 0 < V.σ j) (hℓ : V.ℓ j = 0) :
    cLowA (V.σ j) π (KbA V lbar m0 c M j) = 0 := by
  have hK : KbA V lbar m0 c M j = 0 := by
    unfold KbA yLow
    rw [hℓ]
    simp
  rw [hK]
  exact cLowA_zero_K_NEGATIVE hσ0

/-- **One band for all curvatures below log (PROVED).** The band
for capital and the floors under compute found once from
`VoteBaseA`, with every household working, serve every economy
that differs from `D` only in having curvatures `0 < s j < 1` at
most `D.σ j`: `BandsA` at the same universe as `Bands`, carrying
`VoteBaseA`, all working, and `0 < σ < 1` for the economy served,
so `β < 1` comes from `VoteBaseA`. Composed from
`bands_sigA_hyp` (edges, standing conditions, `m ≤ D.P.K0`,
`cT = q * D.prod.D m0`), `ballot_range_fromA` through
`family_range_from`, `vote_equilibrium_on_treeA` through
`held_exists_workersA` and `voteEq_hold_iff`, and `node_boundsA`
through `cons_floor_worker`. No non-worker mix, no `best_low`,
no mixed curvature across log, no log, no infinite horizon. -/
theorem bands_sigA.{u} [Nonempty I] (b : VoteBaseA D lbar)
    (hℓ : ∀ j, 0 < D.ℓ j) (k : ℕ) :
    ∃ m0 M c cT ch, ∀ s : I → ℝ, (∀ j, 0 < s j ∧ s j < 1 ∧ s j ≤ D.σ j) →
      BandsA.{u} (sigD D s) lbar k m0 M c cT ch := by
  obtain ⟨m0, M, c, cT, ch, q, m, hm, hmK, hKM, hc, hccT, hq0, hq1, hmpos,
    hm0eq, hmK0, hcTeq, hqcap, hsig⟩ := bands_sigA_hyp.{u} b k
  refine ⟨m0, M, c, cT, ch, fun s hs => ?_⟩
  obtain ⟨e_m, -, hypV⟩ := hsig s
    (fun j => ⟨(hs j).1, (hs j).2.1.ne, (hs j).2.2⟩)
  have hbS : VoteBaseA (sigD D s) lbar :=
    voteBaseA_sig b (fun j => ⟨(hs j).1, (hs j).2.1.ne⟩)
  refine ⟨hbS, hℓ, fun j => ⟨(hs j).1, (hs j).2.1⟩, hm, hmK, hKM, hc, hccT,
    fun j => ?_, fun Nd _ _ V hV hcl t hroot => ?_⟩
  · show 0 < yLow (sigD D s) lbar m0 c j
    unfold yLow
    exact mul_pos (hℓ j)
      (mul_pos (sub_pos.mpr b.wage_ok) (b.mreg.Y_pos hc hm))
  · obtain ⟨D', tr, lam, kap, pr, cl, lq, lab, lo', hi', rl, keep⟩ := V
    obtain rfl : D' = sigD D s := hV
    set V : VTree Nd I κ J :=
      ⟨sigD D s, tr, lam, kap, pr, cl, lq, lab, lo', hi', rl, keep⟩ with hVd
    have h : VHypTA V lbar M ch (fun _ => m0) := hypV Nd V rfl hcl t
    have hbV : VoteBaseA V.toVData lbar := hbS
    have hσV : ∀ j, V.σ j < 1 := fun j => (hs j).2.1
    have hℓV : ∀ j, 0 < V.ℓ j := hℓ
    have hrange : RangeIn V (fun _ => m0) M := by
      have h' : VHypTA V lbar M ch (fun _ => m * (1 - V.P.δ) ^ k) := by
        have h2 := h
        rw [hm0eq] at h2
        exact h2
      have hr0 : RangeIn V (fun _ => m * (1 - V.P.δ) ^ k) M :=
        ballot_range_fromA hbV.toBaseA le_rfl le_rfl hbV.cap_ok
          hbV.wage_ok hq0 hq1 e_m hmpos le_rfl h' (fun _ _ => Or.inl hmK0)
          t.rows t.pr_sum
          (by show q * D.prod.D (m * (1 - D.P.δ) ^ k) ≤ capTot D.P
              rw [← hm0eq]; exact hqcap)
          (by intro n
              show q * D.prod.D (m * (1 - D.P.δ) ^ k) ≤ V.cl n
              rw [hcl, ← hm0eq, ← hcTeq])
      intro z a hv n hn
      have hv' : VoteEq V (hold (fun _ => m * (1 - V.P.δ) ^ k) M) z a := by
        show VoteEq V (hold (fun _ => m * (1 - D.P.δ) ^ k) M) z a
        rw [← hm0eq]; exact hv
      have hle := hr0 z a hv' n hn
      exact ⟨by show m0 ≤ z n 0; rw [hm0eq]; exact hle.1, hle.2⟩
    refine ⟨h, vote_equilibrium_on_treeA h hσV hℓV hrange,
      fun z a hv hr n => ?_⟩
    exact node_boundsA h hm hmK (fun _ => le_rfl) hc
      (hccT.trans (by show cT ≤ capTot D.P; rw [hcTeq]; exact hqcap))
      (fun n => by show c ≤ V.cl n; rw [hcl]; exact hccT)
      hbV.β_lt_one hσV t.pr_sum hroot hv hr n

/-- **The band below log at the economy's own curvatures
(PROVED)**, composed from `bands_sigA` at `s = D.σ`: from
`VoteBaseA`, every household working and every curvature below
one, constants serve every finite tree at the `Bands` universe,
with a vote equilibrium, slopes, capital in the band and
`NodeBoundsA` at every node. -/
theorem bandsA_of_voteBaseA.{u} [Nonempty I] (b : VoteBaseA D lbar)
    (hℓ : ∀ j, 0 < D.ℓ j) (hσ : ∀ j, D.σ j < 1) (k : ℕ) :
    ∃ m0 M c cT ch, BandsA.{u} D lbar k m0 M c cT ch := by
  have hband : ∃ m0 M c cT ch, ∀ s : I → ℝ,
      (∀ j, 0 < s j ∧ s j < 1 ∧ s j ≤ D.σ j) →
      BandsA.{u} (sigD D s) lbar k m0 M c cT ch := bands_sigA b hℓ k
  obtain ⟨m0, M, c, cT, ch, h⟩ := hband
  exact ⟨m0, M, c, cT, ch,
    h D.σ (fun j => ⟨b.σ_pos j, hσ j, le_rfl⟩)⟩

/-- **Witness: the yearly town at curvature `1 / 2` (PROVED).**
The yearly economy of `CompleteLoopVoteTreeWitness.yearD`, both
households working, levy at most `1 / 50`, at most one closure in
a row, with every curvature set to `1 / 2` instead of two: one
band serves every finite tree, with vote equilibria and
`NodeBoundsA`, by `bands_sigA` applied by name to
`VoteBaseA.of_voteBase yearD_base`. This is an economy witness,
not only a utility witness; the infinite horizon is not claimed. -/
theorem witness_yearly_half :
    ∃ m0 M c cT ch,
      BandsA.{0} (sigD CompleteLoopVoteTreeWitness.yearD (fun _ => 1 / 2))
        (1 / 50) 1 m0 M c cT ch ∧
      (∀ j, (sigD CompleteLoopVoteTreeWitness.yearD (fun _ => 1 / 2)).σ j
        = 1 / 2) ∧
      ∀ j, 0 < (sigD CompleteLoopVoteTreeWitness.yearD (fun _ => 1 / 2)).ℓ j := by
  obtain ⟨m0, M, c, cT, ch, h⟩ := bands_sigA.{0}
    (VoteBaseA.of_voteBase CompleteLoopVoteTreeWitness.yearD_base)
    (fun j => by show (0 : ℝ) < 1 / 2; norm_num) 1
  exact ⟨m0, M, c, cT, ch,
    h (fun _ => 1 / 2) (fun j => ⟨by norm_num, by norm_num,
      by show (1 / 2 : ℝ) ≤ 2; norm_num⟩),
    fun j => rfl,
    fun j => by show (0 : ℝ) < 1 / 2; norm_num⟩

end BandsRound4

end Round4

end CoreBelowLog

#print axioms CoreBelowLog.u_zero
#print axioms CoreBelowLog.floor_le
#print axioms CoreBelowLog.floor_lt_of_pos
#print axioms CoreBelowLog.eq_floor_iff
#print axioms CoreBelowLog.monoOn
#print axioms CoreBelowLog.strictMonoOn
#print axioms CoreBelowLog.continuousOn_Ici
#print axioms CoreBelowLog.tendsto_zero_right
#print axioms CoreBelowLog.not_tendsto_atBot
#print axioms CoreBelowLog.tendsto_atTop
#print axioms CoreBelowLog.floor_le_flatBelow
#print axioms CoreBelowLog.flatBelow_no_upper_bound
#print axioms CoreBelowLog.corner_support
#print axioms CoreBelowLog.support_at_zero
#print axioms CoreBelowLog.interior_best_at_price
#print axioms CoreBelowLog.corner_not_best
#print axioms CoreBelowLog.discounted_floor
#print axioms CoreBelowLog.patient_automatic
#print axioms CoreBelowLog.floor_fails_above_log_NEGATIVE
#print axioms CoreBelowLog.witness_half
#print axioms CoreBelowLog.flatA_eq_of_nonneg
#print axioms CoreBelowLog.flatA_of_nonpos
#print axioms CoreBelowLog.flatA_floor
#print axioms CoreBelowLog.flatA_continuous
#print axioms CoreBelowLog.flatA_mono
#print axioms CoreBelowLog.flatA_sconc
#print axioms CoreBelowLog.uE_zero_NEGATIVE
#print axioms CoreBelowLog.cLowA_pos
#print axioms CoreBelowLog.cLow_fails_below_log_NEGATIVE
#print axioms CoreBelowLog.uN_floorA
#print axioms CoreBelowLog.best_posA
#print axioms CoreBelowLog.best_floorA
#print axioms CoreBelowLog.BaseA.of_base
#print axioms CoreBelowLog.VoteBaseA.of_voteBase
#print axioms CoreBelowLog.voteBaseA_sig
#print axioms CoreBelowLog.full_primA
#print axioms CoreBelowLog.votes_edgesA
#print axioms CoreBelowLog.edges_sigA
#print axioms CoreBelowLog.hyp_of_baseA
#print axioms CoreBelowLog.house_hypA
#print axioms CoreBelowLog.exists_bestA_flat
#print axioms CoreBelowLog.bands_sigA_hyp
#print axioms CoreBelowLog.witness_round2
#print axioms CoreBelowLog.cLowA_zero_K_NEGATIVE
#print axioms CoreBelowLog.KbA_pos
#print axioms CoreBelowLog.crra_chord
#print axioms CoreBelowLog.cN_mix_eq
#print axioms CoreBelowLog.mix_lower
#print axioms CoreBelowLog.best_pos_of_safe
#print axioms CoreBelowLog.ain_zero_nonneg
#print axioms CoreBelowLog.limits_zero
#print axioms CoreBelowLog.cN_zero_ge
#print axioms CoreBelowLog.limits_of_feasible
#print axioms CoreBelowLog.feasible_of_limits_nonneg
#print axioms CoreBelowLog.valA_flatA_eq_uN
#print axioms CoreBelowLog.clm_bestN_below
#print axioms CoreBelowLog.exists_bestN_below
#print axioms CoreBelowLog.best_floor_of_safe
#print axioms CoreBelowLog.cons_floor_worker
#print axioms CoreBelowLog.no_income_no_positivity_NEGATIVE
#print axioms CoreBelowLog.witness_round3
#print axioms CoreBelowLog.held_exists_workersA
#print axioms CoreBelowLog.vote_equilibrium_on_treeA
#print axioms CoreBelowLog.ballot_range_fromA
#print axioms CoreBelowLog.node_boundsA
#print axioms CoreBelowLog.nodeBoundsA_floor_pos
#print axioms CoreBelowLog.nonworker_floor_zero_NEGATIVE
#print axioms CoreBelowLog.bands_sigA
#print axioms CoreBelowLog.bandsA_of_voteBaseA
#print axioms CoreBelowLog.witness_yearly_half
