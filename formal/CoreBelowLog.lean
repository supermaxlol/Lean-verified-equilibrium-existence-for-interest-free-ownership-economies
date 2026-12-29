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
(`CoreAnyCurvature`). Curvature below one, `0 < σ < 1`, is open.
The core's route above one flattens utility below a floor `d` and
spends three facts that all reverse below log: flattened utility is
bounded above (`CompleteLoopTreeRange.flat_le`, needing `1 < σ`),
utility falls without bound at zero consumption
(`CompleteLoopTreeRange.crra_bot`, needing `1 < σ`), and a small
enough floor makes eating almost nothing bad enough to rule out
(`exists_low`, `clamp_hyp`, with `Λ` a sum of terms `1 / (σ - 1)`).

Below log none of that is needed, because the utility itself is
bounded below. This file proves the replacement package, in the
core's own utility `CrraGeneralSigma.crraUtility`, that a below-log
existence route can spend instead of flattening. It does not prove
that existence.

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
| Consumption floor `cLowA σ (π n) K` | PAID conditional: gain from doubling by `corner_support`; loss bound `K` NOWHERE in the tree yet, must be paid by node wealth, `gTop`, return caps, discounting, depreciation slack |
| Positive consumption in `BestN` | NOWHERE yet from `δ = 0` best plan; `best_posA` conditional on the same perturbation rival |
| Finite vote equilibrium in `BandsA` | NOWHERE: stated, OPEN; held fixed point and range under `VHypTA` not proved |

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
  (`bands_sigA_hyp`); the equilibrium and bounds inside `BandsA`
  are not proved.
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
- `best_posA`, `best_floorA`, `cLowA` (**PROVED**, conditional):
  finite best-plan positivity and a consumption floor from Inada
  marginal utility. If a rival plan can raise consumption at node
  `n` by `eps` (resp. double it) while losing at most `K * eps`
  (resp. `K * c n`) of weighted utility elsewhere, a best plan
  consumes a positive amount at `n` (resp. at least
  `cLowA sigma (pi n) K = (pi n / (2^sigma * K))^(1/sigma)`).
  The gain is paid by `corner_support`; the loss bound `K` is a
  named hypothesis, not yet paid in the tree.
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

## Limits

- **PARTIAL.** Round 1 was the utility-floor package. Round 2 adds
  the parallel condition structures, band edges, flat levels, the
  well-posed household problem at `delta = 0`, and conditional
  positivity/floor. The complete loop with curvature below one
  remains **OPEN**, and so does the finite vote equilibrium:
  `BandsA` is stated, not proved. What is missing is named:
  (i) paying the loss bound `K` in the tree from node wealth,
  the goods cap `gTop`, return caps, discounting and depreciation
  slack, i.e. the perturbation rival inside `Limits`;
  (ii) converting the `delta = 0` best plan in fractions
  (consumption at least zero) into `BestN` (consumption positive),
  which is exactly (i) applied at every node;
  (iii) the held-equilibrium fixed point and range argument under
  `VHypTA`, whose lemmas are stated for `VHypT`;
  (iv) node bounds with `cLowA` in place of `cLow`.
- No equilibrium, no votes and no prices are proved here.
  `interior_best_at_price` and `corner_not_best` are one-period
  statements at a given price.
- `discounted_floor` bounds finite sums below. It does not define
  an infinite-horizon value, and gives no upper bound: a plan
  eating without bound has utility without bound (`tendsto_atTop`).
- Curvature is one number `σ` here, the same at every date.
  Households differing in curvature below log are not treated.
- The witness is at the utility level, not an economy. No economy
  with curvature below one is shown to have an outcome.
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

/-- **Positivity from Inada (PROVED, conditional).** If at node `n`
consumption can be raised by any small `ε` at a weighted utility
loss of at most `K * ε` elsewhere, a best plan consumes a
positive amount at `n`. The rival's feasibility in the tree is
the named hypothesis; the gain `ε ^ (1 - σ) / (1 - σ)` beats any
linear loss, by `corner_support`'s floor at the corner. -/
theorem best_posA (hσ0 : 0 < σ) (hσ : σ < 1) (hπ : 0 < π n) {K : ℝ}
    (hc : ∀ k, 0 ≤ c k)
    (hbest : ∀ d : Nd → ℝ, (∀ k, 0 ≤ d k) →
      ∑ k, π k * crraUtility σ (d k) ≤ ∑ k, π k * crraUtility σ (c k))
    (hpert : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ d : Nd → ℝ, (∀ k, 0 ≤ d k) ∧ ε ≤ d n ∧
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
  obtain ⟨d, hd0, hdn, hloss⟩ := hpert ε hε hε1.le
  have hgain : π n * crraUtility σ (d n) ≤ π n * crraUtility σ (c n) + K * ε := by
    have := hbest d hd0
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

/-- **The floor `cLowA` at a best plan (PROVED, conditional).**
If consumption at `n` can be doubled at a weighted utility loss
of at most `K * c n` elsewhere, then `cLowA σ (π n) K ≤ c n`.
The gain from doubling is at least `2 ^ (-σ) * c n ^ (1 - σ)`,
by `corner_support` at `2 * c n`. -/
theorem best_floorA (hσ0 : 0 < σ) (hσ : σ < 1) (hπ : 0 < π n) {K : ℝ} (hK : 0 < K)
    (hcn : 0 < c n)
    (hbest : ∀ d : Nd → ℝ, (∀ k, 0 ≤ d k) →
      ∑ k, π k * crraUtility σ (d k) ≤ ∑ k, π k * crraUtility σ (c k))
    (hpert : ∃ d : Nd → ℝ, (∀ k, 0 ≤ d k) ∧ d n = 2 * c n ∧
      (∑ k, π k * crraUtility σ (d k)) - π n * crraUtility σ (d n)
        ≥ (∑ k, π k * crraUtility σ (c k)) - π n * crraUtility σ (c n) - K * c n) :
    cLowA σ (π n) K ≤ c n := by
  obtain ⟨d, hd0, hdn, hloss⟩ := hpert
  have hgain : π n * (crraUtility σ (2 * c n) - crraUtility σ (c n)) ≤ K * c n := by
    have := hbest d hd0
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
consumption `BestN` asks for is OPEN: it is `best_posA` with the
perturbation rival paid in the tree. -/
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

/-- **Bounds at a node below log**, `NodeBounds` with `cLowA` in
place of `cLow`. `Kb j` is the loss bound of `best_floorA` for
household `j`; paying it in the tree is OPEN, so this structure
is stated, not proved to hold in an equilibrium. -/
structure NodeBoundsA (V : VTree Nd I κ J) (lbar m0 M c ch : ℝ) (Kb : I → ℝ)
    (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) : Prop where
  capital : m0 ≤ kN V plain z n ∧ kN V plain z n ≤ M
  capacity : c ≤ cap V z n ∧ cap V z n ≤ ch
  returns : 0 ≤ (nums V plain z).1 n ∧ (nums V plain z).1 n ≤ RbV V m0 M
  income : ∀ j, V.lq * yLow V.toVData lbar m0 c j ≤ (nums V plain z).2 j n ∧
    (nums V plain z).2 j n ≤ YbV V M
  consumption : ∀ j, cLowA (V.σ j) (V.P.β j ^ V.tr.rank n * V.pr n) (Kb j)
      ≤ cons V z a j n ∧ cons V z a j n ≤ gTop V.toVData M
  claims : ∀ j, 0 ≤ a j n ∧ a j n ≤ gTop V.toVData M

/-- **Constants that serve every tree below log**, `Bands` with
`VHypTA` and `NodeBoundsA`. Stated as the target; the equilibrium
and bounds inside it are OPEN. `bands_sigA_hyp` proves the
standing-conditions and edges part for every lower curvature. -/
def BandsA (D : VData I κ J) (lbar : ℝ) (k : ℕ) (m0 M c cT ch : ℝ) (Kb : I → ℝ) :
    Prop :=
  0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧ c ≤ cT ∧
    (∀ j, 0 < D.ℓ j → 0 < yLow D lbar m0 c j) ∧
    ∀ (Nd : Type) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J), V.toVData = D →
      V.cl = (fun _ => cT) → TreeOK V.tr V.lam V.kap V.pr lbar k →
      ∑ n ∈ Finset.univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1 →
      VHypTA V lbar M ch (fun _ => m0) ∧
      (∃ z a, VoteEq V plain z a ∧ Slopes V plain z a ∧
        ∀ n, Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      ∀ z a, VoteEq V plain z a →
        (∀ n, Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) →
        ∀ n, NodeBoundsA V lbar m0 M c ch Kb z a n

/-- **One band of edges and standing conditions for all lower
curvatures (PROVED, PARTIAL).** The `bands_sigA` increment that
is proved: constants chosen once serve every curvature vector
`s` with `0 < s j ∧ s j ≠ 1 ∧ s j ≤ D.σ j`, below log included,
for the capital edges and for `VHypTA` on every tree. The finite
vote equilibrium inside `BandsA` remains OPEN. -/
theorem bands_sigA_hyp [Nonempty I] {D : VData I κ J} {lbar : ℝ}
    (b : VoteBaseA D lbar) (k : ℕ) :
    ∃ m0 M c cT ch q, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧ c ≤ cT ∧
      0 < q ∧ q ≤ 1 ∧
      ∀ s : I → ℝ, (∀ j, 0 < s j ∧ s j ≠ 1 ∧ s j ≤ D.σ j) →
        FamEdges (full (sigD D s))
          ((1 - D.topUp) * (D.prod.α - D.thi * lbar))
          (D.prod.ω - (1 - D.tlo) * lbar)
          ((q * (1 - D.P.δ) ^ k) ^ D.prod.g)
          ((1 - D.P.δ) ^ k) m0 M ∧
        ∀ (Nd : Type) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J),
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
  refine ⟨m0, M, min c (capTot D.P), c, max (capTot D.P) (D.prod.D M), q,
    hm, hmK, h5, hcm, min_le_left _ _, hq0, hq1,
    fun s hs' => ⟨?_, fun Nd _ _ V hV hcl t => ?_⟩⟩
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
