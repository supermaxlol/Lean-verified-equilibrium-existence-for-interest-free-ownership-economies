/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CrraGeneralSigma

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

## Limits

- **PARTIAL.** This is the utility-floor package only. The complete
  loop with curvature below one remains **OPEN**: the core's
  `Base.sigma_gt_one`, the household and bounds files, and the cut
  argument still assume curvature above one in the places the
  impact map names, and no theorem here touches them.
- No best plan, no equilibrium, no votes, no prices are proved
  here. `interior_best_at_price` and `corner_not_best` are
  one-period statements at a given price, not a household problem
  over dates.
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
