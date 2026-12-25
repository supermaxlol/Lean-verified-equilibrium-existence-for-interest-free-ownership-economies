import Mathlib

/-! Stage 525: a pooling rate that households foresee, for any period model.

**Status: PARTIAL.**

Stage 524 does not let households foresee the pooling rate when they buy. Suppose households anticipate a rate
`r`, buy, produce, file and vote, and the vote returns `V r`. A foreseen rate is a fixed point `V r = r`. Stage 520
proves one exists under common beliefs and log utility. Here, for any beliefs and risk aversions:

(i) `fixed_of_continuous`: if `V` is continuous on `[0,1]` with values in `[0,1]`, a foreseen rate exists.
(ii) `fixed_of_monotone`: if `V` is increasing (a higher anticipated rate never lowers the vote), one exists
     without continuity.
(iii) `no_fixed`: a map that is neither has none, so some condition is needed.
(iv) `least_fixed`: under (ii) there is a least foreseen rate.

Limits: whether the vote of stage 524 is continuous or increasing in the anticipated rate is not proved here; the
vote there is a selection from undefeated choices and may jump. So for stage 524 the result is conditional. -/
noncomputable section
open Set

namespace ForeseenRate

/-- (i) Continuous votes have a foreseen rate. -/
theorem fixed_of_continuous {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 1))
    (hmap : ∀ x ∈ Icc (0 : ℝ) 1, V x ∈ Icc (0 : ℝ) 1) : ∃ r ∈ Icc (0 : ℝ) 1, V r = r := by
  have hG : ContinuousOn (fun x => V x - x) (Icc 0 1) := hV.sub continuousOn_id
  have h0 : 0 ≤ V 0 - 0 := by linarith [(hmap 0 ⟨le_rfl, zero_le_one⟩).1]
  have h1 : V 1 - 1 ≤ 0 := by linarith [(hmap 1 ⟨zero_le_one, le_rfl⟩).2]
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' zero_le_one hG ⟨h1, h0⟩
  exact ⟨r, hr, by simp only at hr0; linarith⟩

/-- (ii) Increasing votes have a foreseen rate. -/
theorem fixed_of_monotone {V : ℝ → ℝ} (hV : MonotoneOn V (Icc 0 1))
    (hmap : ∀ x ∈ Icc (0 : ℝ) 1, V x ∈ Icc (0 : ℝ) 1) : ∃ r ∈ Icc (0 : ℝ) 1, V r = r := by
  set T := {x | x ∈ Icc (0 : ℝ) 1 ∧ x ≤ V x} with hT
  have h0 : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, (hmap 0 ⟨le_rfl, zero_le_one⟩).1⟩
  have hbdd : BddAbove T := ⟨1, fun x hx => hx.1.2⟩
  set s := sSup T with hs
  have hs0 : 0 ≤ s := le_csSup hbdd h0
  have hs1 : s ≤ 1 := csSup_le ⟨0, h0⟩ fun x hx => hx.1.2
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hs1⟩
  have hle : s ≤ V s := csSup_le ⟨0, h0⟩ fun x hx =>
    le_trans hx.2 (hV hx.1 hsI (le_csSup hbdd hx))
  have hVs := hmap s hsI
  have hge : V s ≤ s := le_csSup hbdd ⟨hVs, hV hsI hVs hle⟩
  exact ⟨s, hsI, le_antisymm hge hle⟩

/-- (iv) Under (ii) the infimum of rates the vote does not raise is the least foreseen rate. -/
theorem least_fixed {V : ℝ → ℝ} (hV : MonotoneOn V (Icc 0 1))
    (hmap : ∀ x ∈ Icc (0 : ℝ) 1, V x ∈ Icc (0 : ℝ) 1) :
    ∃ r ∈ Icc (0 : ℝ) 1, V r = r ∧ ∀ x ∈ Icc (0 : ℝ) 1, V x = x → r ≤ x := by
  set T := {x | x ∈ Icc (0 : ℝ) 1 ∧ V x ≤ x} with hT
  have h1 : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, (hmap 1 ⟨zero_le_one, le_rfl⟩).2⟩
  have hbdd : BddBelow T := ⟨0, fun x hx => hx.1.1⟩
  set s := sInf T with hs
  have hs1 : s ≤ 1 := csInf_le hbdd h1
  have hs0 : 0 ≤ s := le_csInf ⟨1, h1⟩ fun x hx => hx.1.1
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hs1⟩
  have hle : V s ≤ s := le_csInf ⟨1, h1⟩ fun x hx =>
    le_trans (hV hsI hx.1 (csInf_le hbdd hx)) hx.2
  have hVs := hmap s hsI
  have hge : s ≤ V s := csInf_le hbdd ⟨hVs, hV hVs hsI hle⟩
  refine ⟨s, hsI, le_antisymm hle hge, fun x hx hfx => csInf_le hbdd ⟨hx, hfx.le⟩⟩

/-- (iii) A vote that jumps down has no foreseen rate. -/
theorem no_fixed : ¬ ∃ r ∈ Icc (0 : ℝ) 1, (if r < 1 / 2 then (1 : ℝ) else 0) = r := by
  rintro ⟨r, hr, h⟩
  by_cases h2 : r < 1 / 2
  · simp only [h2, ↓reduceIte] at h; linarith
  · simp only [h2, ↓reduceIte] at h; linarith

/-- Witness: the vote `V x = (x + 1) / 2` is continuous on `[0,1]`, maps it into
itself, and `fixed_of_continuous` gives it a foreseen rate. -/
theorem fixed_of_continuous_witness :
    ∃ V : ℝ → ℝ, ContinuousOn V (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, V x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ r ∈ Set.Icc (0 : ℝ) 1, V r = r := by
  refine ⟨fun x => (x + 1) / 2,
    ((continuous_id.add continuous_const).div_const 2).continuousOn,
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
  exact fixed_of_continuous ((continuous_id.add continuous_const).div_const 2).continuousOn
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)

/-- NEGATIVE: dropping the named hypothesis `hmap` (values in `[0,1]`), the
continuous vote `V x = 2` has no foreseen rate in `[0,1]`. -/
theorem fixed_of_continuous_NEGATIVE :
    ∃ V : ℝ → ℝ, ContinuousOn V (Set.Icc 0 1) ∧
      ¬ (∀ x ∈ Set.Icc (0 : ℝ) 1, V x ∈ Set.Icc (0 : ℝ) 1) ∧
      ¬ ∃ r ∈ Set.Icc (0 : ℝ) 1, V r = r := by
  refine ⟨fun _ => 2, continuousOn_const, fun h => by
    have := (h 0 ⟨le_rfl, zero_le_one⟩).2; norm_num at this, ?_⟩
  rintro ⟨r, hr, h⟩
  simp only at h
  linarith [hr.2]

end ForeseenRate

end

#print axioms ForeseenRate.fixed_of_continuous
#print axioms ForeseenRate.fixed_of_monotone
#print axioms ForeseenRate.least_fixed
#print axioms ForeseenRate.no_fixed
#print axioms ForeseenRate.fixed_of_continuous_witness
#print axioms ForeseenRate.fixed_of_continuous_NEGATIVE
