/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopHoursMarket
import CompleteLoopVoteCRRAChain

/-!
# Votes when households choose their hours

The votes of `CompleteLoopVoteCRRA` take their production side as an input.
This file gives them the one where households choose their hours
(`CompleteLoopHoursMarket`), and carries every result across.

**Labour's part of the levy is a head charge here.** It is owed by labour
share, whatever hours are worked. So the split changes who pays and not how
much is worked, and the vote on it still divides a fixed amount.
`levy_on_hours_moves_output_NEGATIVE` shows what goes if it is collected on
hours: output moves with the split. That case is **OPEN**.

- `cd_reg` (**PROVED**): output that is the smaller of two power branches,
  meeting where compute earns its running cost, meets the votes' conditions.
- `hoursMkt_reg`, `hours_out`, `hours_rent`, `hours_income` (**PROVED**):
  production at chosen hours is one of these, and its output, rent and pay
  net of the cost of work are those of the cleared labour market.
- `hours_own` (**PROVED**): owners gain less than compute costs once demand
  is met. `owners_keep_scarce5` asks for this, and with chosen hours it
  always holds.
- `hours_votes_exist` (**PROVED**): a vote equilibrium exists, the milestone
  chain closes at every date, the labour market clears at chosen hours, and
  no household has a better plan of consumption, hours and claims.

**Limits.** Wealth does not change hours. The levy rate `τ` of `HEcon` is not
used. The conditions of `CBase`, the capital range among them, are still
assumed. The witness is in `CompleteLoopVoteHoursWitness`.
-/

namespace CompleteLoopVoteHours

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopJoins CompleteLoopVoteEconomy CompleteLoopVoteMarket CompleteLoopHours
  CompleteLoopHoursMarket CompleteLoopVoteHouseholds CompleteLoopVoteBallot
  CompleteLoopVoteCRRA CompleteLoopVoteCRRAExistence CompleteLoopVoteCRRAChain
  InstitutionalAccessControl EndogenousLoopGaps CompleteLoopCore CompleteLoopCRRADated
open CompleteLoopSavingWorkers (lamI)

/-! ## Production with two power branches -/

/-- Output `min (A1 K^θ) (A2 K^a C^g)`, compute paid the share `γ`. -/
noncomputable def cd (α γ ω uc A1 A2 θ a g : ℝ) : Mkt where
  Y := fun C K => min (A1 * K ^ θ) (A2 * K ^ a * C ^ g)
  rn := fun C K => γ * min (A1 * K ^ θ) (A2 * K ^ a * C ^ g) - uc * min (γ * (A1 * K ^ θ) / uc) C
  D := fun K => γ * (A1 * K ^ θ) / uc
  top := fun K => A1 * K ^ θ
  bs := fun K => A2 * K ^ a
  α := α
  γ := γ
  ω := ω
  g := g
  uc := uc

/-- **Such a production side meets the votes' conditions (PROVED)** when the
two branches meet where compute earns its running cost. -/
theorem cd_reg {α γ ω uc A1 A2 θ a g : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hω : 0 < ω)
    (hs : α + γ + ω ≤ 1) (hg1 : g < 1) (hγg : γ ≤ g) (hu : 0 < uc) (hA1 : 0 < A1) (hA2 : 0 < A2)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (meet : ∀ {K : ℝ}, 0 < K → A2 * K ^ a * (γ * (A1 * K ^ θ) / uc) ^ g = A1 * K ^ θ) :
    MktReg (cd α γ ω uc A1 A2 θ a g) := by
  have hg0 : 0 < g := hγ.trans_le hγg
  have hT : ∀ {K : ℝ}, 0 < K → 0 < A1 * K ^ θ := fun hK => mul_pos hA1 (Real.rpow_pos_of_pos hK _)
  have hB : ∀ {K : ℝ}, 0 < K → 0 < A2 * K ^ a := fun hK => mul_pos hA2 (Real.rpow_pos_of_pos hK _)
  have hD : ∀ {K : ℝ}, 0 < K → 0 < γ * (A1 * K ^ θ) / uc := fun hK =>
    div_pos (mul_pos hγ (hT hK)) hu
  have hTm : ∀ {K K' : ℝ}, 0 < K → K ≤ K' → A1 * K ^ θ ≤ A1 * K' ^ θ := fun hK h =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK.le h hθ0.le) hA1.le
  have hBm : ∀ {K K' : ℝ}, 0 < K → K ≤ K' → A2 * K ^ a ≤ A2 * K' ^ a := fun hK h =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK.le h ha0.le) hA2.le
  have hTd : ∀ {K K' : ℝ}, 0 < K → K ≤ K' → A1 * K' ^ θ / K' ≤ A1 * K ^ θ / K := fun hK h => by
    have hK' := hK.trans_le h
    rw [mul_div_assoc, mul_div_assoc, ← Real.rpow_sub_one hK.ne', ← Real.rpow_sub_one hK'.ne']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hK h (by linarith)) hA1.le
  have hBd : ∀ {K K' : ℝ}, 0 < K → K ≤ K' → A2 * K' ^ a / K' ≤ A2 * K ^ a / K := fun hK h => by
    have hK' := hK.trans_le h
    rw [mul_div_assoc, mul_div_assoc, ← Real.rpow_sub_one hK.ne', ← Real.rpow_sub_one hK'.ne']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hK h (by linarith)) hA2.le
  -- below demand capacity binds
  have bind : ∀ {C K : ℝ}, 0 < C → 0 < K → C ≤ γ * (A1 * K ^ θ) / uc →
      A2 * K ^ a * C ^ g ≤ A1 * K ^ θ := fun {C K} hC hK h => by
    rw [← meet hK]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hC.le h hg0.le) (hB hK).le
  have slack : ∀ {C K : ℝ}, 0 < C → 0 < K → γ * (A1 * K ^ θ) / uc ≤ C →
      A1 * K ^ θ ≤ A2 * K ^ a * C ^ g := fun {C K} hC hK h => by
    conv_lhs => rw [← meet hK]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hD hK).le h hg0.le) (hB hK).le
  -- the rent, on each side of demand
  have rs : ∀ {C K : ℝ}, 0 < C → 0 < K → γ * (A1 * K ^ θ) / uc ≤ C →
      γ * min (A1 * K ^ θ) (A2 * K ^ a * C ^ g) - uc * min (γ * (A1 * K ^ θ) / uc) C = 0 :=
    fun {C K} hC hK h => by
      rw [min_eq_left (slack hC hK h), min_eq_left h]; field_simp; ring
  have rb : ∀ {C K : ℝ}, 0 < C → 0 < K → C < γ * (A1 * K ^ θ) / uc →
      0 < γ * min (A1 * K ^ θ) (A2 * K ^ a * C ^ g) - uc * min (γ * (A1 * K ^ θ) / uc) C :=
    fun {C K} hC hK h => by
      set d := γ * (A1 * K ^ θ) / uc with hd
      have hd0 : 0 < d := hD hK
      rw [min_eq_right (bind hC hK h.le), min_eq_right h.le]
      have h1 : C / d < (C / d) ^ g := by
        have h2 := Real.rpow_lt_rpow_of_exponent_gt (div_pos hC hd0) ((div_lt_one hd0).mpr h) hg1
        rwa [Real.rpow_one] at h2
      have h3 : A2 * K ^ a * C ^ g = A1 * K ^ θ * (C / d) ^ g := by
        rw [← meet hK, ← hd, Real.div_rpow hC.le hd0.le]
        have := (Real.rpow_pos_of_pos hd0 g).ne'
        field_simp
      have h4 : uc * C = γ * (A1 * K ^ θ) * (C / d) := by
        have h5 := (hT hK).ne'
        rw [hd]; field_simp
      rw [h3, h4]
      have := mul_lt_mul_of_pos_left h1 (mul_pos hγ (hT hK))
      linarith
  exact
    { α_pos := hα
      γ_pos := hγ
      ω_pos := hω
      shares := hs
      g_lt_one := hg1
      γ_le_g := hγg
      uc_pos := hu
      D_pos := hD
      D_mono := fun hK h => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hTm hK h) hγ.le) hu.le
      D_cont := (continuousOn_const.mul (continuousOn_const.mul (continuousOn_id.rpow_const
        fun _ hx => Or.inl (ne_of_gt hx)))).div_const _
      bs_pos := hB
      bs_mono := hBm
      bs_cont := continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx => Or.inl (ne_of_gt hx))
      Y_pos := fun hC hK => lt_min (hT hK) (mul_pos (hB hK) (Real.rpow_pos_of_pos hC _))
      Y_mono := fun hC hCC hK hKK => min_le_min (hTm hK hKK) (mul_le_mul (hBm hK hKK)
        (Real.rpow_le_rpow hC.le hCC hg0.le) (Real.rpow_nonneg hC.le _) (hB (hK.trans_le hKK)).le)
      Y_div_anti := fun {C K K'} hC hK hKK => by
        show min _ _ / K' ≤ min _ _ / K
        rw [← min_div_div_right (hK.trans_le hKK).le, ← min_div_div_right hK.le]
        refine min_le_min (hTd hK hKK) ?_
        rw [mul_div_right_comm, mul_div_right_comm (A2 * K ^ a)]
        exact mul_le_mul_of_nonneg_right (hBd hK hKK) (Real.rpow_nonneg hC.le _)
      Y_cont := by
        have h1 : ∀ r : ℝ, ContinuousOn (fun p : ℝ × ℝ => p.2 ^ r) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
          fun r => continuousOn_snd.rpow_const fun p hp => Or.inl (ne_of_gt hp.2)
        exact (continuousOn_const.mul (h1 θ)).inf ((continuousOn_const.mul (h1 a)).mul
          (continuousOn_fst.rpow_const fun p hp => Or.inl (ne_of_gt hp.1)))
      Y_binding := fun hC hK h => min_eq_right (bind hC hK h)
      Y_le_top := fun _ _ => min_le_left _ _
      top_mono := hTm
      top_div_anti := hTd
      rn_eq := fun _ _ => rfl
      rn_nonneg := fun {C K} hC hK => by
        rcases le_or_gt (γ * (A1 * K ^ θ) / uc) C with h | h
        · exact (rs hC hK h).ge
        · exact (rb hC hK h).le
      rn_pos_iff := fun {C K} hC hK => by
        refine ⟨fun h => ?_, rb hC hK⟩
        by_contra hn
        exact h.ne' (rs hC hK (not_lt.mp hn))
      at_demand := fun {K} hK => by
        have h1 := meet hK
        have h2 := hD hK
        show γ * (A2 * K ^ a * (γ * (A1 * K ^ θ) / uc) ^ (g - 1)) = uc
        rw [Real.rpow_sub_one h2.ne', mul_div_assoc', h1]
        have h3 := (hT hK).ne'
        field_simp }

/-! ## Output when hours are chosen and the levy is a head charge -/

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

section Defs

variable (E : HEcon I κ J)

/-- The constant of the labour market with no levy on hours. -/
noncomputable def G0 : ℝ := Th E ^ (1 / E.ψ) * (1 - E.P.α - E.P.γ)
/-- Output's scale when compute fits capacity. -/
noncomputable def s1 : ℝ := (G0 E)⁻¹ * (G0 E * D1 E.P) ^ (qx E / (qx E - r1 E.P))
/-- Output's scale when capacity binds. -/
noncomputable def s2 : ℝ := (G0 E)⁻¹ * (G0 E * E.P.A) ^ (qx E / (qx E - r2 E.P))

/-- **Production at chosen hours**, as a function of capital and capacity.
Labour keeps its pay less the cost of work. -/
noncomputable def hoursMkt : Mkt :=
  cd E.P.α E.P.γ ((1 - E.P.α - E.P.γ) / (1 + E.ψ)) (uc E.P) (s1 E) (s2 E)
    (theta E.P * (qx E / (qx E - r1 E.P))) (E.P.α * (qx E / (qx E - r2 E.P)))
    (E.P.γ * (qx E / (qx E - r2 E.P)))

end Defs

section Props

variable {E : HEcon I κ J} (H : HReg E)
include H

theorem G0_pos : 0 < G0 E := mul_pos (Real.rpow_pos_of_pos (Th_pos H) _) (one_sub_ag_pos H)

theorem q1_pos : 0 < qx E - r1 E.P := sub_pos.mpr (r1_lt H)
theorem q2_pos : 0 < qx E - r2 E.P := sub_pos.mpr (r2_lt H)

/-- Labour when compute fits capacity. -/
theorem n1_pos {K : ℝ} (hK : 0 < K) :
    0 < (G0 E * D1 E.P * K ^ theta E.P) ^ (1 / (qx E - r1 E.P)) :=
  Real.rpow_pos_of_pos (mul_pos (mul_pos (G0_pos H) (D1_pos H.reg))
    (Real.rpow_pos_of_pos hK _)) _

/-- Output on the first branch, from its labour. -/
theorem top_eq {K : ℝ} (hK : 0 < K) :
    ((G0 E * D1 E.P * K ^ theta E.P) ^ (1 / (qx E - r1 E.P))) ^ qx E / G0 E
      = s1 E * K ^ (theta E.P * (qx E / (qx E - r1 E.P))) := by
  have h1 := mul_pos (G0_pos H) (D1_pos H.reg)
  have h2 := Real.rpow_pos_of_pos hK (theta E.P)
  rw [← Real.rpow_mul (mul_pos h1 h2).le, one_div_mul_eq_div, Real.mul_rpow h1.le h2.le,
    ← Real.rpow_mul hK.le]
  unfold s1
  ring

/-- Output on the second branch, from its labour. -/
theorem bs_eq {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    ((G0 E * (E.P.A * C ^ E.P.γ) * K ^ E.P.α) ^ (1 / (qx E - r2 E.P))) ^ qx E / G0 E
      = s2 E * K ^ (E.P.α * (qx E / (qx E - r2 E.P))) * C ^ (E.P.γ * (qx E / (qx E - r2 E.P))) := by
  have h1 := mul_pos (G0_pos H) H.reg.A_pos
  have h2 := Real.rpow_pos_of_pos hK E.P.α
  have h3 := Real.rpow_pos_of_pos hC E.P.γ
  rw [show G0 E * (E.P.A * C ^ E.P.γ) * K ^ E.P.α = G0 E * E.P.A * (C ^ E.P.γ * K ^ E.P.α) by ring,
    ← Real.rpow_mul (mul_pos h1 (mul_pos h3 h2)).le, one_div_mul_eq_div,
    Real.mul_rpow h1.le (mul_pos h3 h2).le, Real.mul_rpow h3.le h2.le,
    ← Real.rpow_mul hK.le, ← Real.rpow_mul hC.le]
  unfold s2
  ring

/-- Output and demand at labour `N`, when compute fits capacity. -/
theorem slack_facts {K N : ℝ} (hK : 0 < K) (hN : 0 < N) :
    outY (atL E.P N) K = D1 E.P * K ^ theta E.P * N ^ r1 E.P ∧
      uc E.P * computeAt (atL E.P N) K = E.P.γ * outY (atL E.P N) K ∧
      outY (atL E.P N) K = E.P.A * K ^ E.P.α * N ^ r2 E.P * computeAt (atL E.P N) K ^ E.P.γ := by
  have hP := atL_regular H.reg hN
  have hc := computeAt_pos hP hK
  refine ⟨?_, ?_, rfl⟩
  · rw [outY_power hP hK]
    have hA := H.reg.A_pos
    have : Atil (atL E.P N) = D1 E.P * N ^ r1 E.P := by
      show (E.P.A * N ^ (1 - E.P.α - E.P.γ)) ^ (1 / (1 - E.P.γ))
        * (E.P.γ / uc E.P) ^ (E.P.γ / (1 - E.P.γ)) = _
      rw [Real.mul_rpow hA.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
      unfold D1 r1
      rw [mul_one_div]
      ring
    rw [this]
    show D1 E.P * N ^ r1 E.P * K ^ theta E.P = _
    ring
  · classical
    have h1 := (fixedL_reg hP (αγ_lt H)).at_demand hK
    have h1 : E.P.γ * (bse (atL E.P N) K * computeAt (atL E.P N) K ^ (E.P.γ - 1)) = uc E.P := h1
    have h2 : outY (atL E.P N) K = bse (atL E.P N) K * computeAt (atL E.P N) K ^ E.P.γ := rfl
    rw [h2, ← h1, Real.rpow_sub_one hc.ne']
    field_simp

/-- **The branches meet where compute earns its running cost (PROVED).** -/
theorem hours_meet {K : ℝ} (hK : 0 < K) :
    s2 E * K ^ (E.P.α * (qx E / (qx E - r2 E.P)))
        * (E.P.γ * (s1 E * K ^ (theta E.P * (qx E / (qx E - r1 E.P)))) / uc E.P)
          ^ (E.P.γ * (qx E / (qx E - r2 E.P)))
      = s1 E * K ^ (theta E.P * (qx E / (qx E - r1 E.P))) := by
  have hG := G0_pos H
  have hu : 0 < uc E.P := H.reg.unitCost_pos
  have hn := n1_pos H hK
  set n := (G0 E * D1 E.P * K ^ theta E.P) ^ (1 / (qx E - r1 E.P)) with hndef
  obtain ⟨f1, f2, f3⟩ := slack_facts H hK hn
  have hc := computeAt_pos (atL_regular H.reg hn) hK
  set c := computeAt (atL E.P n) K with hcdef
  have e1 : n ^ qx E = G0 E * outY (atL E.P n) K := by
    rw [f1]
    have := (branch_eq (r1_lt H) (mul_pos (mul_pos hG (D1_pos H.reg))
      (Real.rpow_pos_of_pos hK (theta E.P))) hn).mpr hndef
    rw [this]; ring
  have e2 : s1 E * K ^ (theta E.P * (qx E / (qx E - r1 E.P))) = outY (atL E.P n) K := by
    rw [← top_eq H hK, ← hndef, e1]; field_simp
  have e3 : E.P.γ * outY (atL E.P n) K / uc E.P = c := by
    rw [← f2]; field_simp
  rw [e2, e3, ← bs_eq H hK hc]
  have e4 : n = (G0 E * (E.P.A * c ^ E.P.γ) * K ^ E.P.α) ^ (1 / (qx E - r2 E.P)) := by
    refine (branch_eq (r2_lt H) (mul_pos (mul_pos hG (mul_pos H.reg.A_pos
      (Real.rpow_pos_of_pos hc _))) (Real.rpow_pos_of_pos hK _)) hn).mp ?_
    rw [e1, f3]; ring
  rw [← e4, e1]
  field_simp

/-- **Production at chosen hours meets the votes' conditions (PROVED).** -/
theorem hoursMkt_reg : MktReg (hoursMkt E) := by
  have hP := H.reg
  have hψ := H.ψ_pos
  have hag := one_sub_ag_pos H
  have hG := G0_pos H
  have hq := qx_gt H
  have h1 := q1_pos H
  have h2 := q2_pos H
  have hθ := theta_mem H
  have hr1 := r1_eq H
  have hr2 : r2 E.P = 1 - E.P.α - E.P.γ := rfl
  have hq0 : 0 < qx E := by linarith
  refine cd_reg hP.α_pos hP.γ_pos (div_pos hag (by linarith)) ?_ ?_ ?_ hP.unitCost_pos
    (mul_pos (inv_pos.mpr hG) (Real.rpow_pos_of_pos (mul_pos hG (D1_pos hP)) _))
    (mul_pos (inv_pos.mpr hG) (Real.rpow_pos_of_pos (mul_pos hG hP.A_pos) _))
    (mul_pos hθ.1 (div_pos hq0 h1)) ?_ (mul_pos hP.α_pos (div_pos hq0 h2)) ?_
    fun hK => hours_meet H hK
  · have : (1 - E.P.α - E.P.γ) / (1 + E.ψ) ≤ 1 - E.P.α - E.P.γ := div_le_self hag.le (by linarith)
    linarith
  · rw [mul_div_assoc', div_lt_one h2, hr2]
    nlinarith [mul_pos hP.α_pos (sub_pos.mpr hq), hP.α_pos, mul_pos hag (sub_pos.mpr hq)]
  · rw [mul_div_assoc', le_div_iff₀ h2, hr2]
    nlinarith [mul_pos hP.γ_pos hag]
  · rw [mul_div_assoc', div_lt_one h1, hr1]
    nlinarith [mul_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hq)]
  · rw [mul_div_assoc', div_lt_one h2, hr2]
    nlinarith [mul_pos hP.γ_pos (sub_pos.mpr hq), hP.γ_pos, mul_pos hag (sub_pos.mpr hq)]

/-- **Owners gain less than compute costs once demand is met (PROVED).** This
is the condition that `owners_keep_scarce5` asks of production. With chosen
hours it needs nothing more, because the cost of work rises with hours. -/
theorem hours_own : ((hoursMkt E).α + (hoursMkt E).γ) * (hoursMkt E).g < (hoursMkt E).γ := by
  have hγ := H.reg.γ_pos
  have hag := one_sub_ag_pos H
  have hr2 : r2 E.P = 1 - E.P.α - E.P.γ := rfl
  show (E.P.α + E.P.γ) * (E.P.γ * (qx E / (qx E - r2 E.P))) < E.P.γ
  rw [mul_div_assoc', mul_div_assoc', div_lt_iff₀ (q2_pos H), hr2]
  have := mul_pos (mul_pos hγ hag) (sub_pos.mpr (qx_gt H))
  nlinarith

/-- **Its output is the output of chosen hours (PROVED)**, with no levy on
hours. -/
theorem hours_out {K C : ℝ} (hK : 0 < K) (hC : 0 < C) : (hoursMkt E).Y C K = YM E K C 0 := by
  have hag := one_sub_ag_pos H
  have hM := mkt_reg H hC le_rfl hag
  have hG := G0_pos H
  have hq0 : 0 < qx E := by linarith [qx_gt H]
  have e1 : YM E K C 0 = NM E K C 0 ^ qx E / G0 E := by
    have := YH_eq hM hK
    rw [show gK (mkt E C 0) = G0 E by unfold gK nu G0; simp [mkt, atCap, Th, eff]] at this
    exact this
  have e2 : NM E K C 0 = min ((G0 E * D1 E.P * K ^ theta E.P) ^ (1 / (qx E - r1 E.P)))
      ((G0 E * (E.P.A * C ^ E.P.γ) * K ^ E.P.α) ^ (1 / (qx E - r2 E.P))) := by
    rw [NM_formula H, sub_zero]; rfl
  have hb : 0 < (G0 E * (E.P.A * C ^ E.P.γ) * K ^ E.P.α) ^ (1 / (qx E - r2 E.P)) :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos hG (mul_pos H.reg.A_pos (Real.rpow_pos_of_pos hC _)))
      (Real.rpow_pos_of_pos hK _)) _
  rw [e1, e2, min_rpow (n1_pos H hK).le hb.le hq0.le, ← min_div_div_right hG.le, top_eq H hK,
    bs_eq H hK hC]
  rfl

/-- **Its rent is the rent of the cleared compute market at chosen hours
(PROVED).** -/
theorem hours_rent {K C : ℝ} (hK : 0 < K) (hC : 0 < C) : (hoursMkt E).rn C K = rentM E K C 0 := by
  classical
  have hag := one_sub_ag_pos H
  have hG := G0_pos H
  have hR := hoursMkt_reg H
  have hu : 0 < uc E.P := H.reg.unitCost_pos
  have hN := NM_pos H hK hC le_rfl hag
  set N := NM E K C 0 with hNdef
  have hY : YM E K C 0 = outC (atL E.P N) C K := YM_eq_outC H hK hC le_rfl hag
  have hPN := atL_regular H.reg hN
  have hn := n1_pos H hK
  set n := (G0 E * D1 E.P * K ^ theta E.P) ^ (1 / (qx E - r1 E.P)) with hndef
  have hq0 : 0 < qx E := by linarith [qx_gt H]
  -- output is labour's power over the constant
  have hM := mkt_reg H hC le_rfl hag
  have eN : N ^ qx E = G0 E * YM E K C 0 := by
    have := LN_pow hM hK
    rw [show gK (mkt E C 0) = G0 E by unfold gK nu G0; simp [mkt, atCap, Th, eff]] at this
    exact this
  -- demand at the slack labour is the market's demand
  have hDn : computeAt (atL E.P n) K = (hoursMkt E).D K := by
    obtain ⟨-, f2, -⟩ := slack_facts H hK hn
    obtain ⟨f1, -, -⟩ := slack_facts H hK hn
    have e1 : n ^ qx E = G0 E * outY (atL E.P n) K := by
      rw [f1]
      have := (branch_eq (r1_lt H) (mul_pos (mul_pos hG (D1_pos H.reg))
        (Real.rpow_pos_of_pos hK (theta E.P))) hn).mpr hndef
      rw [this]; ring
    show _ = E.P.γ * (s1 E * K ^ (theta E.P * (qx E / (qx E - r1 E.P)))) / uc E.P
    rw [← top_eq H hK, ← hndef, e1, eq_div_iff hu.ne', mul_comm, f2]
    field_simp
  -- labour is the slack labour whenever compute fits at labour `N`
  have same : computeAt (atL E.P N) K ≤ C → N = n := fun h => by
    have h1 : outC (atL E.P N) C K = outY (atL E.P N) K := by
      refine min_eq_left ?_
      show bse (atL E.P N) K * computeAt (atL E.P N) K ^ E.P.γ ≤ bse (atL E.P N) K * C ^ E.P.γ
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (computeAt_pos hPN hK).le h
        H.reg.γ_pos.le) (bse_pos hPN hK).le
    refine (branch_eq (r1_lt H) (mul_pos (mul_pos hG (D1_pos H.reg))
      (Real.rpow_pos_of_pos hK (theta E.P))) hN).mp ?_
    rw [eN, hY, h1, (slack_facts H hK hN).1]; ring
  have hmin : min ((hoursMkt E).D K) C = min (computeAt (atL E.P N) K) C := by
    rcases le_or_gt (computeAt (atL E.P N) K) C with h | h
    · rw [same h, hDn]
    · rw [min_eq_right h.le]
      refine min_eq_right ?_
      by_contra hlt
      push Not at hlt
      -- capacity would fit demand, so output is on the first branch and labour is slack
      have h1 : (hoursMkt E).rn C K = 0 := le_antisymm (not_lt.mp fun hr =>
        absurd ((hR.rn_pos_iff hC hK).mp hr) (not_lt.mpr hlt.le)) (hR.rn_nonneg hC hK)
      rw [hR.rn_eq hC hK, min_eq_left hlt.le, hours_out H hK hC] at h1
      have h1 : E.P.γ * YM E K C 0 - uc E.P * (hoursMkt E).D K = 0 := h1
      have h2 : uc E.P * (hoursMkt E).D K = E.P.γ * (hoursMkt E).top K := by
        show uc E.P * (E.P.γ * (hoursMkt E).top K / uc E.P) = _
        field_simp
      have h3 : YM E K C 0 = (hoursMkt E).top K := by
        have := H.reg.γ_pos.ne'
        have h4 : E.P.γ * YM E K C 0 = E.P.γ * (hoursMkt E).top K := by linarith
        exact mul_left_cancel₀ this h4
      have h5 : N ^ qx E = n ^ qx E := by
        rw [eN, h3]
        show G0 E * (s1 E * K ^ (theta E.P * (qx E / (qx E - r1 E.P)))) = _
        rw [← top_eq H hK, ← hndef]; field_simp
      have h6 : N = n := (Real.rpow_left_inj hN.le hn.le hq0.ne').mp h5
      rw [h6, hDn] at h
      linarith
  have e : rentM E K C 0 = E.P.γ * YM E K C 0 - uc E.P * min (computeAt (atL E.P N) K) C := by
    rw [hY]; rfl
  rw [e, hR.rn_eq hC hK, hours_out H hK hC, hmin]
  rfl

/-- **Labour's share is its pay less the cost of work (PROVED).** -/
theorem hours_income {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    (hoursMkt E).ω * (hoursMkt E).Y C K = netPay E K C 0 - workCost E K C 0 := by
  have hag := one_sub_ag_pos H
  have hψ := H.ψ_pos
  rw [hours_out H hK hC, netPay_eq H hK hC le_rfl hag, workCost_eq H hK hC le_rfl hag]
  show (1 - E.P.α - E.P.γ) / (1 + E.ψ) * YM E K C 0 = _
  have : (1 : ℝ) + E.ψ ≠ 0 := by linarith
  field_simp
  ring

end Props

/-! ## The economy with chosen hours and votes -/

variable [DecidableEq I] [DecidableEq J]

/-- **The voting economy whose households choose their hours.** Labour's
part of the levy is a head charge, owed by labour share whatever hours are
worked. -/
noncomputable def hoursEcon (G : HEcon I κ J) (r : VotingRulesOnMenu.VotingRule I)
    (dc bc tlo thi cl : ℝ) : CEcon I κ J where
  P := G.P
  ℓ := ell G
  lam := G.lam
  dc := dc
  bc := bc
  tlo := tlo
  thi := thi
  rule := r
  σ := G.σ
  cl := cl
  prod := hoursMkt G

section Dated

variable (G : HEcon I κ J) (E : CEcon I κ J) (x : Path5)

/-- Hours of household `j` at date `t`. -/
noncomputable def hoursV (j : I) (t : ℕ) : ℝ := hM G (x t 0) (x t 1) 0 j
/-- Household `j`'s cost of work at date `t`, in goods. -/
noncomputable def workV (j : I) (t : ℕ) : ℝ := cost G.ψ (G.χ j) (hoursV G x j t)
/-- Consumption, the cost of work included. -/
noncomputable def consV (j : I) (t : ℕ) : ℝ := cj (blk E x) (uP x) j t + workV G x j t
/-- The head charge: labour's part of the levy, by labour share. -/
noncomputable def headV (j : I) (t : ℕ) : ℝ :=
  E.ℓ j * ((1 - x t 2) * E.lam t * YC E x t)

/-- What chosen hours add to the chain at date `t`. -/
def HoursDate (t : ℕ) : Prop :=
  -- hours, labour, output, wage and rent clear at this date's capital and capacity
  MarketProps G (x t 0) (x t 1) 0 ∧
  (YC E x t = YM G (x t 0) (x t 1) 0 ∧ rnC E x t = rentM G (x t 0) (x t 1) 0) ∧
  -- hours are not negative and consumption exceeds the cost of work
  (∀ j, 0 ≤ hoursV G x j t ∧ workV G x j t < consV G E x j t) ∧
  -- every budget in consumption, hours and claims
  (∀ j, consV G E x j t + xC E x (t + 1) j * x (t + 1) 0
    = capC E x t / x t 0 * (xC E x t j * x t 0)
      + wM G (x t 0) (x t 1) 0 * G.e j * hoursV G x j t - headV E x j t) ∧
  -- goods balance, where consumption covers the cost of work
  ((∑ j, consV G E x j t) + x (t + 1) 0 + IC E x t + E.lam t * YC E x t
    + E.prod.uc * min (E.prod.D (x t 0)) (x t 1) = YC E x t + (1 - E.P.δ) * x t 0)

/-- **No plan of consumption, hours and claims does better**, up to a tail
that vanishes. -/
def HoursPlans : Prop :=
  ∀ j, Tendsto (tail (blk E x) (uP x) j) atTop (𝓝 0) ∧
    ∀ T (c n F : ℕ → ℝ), F 0 = E.P.x0 j * E.P.K0 → (∀ s, 0 ≤ F s) →
      (∀ s, s < T → 0 ≤ n s ∧ cost G.ψ (G.χ j) (n s) < c s) →
      (∀ s, s < T → c s + F (s + 1) = capC E x s / x s 0 * F s
        + wM G (x s 0) (x s 1) 0 * G.e j * n s - headV E x j s) →
      CompleteLoopOneChain.utilC (E.σ j) (E.P.β j) (fun s => c s - cost G.ψ (G.χ j) (n s)) T
        ≤ CompleteLoopOneChain.utilC (E.σ j) (E.P.β j)
            (fun s => consV G E x j s - workV G x j s) T + tail (blk E x) (uP x) j T

end Dated

omit [DecidableEq I] [DecidableEq J] in
/-- Household `j`'s part of labour's share is its pay less its cost of work. -/
theorem work_income {G : HEcon I κ J} (H : HReg G) {K C : ℝ} (hK : 0 < K) (hC : 0 < C) (j : I) :
    ell G j * ((hoursMkt G).ω * (hoursMkt G).Y C K)
      = wM G K C 0 * G.e j * hM G K C 0 j - cost G.ψ (G.χ j) (hM G K C 0 j) := by
  have hag := one_sub_ag_pos H
  have H' := mkt_reg H hC le_rfl hag
  have hψ := H.ψ_pos
  have e1 : wM G K C 0 * G.e j * hM G K C 0 j
      = ell G j * ((1 - G.P.α - G.P.γ - 0) * YM G K C 0) := net_pay H' hK j
  have e2 : cost G.ψ (G.χ j) (hM G K C 0 j)
      = G.ψ / (1 + G.ψ) * (ell G j * ((1 - G.P.α - G.P.γ - 0) * YM G K C 0)) := cost_share H' hK j
  rw [e1, e2, hours_out H hK hC]
  show ell G j * ((1 - G.P.α - G.P.γ) / (1 + G.ψ) * YM G K C 0) = _
  have : (1 : ℝ) + G.ψ ≠ 0 := by linarith
  field_simp
  ring

section Close

variable {G : HEcon I κ J} (H : HReg G) {r : VotingRulesOnMenu.VotingRule I}
  {dc bc tlo thi cl : ℝ} {b : Bds} (h : CHyp (hoursEcon G r dc bc tlo thi cl) b) {x : Path5}
  (hz : IsVoteEq5 (hoursEcon G r dc bc tlo thi cl) b x)
include H h hz

omit [DecidableEq J] in
/-- Net wages of the vote economy, read from the labour market. -/
theorem wages_read (j : I) (t : ℕ) :
    ell G j * wgC (hoursEcon G r dc bc tlo thi cl) x t
      = wM G (x t 0) (x t 1) 0 * G.e j * hoursV G x j t - workV G x j t
        - headV (hoursEcon G r dc bc tlo thi cl) x j t := by
  have h1 := work_income H (K_pos h hz.box t) (C_pos h hz.box t) j
  unfold hoursV workV
  rw [hoursV, ← h1]
  unfold headV wgC YC
  show ell G j * (((hoursMkt G).ω - _) * (hoursMkt G).Y _ _) = _
  simp only [hoursEcon]
  ring

theorem hours_date {u : ℝ} {x0 : InstitutionalState} {d : ℕ → Disturbance} {t : ℕ}
    (hch : VoteChain5 (hoursEcon G r dc bc tlo thi cl) u x0 d x t) :
    HoursDate G (hoursEcon G r dc bc tlo thi cl) x t := by
  have hK := K_pos h hz.box t
  have hC := C_pos h hz.box t
  have hag := one_sub_ag_pos H
  obtain ⟨-, -, -, -, -, -, -, hbud, -, -, -, -, -, hgood⟩ := hch
  refine ⟨market_clears H hK hC le_rfl hag, ⟨hours_out H hK hC, hours_rent H hK hC⟩,
    fun j => ⟨nK_nonneg (mkt_reg H hC le_rfl hag) hK j, ?_⟩, fun j => ?_, ?_⟩
  · have := (hbud j).1
    unfold consV; linarith
  · have h1 := (hbud j).2
    have h2 := wages_read H h hz j t
    have h3 : capC (hoursEcon G r dc bc tlo thi cl) x t / x t 0
        * (xC (hoursEcon G r dc bc tlo thi cl) x t j * x t 0)
        = xC (hoursEcon G r dc bc tlo thi cl) x t j * capC (hoursEcon G r dc bc tlo thi cl) x t := by
      field_simp
    have h4 : xC (hoursEcon G r dc bc tlo thi cl) x t j * capC (hoursEcon G r dc bc tlo thi cl) x t
        + ell G j * wgC (hoursEcon G r dc bc tlo thi cl) x t
        = cj (blk (hoursEcon G r dc bc tlo thi cl) x) (uP x) j t
          + xC (hoursEcon G r dc bc tlo thi cl) x (t + 1) j * x (t + 1) 0 := by
      rw [h1]
      unfold owes5 capC wgC
      have e : (hoursEcon G r dc bc tlo thi cl).ℓ j = ell G j := rfl
      rw [e]
      ring
    rw [h3]
    unfold consV
    linarith
  · have h1 := hours_income H hK hC
    have h2 := netPay_eq H hK hC le_rfl hag
    have h3 : ∑ j, workV G x j t = workCost G (x t 0) (x t 1) 0 := rfl
    have h4 := hours_out H hK hC
    have h5 : (1 - (hoursMkt G).α - (hoursMkt G).γ - (hoursMkt G).ω)
        * (hoursMkt G).Y (x t 1) (x t 0) = workCost G (x t 0) (x t 1) 0 := by
      rw [← h4] at h2
      have h6 : (1 - G.P.α - G.P.γ - 0) * (hoursMkt G).Y (x t 1) (x t 0)
        = (1 - (hoursMkt G).α - (hoursMkt G).γ) * (hoursMkt G).Y (x t 1) (x t 0) := by
          rw [sub_zero]; rfl
      rw [h6] at h2
      linarith
    unfold consV
    rw [sum_add_distrib, h3, ← h5]
    exact (by rw [← hgood]; show _ = _; simp only [YC, hoursEcon]; ring)

theorem hours_plans {u : ℝ} {x0 : InstitutionalState} {d : ℕ → Disturbance}
    (hch : ∀ t, VoteChain5 (hoursEcon G r dc bc tlo thi cl) u x0 d x t) :
    HoursPlans G (hoursEcon G r dc bc tlo thi cl) x := by
  intro j
  obtain ⟨-, -, -, -, -, -, -, -, hplan, -, -, -, -, -⟩ := hch 0
  obtain ⟨ht, hopt⟩ := hplan j
  refine ⟨ht, fun T c n F h0 hF hn hb => ?_⟩
  set y : ℕ → ℝ := fun s => wM G (x s 0) (x s 1) 0 * G.e j with hy
  set v : ℝ → ℝ := cost G.ψ (G.χ j) with hv
  -- what the household gains by moving to its best hours
  set sl : ℕ → ℝ := fun s => (y s * hoursV G x j s - v (hoursV G x j s)) - (y s * n s - v (n s))
    with hsl
  have hsl0 : ∀ s, s < T → 0 ≤ sl s := fun s hs => sub_nonneg.mpr
    ((market_clears H (K_pos h hz.box s) (C_pos h hz.box s) le_rfl (one_sub_ag_pos H)).1 j (n s)
      (hn s hs).1).1
  have h1 := hopt T (fun s => c s - v (n s) + sl s) F h0 hF
    (fun s hs => by have := (hn s hs).2; have := hsl0 s hs; simp only [hv]; linarith)
    (fun s hs => by
      have e1 := hb s hs
      have e2 : (hoursEcon G r dc bc tlo thi cl).ℓ j * wgC (hoursEcon G r dc bc tlo thi cl) x s
        = _ := wages_read H h hz j s
      rw [e2]
      simp only [hsl, hy, hv, workV]
      linarith)
  have h2 : CompleteLoopOneChain.utilC (G.σ j) (G.P.β j) (fun s => c s - v (n s)) T
      ≤ CompleteLoopOneChain.utilC (G.σ j) (G.P.β j) (fun s => c s - v (n s) + sl s) T := by
    unfold CompleteLoopOneChain.utilC
    refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_
      (pow_nonneg (H.reg.β_pos j).le s)
    have hs' := Finset.mem_range.mp hs
    exact crra_mono (h.σ_pos j) (h.σ_ne_one j) (sub_pos.mpr (hn s hs').2)
      (le_add_of_nonneg_right (hsl0 s hs'))
  have h3 : (fun s => consV G (hoursEcon G r dc bc tlo thi cl) x j s - workV G x j s)
      = cj (blk (hoursEcon G r dc bc tlo thi cl) x) (uP x) j := by
    funext s; unfold consV; ring
  rw [h3]
  exact h2.trans h1

end Close

omit [DecidableEq I] in
/-- **NEGATIVE: drop the head charge.** Collect labour's part of the levy on
hours instead. Then moving the split toward wages lowers output at the same
capital and capacity, so the vote no longer splits a fixed amount. -/
theorem levy_on_hours_moves_output_NEGATIVE {G : HEcon I κ J} (H : HReg G) {K C lam s s' : ℝ}
    (hK : 0 < K) (hC : 0 < C) (hl : 0 < lam) (hs : s < s') (hs1 : s' ≤ 1)
    (hroom : (1 - s) * lam < 1 - G.P.α - G.P.γ) :
    YM G K C ((1 - s) * lam) < YM G K C ((1 - s') * lam) :=
  (levy_moves_hours H hK hC (mul_nonneg (by linarith) hl.le)
    (mul_lt_mul_of_pos_right (by linarith) hl) hroom).2.1

/-- **Votes with chosen hours: an equilibrium exists and the chain closes
(PROVED).** At every date the labour market clears at the hours households
choose, output and rent are those of that market, the milestone chain holds
with the voted levy and the voted investment, and no household has a better
plan of consumption, hours and claims. -/
theorem hours_votes_exist [Nonempty I] {G : HEcon I κ J} (H : HReg G)
    {r : VotingRulesOnMenu.VotingRule I} {dc bc tlo thi cl : ℝ} {b : Bds}
    (h : CHyp (hoursEcon G r dc bc tlo thi cl) b) (hw : ∀ j, Continuous fun y => r.weights y j)
    {u : ℝ} {x0 : InstitutionalState} {d : ℕ → Disturbance} (hlam : G.lam = lamI u x0 d)
    (hx0 : InstitutionalViability x0) :
    ∃ x, IsVoteEq5 (hoursEcon G r dc bc tlo thi cl) b x ∧
      (∀ t, VoteChain5 (hoursEcon G r dc bc tlo thi cl) u x0 d x t ∧
        HoursDate G (hoursEcon G r dc bc tlo thi cl) x t) ∧
      HoursPlans G (hoursEcon G r dc bc tlo thi cl) x := by
  obtain ⟨x, hz, hch⟩ := vote_chain5_exists h hw hlam hx0
  exact ⟨x, hz, fun t => ⟨hch t, hours_date H h hz (hch t)⟩, hours_plans H h hz hch⟩

end CompleteLoopVoteHours

#print axioms CompleteLoopVoteHours.cd_reg
#print axioms CompleteLoopVoteHours.G0_pos
#print axioms CompleteLoopVoteHours.q1_pos
#print axioms CompleteLoopVoteHours.q2_pos
#print axioms CompleteLoopVoteHours.n1_pos
#print axioms CompleteLoopVoteHours.top_eq
#print axioms CompleteLoopVoteHours.bs_eq
#print axioms CompleteLoopVoteHours.slack_facts
#print axioms CompleteLoopVoteHours.hours_meet
#print axioms CompleteLoopVoteHours.hoursMkt_reg
#print axioms CompleteLoopVoteHours.hours_own
#print axioms CompleteLoopVoteHours.hours_out
#print axioms CompleteLoopVoteHours.hours_rent
#print axioms CompleteLoopVoteHours.hours_income
#print axioms CompleteLoopVoteHours.work_income
#print axioms CompleteLoopVoteHours.wages_read
#print axioms CompleteLoopVoteHours.hours_date
#print axioms CompleteLoopVoteHours.hours_plans
#print axioms CompleteLoopVoteHours.levy_on_hours_moves_output_NEGATIVE
#print axioms CompleteLoopVoteHours.hours_votes_exist
