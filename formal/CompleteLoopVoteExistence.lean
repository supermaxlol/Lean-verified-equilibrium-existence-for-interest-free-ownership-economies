/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteBallot
import FixedPointToolkit

/-!
# An equilibrium in which votes set the levy split and compute investment

The outcome of every vote depends on who owns what. Who owns what
depends on the whole path of the levy split and of investment, since
households save with that path in view. This file closes that circle.

`vote_equilibrium_exists` (**PROVED**): for any households with log
utility, any patience, claims and labour that meet `VHyp`, any upkeep
path that both sides can pay, and any voting rule with continuous
weights and a quota of at least one half (one share one vote and one
household one vote are both cases), there is a path on which

- the capital income share is the one the economy produces,
- rent invested is the voted share of the most useful investment,
- at every date no split and no investment share beats the one in force.

**Named limits.** Voters take the coming returns, wages and votes as
given. On investment they look one date ahead: added capacity counts
through the next date's income only. The two questions are voted on one
at a time. Utility is logarithmic and capital depreciates fully.

**How.** On a finite horizon each vote is replaced by a smoothed majority
step, and Brouwer (`FixedPointToolkit.brouwer_interface`) gives a fixed
point. As the horizon grows and the smoothing sharpens, the paths have a
limit in the product of compact intervals, and `ballot_limit` shows that
the limit is unbeaten at every date.
-/

namespace CompleteLoopVoteExistence

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopSavingWorkers CompleteLoopVoteShares
  CompleteLoopProduction CompleteLoopRationed CompleteLoopJoins CompleteLoopWorkers
  CompleteLoopVoteEconomy CompleteLoopVoteBallot

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## The box -/

/-- Lower corner. -/
noncomputable def loV (E : VoteEcon I κ J) (alo : ℝ) : Fin 4 → ℝ := ![alo, E.tlo, 0, 0]
/-- Upper corner. -/
noncomputable def hiV (E : VoteEcon I κ J) (ahi : ℝ) : Fin 4 → ℝ := ![ahi, E.thi, 1, E.P.γ]

theorem mem_box_iff {E : VoteEcon I κ J} {alo ahi : ℝ} {z : Path} :
    z ∈ Box E alo ahi ↔ ∀ t, z t ∈ Set.pi Set.univ fun i => Set.Icc (loV E alo i) (hiV E ahi i) := by
  unfold Box loV hiV
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff, Fin.forall_fin_succ]
  simp

theorem box_compact (E : VoteEcon I κ J) (alo ahi : ℝ) : IsCompact (Box E alo ahi) := by
  have : Box E alo ahi = Set.pi Set.univ fun _ : ℕ =>
      Set.pi Set.univ fun i => Set.Icc (loV E alo i) (hiV E ahi i) := by
    ext z; rw [mem_box_iff]; exact ⟨fun h t _ => h t, fun h t => h t trivial⟩
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

/-! ## Continuity on the box -/

section Continuity

variable {E : VoteEcon I κ J} {alo ahi blo bhi : ℝ} (h : VHyp E alo ahi blo bhi)

theorem coord_cont (t : ℕ) (i : Fin 4) : Continuous fun z : Path => z t i :=
  (continuous_apply i).comp (continuous_apply t)

include h

theorem qA_contOn (j : I) (t : ℕ) :
    ContinuousOn (fun z : Path => qA E.P (aP z) j t) (Box E alo ahi) := by
  unfold qA
  refine continuousOn_const.mul ?_
  refine continuousOn_tsum (u := fun k => E.P.β j ^ k) (fun k => ?_)
    (summable_geometric_of_lt_one (h.reg.β_pos j).le (lt_of_le_of_lt (h.β_hi j) h.bhi_lt_one))
    fun k z hz => ?_
  · exact continuousOn_const.mul
      (continuous_finsetProd _ fun s _ => coord_cont (t + s + 1) 0).continuousOn
  · have ha := ahyp h hz
    have hp0 : 0 ≤ ∏ s ∈ range k, aP z (t + s + 1) := prod_nonneg fun s _ => (a_pos ha _).le
    have hp1 : ∏ s ∈ range k, aP z (t + s + 1) ≤ 1 :=
      prod_le_one₀ (fun s _ => (a_pos ha _).le) fun s _ => (a_lt_one ha _).le
    have hb := (pow_pos (h.reg.β_pos j) k).le
    rw [Real.norm_of_nonneg (mul_nonneg hb hp0)]
    nlinarith

theorem v0A_den_ne {z : Path} (hz : z ∈ Box E alo ahi) :
    1 - aP z 0 * ((∑ j, E.P.x0 j * qA E.P (aP z) j 0) - ∑ j, E.ℓ j * qA E.P (aP z) j 0) ≠ 0 := by
  have ha := ahyp h hz
  have := fp_den_pos (surrogate_shyp ha)
  unfold Xq Lq at this
  simp_rw [surrogate_aS ha, ← qA_eq ha] at this
  exact this.ne'

theorem v0A_contOn : ContinuousOn (fun z : Path => v0A E.P E.ℓ (aP z)) (Box E alo ahi) := by
  have h1 : ContinuousOn (fun z : Path => ∑ j, E.ℓ j * qA E.P (aP z) j 0) (Box E alo ahi) :=
    continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (qA_contOn h j 0)
  have h2 : ContinuousOn (fun z : Path => ∑ j, E.P.x0 j * qA E.P (aP z) j 0) (Box E alo ahi) :=
    continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (qA_contOn h j 0)
  exact h1.div (continuousOn_const.sub ((coord_cont 0 0).continuousOn.mul (h2.sub h1)))
    fun z hz => v0A_den_ne h hz

theorem sh0_contOn (j : I) :
    ContinuousOn (fun z : Path => sh0 E.P E.ℓ (aP z) j) (Box E alo ahi) := by
  have h1 := (coord_cont 0 0).continuousOn.mul (v0A_contOn h)
  exact (h1.mul continuousOn_const).add (continuousOn_const.mul (continuousOn_const.sub h1))

variable [Nonempty I]

theorem sh_contOn (j : I) (t : ℕ) :
    ContinuousOn (fun z : Path => sh E.P E.ℓ (aP z) j t) (Box E alo ahi) :=
  ((sh0_contOn h j).mul continuousOn_const).div
    (continuousOn_finsetSum _ fun k _ => (sh0_contOn h k).mul continuousOn_const)
    fun _ hz => (MA_pos (ahyp h hz) t).ne'

theorem BA_contOn (t : ℕ) :
    ContinuousOn (fun z : Path => BA E.P E.ℓ (aP z) t) (Box E alo ahi) :=
  continuousOn_finsetSum _ fun j _ => (sh_contOn h j t).mul continuousOn_const

theorem ratio_contOn (t : ℕ) :
    ContinuousOn (fun z : Path => ratio E.P E.ℓ (aP z) t) (Box E alo ahi) :=
  continuousOn_finsetSum _ fun j _ => (sh_contOn h j t).mul (qA_contOn h j t)

theorem saveR_contOn (t : ℕ) :
    ContinuousOn (fun z : Path => saveR E.P E.ℓ (aP z) t) (Box E alo ahi) :=
  continuousOn_const.sub ((continuousOn_const.sub (BA_contOn h t)).div (ratio_contOn h t)
    fun _ hz => (ratio_pos (ahyp h hz) t).ne')

theorem yT_contOn (t : ℕ) :
    ContinuousOn (fun z : Path => yT E.P E.ℓ (aP z) t) (Box E alo ahi) :=
  (coord_cont t 0).continuousOn.mul (ratio_contOn h t)

theorem xV_contOn (t : ℕ) (j : I) : ContinuousOn (fun z : Path => xV E z t j) (Box E alo ahi) :=
  ((sh_contOn h j t).sub (continuousOn_const.mul (continuousOn_const.sub (yT_contOn h t)))).div
    (yT_contOn h t) fun _ hz => (yT_pos (ahyp h hz) t).ne'

omit [Nonempty I] [DecidableEq I] [Fintype I] [Fintype κ] h in
theorem comp_pos {S : Set Path} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0)) {g : Path → ℝ}
    (hg : ContinuousOn g S) (hpos : ∀ z ∈ S, 0 < g z) : ContinuousOn (fun z => f (g z)) S :=
  hf.comp hg fun z hz => hpos z hz

omit [Nonempty I] h in
theorem bse_contOn : ContinuousOn (bse E.P) (Set.Ioi 0) := by
  unfold bse FirmOptimalComputeDemand.base
  exact (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx => Or.inl (ne_of_gt hx))).mul
    continuousOn_const

omit [Nonempty I] in
theorem computeAt_contOn : ContinuousOn (computeAt E.P) (Set.Ioi 0) := by
  unfold computeAt FirmOptimalComputeDemand.Cstar
  have hb := bse_contOn (E := E)
  refine ContinuousOn.rpow_const ?_ fun x hx => Or.inl ?_
  · exact (continuousOn_const.mul hb).div continuousOn_const fun _ _ => h.reg.unitCost_pos.ne'
  · exact (div_pos (mul_pos h.reg.γ_pos (bse_pos h.reg hx)) h.reg.unitCost_pos).ne'

omit [Nonempty I] in
theorem outC_comp {S : Set Path} {k c : Path → ℝ} (hk : ContinuousOn k S) (hc : ContinuousOn c S)
    (hkp : ∀ z ∈ S, 0 < k z) (hcp : ∀ z ∈ S, 0 < c z) :
    ContinuousOn (fun z => outC E.P (c z) (k z)) S :=
  (comp_pos (outY_contOn h.reg) hk hkp).inf
    ((comp_pos bse_contOn hk hkp).mul (hc.rpow_const fun z hz => Or.inl (hcp z hz).ne'))

omit [Nonempty I] in
theorem rentC_comp {S : Set Path} {k c : Path → ℝ} (hk : ContinuousOn k S) (hc : ContinuousOn c S)
    (hkp : ∀ z ∈ S, 0 < k z) (hcp : ∀ z ∈ S, 0 < c z) :
    ContinuousOn (fun z => rentC E.P (c z) (k z)) S :=
  (continuousOn_const.mul (outC_comp h hk hc hkp hcp)).sub
    (continuousOn_const.mul ((comp_pos (computeAt_contOn h) hk hkp).inf hc))

variable [DecidableEq J]

theorem st_contOn (t : ℕ) :
    ContinuousOn (fun z : Path => KV E z t) (Box E alo ahi) ∧
    ContinuousOn (fun z : Path => CV E z t) (Box E alo ahi) := by
  induction t with
  | zero => exact ⟨continuousOn_const, continuousOn_const⟩
  | succ t ih =>
    obtain ⟨hk, hc⟩ := ih
    have hkp : ∀ z ∈ Box E alo ahi, 0 < KV E z t := fun z hz => (st_pos h hz t).1
    have hcp : ∀ z ∈ Box E alo ahi, 0 < CV E z t := fun z hz => (st_pos h hz t).2
    have hY := outC_comp h hk hc hkp hcp
    have hr := rentC_comp h hk hc hkp hcp
    have hI : ContinuousOn (fun z : Path => IV E z t) (Box E alo ahi) :=
      ((coord_cont t 3).continuousOn.mul hY).inf hr
    have hf : ContinuousOn (fun z : Path => fV E z t) (Box E alo ahi) :=
      (continuousOn_const.mul hY).add (hr.sub hI)
    exact ⟨(saveR_contOn h t).mul hf, (continuousOn_const.mul hc).add (hI.div_const _)⟩

theorem KV_contOn (t : ℕ) : ContinuousOn (fun z : Path => KV E z t) (Box E alo ahi) :=
  (st_contOn h t).1
theorem CV_contOn (t : ℕ) : ContinuousOn (fun z : Path => CV E z t) (Box E alo ahi) :=
  (st_contOn h t).2

theorem YV_contOn (t : ℕ) : ContinuousOn (fun z : Path => YV E z t) (Box E alo ahi) :=
  outC_comp h (KV_contOn h t) (CV_contOn h t) (fun _ hz => (st_pos h hz t).1)
    fun _ hz => (st_pos h hz t).2

theorem rnV_contOn (t : ℕ) : ContinuousOn (fun z : Path => rnV E z t) (Box E alo ahi) :=
  rentC_comp h (KV_contOn h t) (CV_contOn h t) (fun _ hz => (st_pos h hz t).1)
    fun _ hz => (st_pos h hz t).2

theorem IV_contOn (t : ℕ) : ContinuousOn (fun z : Path => IV E z t) (Box E alo ahi) :=
  ((coord_cont t 3).continuousOn.mul (YV_contOn h t)).inf (rnV_contOn h t)

theorem fV_contOn (t : ℕ) : ContinuousOn (fun z : Path => fV E z t) (Box E alo ahi) :=
  (continuousOn_const.mul (YV_contOn h t)).add ((rnV_contOn h t).sub (IV_contOn h t))

theorem capV_contOn (t : ℕ) : ContinuousOn (fun z : Path => capV E z t) (Box E alo ahi) :=
  ((continuousOn_const.sub ((coord_cont t 1).continuousOn.mul continuousOn_const)).mul
    (YV_contOn h t)).add ((rnV_contOn h t).sub (IV_contOn h t))

theorem useful_contOn (t : ℕ) : ContinuousOn (fun z : Path => useful E z t) (Box E alo ahi) :=
  (rnV_contOn h t).inf (continuousOn_const.mul (continuousOn_const.sup
    ((comp_pos (computeAt_contOn h) (KV_contOn h (t + 1)) fun _ hz => (st_pos h hz (t + 1)).1).sub
      (continuousOn_const.mul (CV_contOn h t)))))

theorem box_facts {z : Path} (hz : z ∈ Box E alo ahi) (t : ℕ) :
    0 < KV E z t ∧ 0 < CV E z t ∧ 0 < YV E z t ∧ 0 < fV E z t ∧ 0 < capV E z t ∧
      0 ≤ IV E z t ∧ IV E z t ≤ rnV E z t ∧ rnV E z t ≤ E.P.γ * YV E z t := by
  obtain ⟨h1, h2⟩ := st_pos h hz t
  have hY := outC_pos h.reg h2 h1
  have hI := inv_bounds h hz t h1 h2
  refine ⟨h1, h2, hY, res_pos h hz t h1 h2, ?_, hI.1, hI.2, rentC_le h.reg h2 h1⟩
  have := mul_pos (cap_net_pos h t (hz t).2.1) hY
  have h3 : IV E z t ≤ rnV E z t := hI.2
  show 0 < (E.P.α - z t 1 * E.lam t) * YV E z t + (rnV E z t - IV E z t)
  change 0 < (E.P.α - z t 1 * E.lam t) * YV E z t at this
  linarith

theorem dI_contOn (t : ℕ) (j : I) : ContinuousOn (fun z : Path => dI E z t j) (Box E alo ahi) := by
  have hm : ContinuousOn (fun z : Path => mpc E z t) (Box E alo ahi) :=
    continuousOn_const.mul ((comp_pos bse_contOn (KV_contOn h (t + 1))
      fun _ hz => (st_pos h hz (t + 1)).1).mul
        ((CV_contOn h (t + 1)).rpow_const fun _ hz => Or.inl (st_pos h hz (t + 1)).2.ne'))
  have hR : ContinuousOn (fun z : Path => RV E z (t + 1)) (Box E alo ahi) :=
    (capV_contOn h (t + 1)).div (KV_contOn h (t + 1)) fun _ hz => (st_pos h hz (t + 1)).1.ne'
  have hτ := (coord_cont (t + 1) 1).continuousOn (s := Box E alo ahi)
  refine (xV_contOn h t j).neg.add (ContinuousOn.div ?_ (continuousOn_const.mul hR) fun z hz => ?_)
  · refine ((xV_contOn h (t + 1) j).mul (((continuousOn_const.sub
      (hτ.mul continuousOn_const)).mul hm).add ((continuousOn_const.mul hm).sub
        continuousOn_const))).add (continuousOn_const.mul (ContinuousOn.mul ?_ hm))
    exact continuousOn_const.sub ((continuousOn_const.sub hτ).mul continuousOn_const)
  · obtain ⟨h1, -, -, -, h2, -⟩ := box_facts h hz (t + 1)
    exact (mul_pos h.bc_pos (div_pos h2 h1)).ne'

/-! ## The map -/

omit h [Nonempty I] [DecidableEq J] in
/-- One step of the map at sharpness `n`. -/
noncomputable def G (E : VoteEcon I κ J) (n : ℕ) (z : Path) : Path := fun t =>
  ![capV E z t / fV E z t,
    clamp E.tlo E.thi (z t 1 + ∑ j, E.rule.weights (xV E z t) j * sg n (dT E z t j)),
    clamp 0 1 (z t 2 + ∑ j, E.rule.weights (xV E z t) j * sg n (dI E z t j)),
    z t 2 * useful E z t / YV E z t]

theorem G_mem {z : Path} (hz : z ∈ Box E alo ahi) (n : ℕ) : G E n z ∈ Box E alo ahi := by
  intro t
  obtain ⟨hK, hC, hY, hf, hcap, hI0, hI1, hr⟩ := box_facts h hz t
  have hlm := h.lam_nonneg t
  have hτ := (hz t).2.1
  have hah := h.ahi_lt_one
  have hal := h.alo_pos
  have hal1 : alo ≤ 1 := le_trans h.alo_le hah.le
  have hfe : fV E z t = (1 - E.P.γ - E.lam t) * YV E z t + (rnV E z t - IV E z t) := rfl
  have hce : capV E z t = (E.P.α - z t 1 * E.lam t) * YV E z t + (rnV E z t - IV E z t) := rfl
  refine ⟨⟨?_, ?_⟩, clamp_mem h.tlo_le _, clamp_mem zero_le_one _, ⟨?_, ?_⟩⟩
  · show alo ≤ capV E z t / fV E z t
    rw [le_div_iff₀ hf, hfe, hce]
    have h1 := h.share_lo t
    have h2 : E.P.α - E.thi * E.lam t ≤ E.P.α - z t 1 * E.lam t := by
      nlinarith [mul_le_mul_of_nonneg_right hτ.2 hlm]
    have h3 := mul_le_mul_of_nonneg_right (le_trans h1 h2) hY.le
    nlinarith
  · show capV E z t / fV E z t ≤ ahi
    rw [div_le_iff₀ hf, hfe, hce]
    have h1 := h.share_hi t
    have h2 : E.P.α - z t 1 * E.lam t ≤ E.P.α - E.tlo * E.lam t := by
      nlinarith [mul_le_mul_of_nonneg_right hτ.1 hlm]
    have h3 := mul_le_mul_of_nonneg_right (show E.P.α - z t 1 * E.lam t + E.P.γ
      ≤ ahi * (1 - E.lam t) by linarith) hY.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hah.le)
      (show 0 ≤ E.P.γ * YV E z t - (rnV E z t - IV E z t) by linarith)]
  · show 0 ≤ z t 2 * useful E z t / YV E z t
    have : 0 ≤ useful E z t := le_min (le_trans hI0 hI1) (mul_nonneg h.bc_pos.le (le_max_left _ _))
    exact div_nonneg (mul_nonneg (hz t).2.2.1.1 this) hY.le
  · show z t 2 * useful E z t / YV E z t ≤ E.P.γ
    rw [div_le_iff₀ hY]
    have h1 : useful E z t ≤ rnV E z t := min_le_left _ _
    have h2 := (hz t).2.2.1
    have h3 : 0 ≤ useful E z t := le_min (le_trans hI0 hI1) (mul_nonneg h.bc_pos.le (le_max_left _ _))
    nlinarith [h2.1, h2.2]

omit [DecidableEq J] in
theorem weights_contOn (hw : ∀ j, Continuous fun x => E.rule.weights x j) (t : ℕ) (j : I) :
    ContinuousOn (fun z : Path => E.rule.weights (xV E z t) j) (Box E alo ahi) :=
  (hw j).comp_continuousOn (continuousOn_pi.mpr fun i => xV_contOn h t i)

theorem G_contOn (hw : ∀ j, Continuous fun x => E.rule.weights x j) (n t : ℕ) (i : Fin 4) :
    ContinuousOn (fun z : Path => G E n z t i) (Box E alo ahi) := by
  have hcl : ∀ lo hi : ℝ, Continuous (clamp lo hi) := fun lo hi =>
    continuous_const.max (continuous_const.min continuous_id)
  fin_cases i
  · exact (capV_contOn h t).div (fV_contOn h t) fun z hz => (box_facts h hz t).2.2.2.1.ne'
  · refine (hcl E.tlo E.thi).comp_continuousOn ((coord_cont t 1).continuousOn.add
      (continuousOn_finsetSum _ fun j _ => (weights_contOn h hw t j).mul
        ((sg_cont n).comp_continuousOn (continuousOn_const.sub (xV_contOn h t j)))))
  · refine (hcl 0 1).comp_continuousOn ((coord_cont t 2).continuousOn.add
      (continuousOn_finsetSum _ fun j _ => (weights_contOn h hw t j).mul
        ((sg_cont n).comp_continuousOn (dI_contOn h t j))))
  · exact ((coord_cont t 2).continuousOn.mul (useful_contOn h t)).div (YV_contOn h t)
      fun z hz => (box_facts h hz t).2.2.1.ne'

omit h [Nonempty I] [DecidableEq J] in
/-- A finite path continued by the lower corner. -/
noncomputable def ext (E : VoteEcon I κ J) (alo : ℝ) {N : ℕ} (v : Fin N → Fin 4 → ℝ) : Path :=
  fun t => if ht : t < N then v ⟨t, ht⟩ else loV E alo

/-- **A fixed point at every horizon (PROVED).** -/
theorem finite_fixed_point (hw : ∀ j, Continuous fun x => E.rule.weights x j) (N : ℕ) :
    ∃ z ∈ Box E alo ahi, ∀ t < N, z t = G E N z t := by
  set c : Set (Fin 4 → ℝ) := Set.pi Set.univ fun i => Set.Icc (loV E alo i) (hiV E ahi i) with hc
  have hlo : loV E alo ∈ c := by
    have : (fun _ => loV E alo : Path) ∈ Box E alo ahi := fun t =>
      ⟨⟨le_rfl, h.alo_le⟩, ⟨le_rfl, h.tlo_le⟩, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, h.reg.γ_pos.le⟩⟩
    exact mem_box_iff.mp this 0
  set S : Set (Fin N → Fin 4 → ℝ) := Set.pi Set.univ fun _ => c with hS
  have hext : ∀ v ∈ S, ext E alo v ∈ Box E alo ahi := fun v hv => mem_box_iff.mpr fun t => by
    unfold ext; split_ifs with ht
    · exact hv _ (Set.mem_univ _)
    · exact hlo
  have hextc : Continuous (ext E alo : (Fin N → Fin 4 → ℝ) → Path) := by
    refine continuous_pi fun t => ?_
    unfold ext
    by_cases ht : t < N
    · simp only [ht, dite_true]; exact continuous_apply _
    · simp only [ht, dite_false]; exact continuous_const
  let Φ : (Fin N → Fin 4 → ℝ) → Fin N → Fin 4 → ℝ := fun v t => G E N (ext E alo v) t
  have hΦm : ∀ v ∈ S, Φ v ∈ S := fun v hv t _ =>
    mem_box_iff.mp (G_mem h (hext v hv) N) t
  have hΦc : ContinuousOn Φ S := continuousOn_pi.mpr fun t => continuousOn_pi.mpr fun i =>
    (G_contOn h hw N t i).comp hextc.continuousOn hext
  let f : C(S, S) := ⟨fun v => ⟨Φ v.1, hΦm v.1 v.2⟩,
    (hΦc.comp_continuous continuous_subtype_val fun v => v.2).subtype_mk _⟩
  obtain ⟨v, hv⟩ := FixedPointToolkit.brouwer_interface S
    (convex_pi fun _ _ => convex_pi fun _ _ => convex_Icc _ _)
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
    ⟨fun _ => loV E alo, fun _ _ => hlo⟩ f
  refine ⟨ext E alo v.1, hext v.1 v.2, fun t ht => ?_⟩
  have h1 : Φ v.1 = v.1 := congrArg Subtype.val hv
  have h2 : ext E alo v.1 t = v.1 ⟨t, ht⟩ := by unfold ext; simp [ht]
  rw [h2]
  conv_lhs => rw [← h1]

/-! ## The limit -/

/-- **Votes in equilibrium (PROVED).** Households plan over the whole
horizon with the voted path in view. As voters they take the coming
returns, wages and votes as given, count added capacity through the next
date's income only, and decide the two questions one at a time. -/
theorem vote_equilibrium_exists (hw : ∀ j, Continuous fun x => E.rule.weights x j) :
    ∃ z, IsVoteEq E alo ahi z := by
  choose zN hbox hfix using finite_fixed_point h hw
  obtain ⟨z, hz, φ, hφ, hlim⟩ := (box_compact E alo ahi).tendsto_subseq hbox
  -- the limit along the subsequence of anything continuous on the box
  have lim : ∀ {f : Path → ℝ}, ContinuousOn f (Box E alo ahi) →
      Tendsto (fun n => f (zN (φ n))) atTop (𝓝 (f z)) := fun {f} hf =>
    (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hlim, Eventually.of_forall fun n => hbox (φ n)⟩)
  have hev : ∀ t, ∀ᶠ n in atTop, zN (φ n) t = G E (φ n) (zN (φ n)) t := fun t => by
    filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop t] with n hn using hfix _ t hn
  have hcons : Consistent E alo ahi z := by
    refine ⟨hz, fun t => ?_, fun t => ?_⟩
    · have hf := (box_facts h hz t).2.2.2.1
      have e : z t 0 = capV E z t / fV E z t := by
        refine tendsto_nhds_unique (lim (coord_cont t 0).continuousOn)
          ((lim ((capV_contOn h t).div (fV_contOn h t)
            fun z hz => (box_facts h hz t).2.2.2.1.ne')).congr' ?_)
        filter_upwards [hev t] with n hn
        rw [hn]; rfl
      rw [e, div_mul_cancel₀ _ hf.ne']
    · obtain ⟨-, -, hY, -, -, hI0, hI1, -⟩ := box_facts h hz t
      have e : z t 3 = z t 2 * useful E z t / YV E z t := by
        refine tendsto_nhds_unique (lim (coord_cont t 3).continuousOn)
          ((lim (((coord_cont t 2).continuousOn.mul (useful_contOn h t)).div (YV_contOn h t)
            fun z hz => (box_facts h hz t).2.2.1.ne')).congr' ?_)
        filter_upwards [hev t] with n hn
        rw [hn]; rfl
      have h1 : z t 3 * YV E z t = z t 2 * useful E z t := by rw [e, div_mul_cancel₀ _ hY.ne']
      show min (z t 3 * YV E z t) (rnV E z t) = _
      rw [h1, min_eq_left]
      have h2 : useful E z t ≤ rnV E z t := min_le_left _ _
      have h3 := (hz t).2.2.1
      have h4 : 0 ≤ useful E z t :=
        le_min (le_trans hI0 hI1) (mul_nonneg h.bc_pos.le (le_max_left _ _))
      nlinarith [h3.1, h3.2]
  have hx : ∀ {y : Path}, y ∈ Box E alo ahi → ∀ t j, 0 ≤ xV E y t j := fun {y} hy t j =>
    claimShare_nonneg (ahyp h hy) h.patient_labour h.blo_nonneg h.β_lo h.β_hi h.bhi_lt_one
      h.start_claims j t
  refine ⟨z, hcons, fun t τ hτ => ?_, fun t θ hθ => ?_⟩
  · refine ballot_limit (N := φ) hφ.tendsto_atTop E.rule h.quota (lim (coord_cont t 1).continuousOn)
      (x := fun n => xV E (zN (φ n)) t) (fun n j => hx (hbox _) t j) (hx hz t)
      (fun j => lim (weights_contOn h hw t j)) (d := fun n j => dT E (zN (φ n)) t j)
      (d0 := dT E z t) (fun j => lim (continuousOn_const.sub (xV_contOn h t j))) ?_
      (c := E.lam t * YV E z t) (mul_nonneg (h.lam_nonneg t) (YV_pos h hcons t).le) hτ
      fun j => (payT_sub t (z t 1) τ j).le
    filter_upwards [hev t] with n hn
    conv_lhs => rw [hn]
    rfl
  · refine ballot_limit (N := φ) hφ.tendsto_atTop E.rule h.quota (lim (coord_cont t 2).continuousOn)
      (x := fun n => xV E (zN (φ n)) t) (fun n j => hx (hbox _) t j) (hx hz t)
      (fun j => lim (weights_contOn h hw t j)) (d := fun n j => dI E (zN (φ n)) t j)
      (d0 := dI E z t) (fun j => lim (dI_contOn h t j)) ?_
      (c := useful E z t) (useful_nonneg h hcons t) hθ fun j => payI_le h hcons t hθ j
    filter_upwards [hev t] with n hn
    conv_lhs => rw [hn]
    rfl

end Continuity

end CompleteLoopVoteExistence

#print axioms CompleteLoopVoteExistence.mem_box_iff
#print axioms CompleteLoopVoteExistence.box_compact
#print axioms CompleteLoopVoteExistence.coord_cont
#print axioms CompleteLoopVoteExistence.qA_contOn
#print axioms CompleteLoopVoteExistence.v0A_den_ne
#print axioms CompleteLoopVoteExistence.v0A_contOn
#print axioms CompleteLoopVoteExistence.sh0_contOn
#print axioms CompleteLoopVoteExistence.sh_contOn
#print axioms CompleteLoopVoteExistence.BA_contOn
#print axioms CompleteLoopVoteExistence.ratio_contOn
#print axioms CompleteLoopVoteExistence.saveR_contOn
#print axioms CompleteLoopVoteExistence.yT_contOn
#print axioms CompleteLoopVoteExistence.xV_contOn
#print axioms CompleteLoopVoteExistence.comp_pos
#print axioms CompleteLoopVoteExistence.bse_contOn
#print axioms CompleteLoopVoteExistence.computeAt_contOn
#print axioms CompleteLoopVoteExistence.outC_comp
#print axioms CompleteLoopVoteExistence.rentC_comp
#print axioms CompleteLoopVoteExistence.st_contOn
#print axioms CompleteLoopVoteExistence.KV_contOn
#print axioms CompleteLoopVoteExistence.CV_contOn
#print axioms CompleteLoopVoteExistence.YV_contOn
#print axioms CompleteLoopVoteExistence.rnV_contOn
#print axioms CompleteLoopVoteExistence.IV_contOn
#print axioms CompleteLoopVoteExistence.fV_contOn
#print axioms CompleteLoopVoteExistence.capV_contOn
#print axioms CompleteLoopVoteExistence.useful_contOn
#print axioms CompleteLoopVoteExistence.box_facts
#print axioms CompleteLoopVoteExistence.dI_contOn
#print axioms CompleteLoopVoteExistence.G_mem
#print axioms CompleteLoopVoteExistence.weights_contOn
#print axioms CompleteLoopVoteExistence.G_contOn
#print axioms CompleteLoopVoteExistence.finite_fixed_point
#print axioms CompleteLoopVoteExistence.vote_equilibrium_exists
