/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteCRRA
import CompleteLoopVoteExistence

/-!
# Votes with CRRA households: an equilibrium exists

- `path_fixed_limit` (**PROVED**): for any sequence of maps of a box of paths
  into itself, each date continuous, finite-horizon fixed points have a
  limit, and each date's equation passes to it. Brouwer at each horizon,
  then compactness. Not tied to votes.
- `vote_equilibrium_exists` (**PROVED**): under `CHyp` and any voting rule with
  continuous weights there is a path on which capital is what households
  supply, capacity is what the floor rule and the voted investment build,
  and at every date no split and no investment share beats the one in
  force (`IsVoteEq5`).

The payoffs are lifetime wealth. `CompleteLoopVoteCRRAChain` shows that a
vote on wealth is a vote on CRRA lifetime utility.

**Named limits.** Voters take the coming returns, wages and votes as given.
On investment they look one date ahead: added capacity counts through the
next date's income only. The two questions are voted on one at a time.
Uniqueness is not claimed.
-/

namespace CompleteLoopVoteCRRAExistence

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopJoins CompleteLoopCRRADated CompleteLoopVoteEconomy CompleteLoopVoteHouseholds
  CompleteLoopVoteBallot CompleteLoopVoteCRRA

/-! ## A limit of finite-horizon fixed points, for any map on paths -/

section Paths

variable {d : ℕ}

/-- Paths that stay in one box at every date. -/
def PBox (lo hi : Fin d → ℝ) : Set (ℕ → Fin d → ℝ) :=
  {z | ∀ t i, z t i ∈ Set.Icc (lo i) (hi i)}

theorem pbox_compact (lo hi : Fin d → ℝ) : IsCompact (PBox lo hi) := by
  have : PBox lo hi = Set.pi Set.univ fun _ : ℕ => Set.pi Set.univ fun i => Set.Icc (lo i) (hi i) := by
    ext z
    exact ⟨fun h t _ i _ => h t i, fun h t i => h t trivial i trivial⟩
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

/-- **Fixed points at every horizon have a limit (PROVED).** For maps `G n`
of a box of paths into itself, each date continuous, some sequence of paths
converges, and at each date its members are fixed by `G (φ n)` from some
point on. -/
theorem path_fixed_limit {lo hi : Fin d → ℝ} (hle : ∀ i, lo i ≤ hi i)
    (G : ℕ → (ℕ → Fin d → ℝ) → ℕ → Fin d → ℝ)
    (hmem : ∀ n, ∀ z ∈ PBox lo hi, G n z ∈ PBox lo hi)
    (hcont : ∀ n t i, ContinuousOn (fun z => G n z t i) (PBox lo hi)) :
    ∃ w : ℕ → ℕ → Fin d → ℝ, ∃ z ∈ PBox lo hi, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ n, w n ∈ PBox lo hi) ∧ Tendsto w atTop (𝓝 z) ∧
      ∀ t, ∀ᶠ n in atTop, w n t = G (φ n) (w n) t := by
  have fin : ∀ N : ℕ, ∃ z ∈ PBox lo hi, ∀ t < N, z t = G N z t := by
    intro N
    set S : Set (Fin N → Fin d → ℝ) := Set.pi Set.univ fun _ => Set.pi Set.univ fun i =>
      Set.Icc (lo i) (hi i) with hS
    let ex : (Fin N → Fin d → ℝ) → ℕ → Fin d → ℝ := fun v t => if ht : t < N then v ⟨t, ht⟩ else lo
    have hex : ∀ v ∈ S, ex v ∈ PBox lo hi := fun v hv t i => by
      simp only [ex]; split_ifs with ht
      · exact hv ⟨t, ht⟩ trivial i trivial
      · exact ⟨le_rfl, hle i⟩
    have hexc : Continuous ex := by
      refine continuous_pi fun t => ?_
      simp only [ex]
      by_cases ht : t < N
      · simp only [ht, dite_true]; exact continuous_apply _
      · simp only [ht, dite_false]; exact continuous_const
    let Φ : (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ := fun v t => G N (ex v) t
    have hΦm : ∀ v ∈ S, Φ v ∈ S := fun v hv t _ i _ => hmem N _ (hex v hv) t i
    have hΦc : ContinuousOn Φ S := continuousOn_pi.mpr fun t => continuousOn_pi.mpr fun i =>
      (hcont N t i).comp hexc.continuousOn hex
    let f : C(S, S) := ⟨fun v => ⟨Φ v.1, hΦm v.1 v.2⟩,
      (hΦc.comp_continuous continuous_subtype_val fun v => v.2).subtype_mk _⟩
    obtain ⟨v, hv⟩ := FixedPointToolkit.brouwer_interface S
      (convex_pi fun _ _ => convex_pi fun _ _ => convex_Icc _ _)
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
      ⟨fun _ => lo, fun _ _ i _ => ⟨le_rfl, hle i⟩⟩ f
    refine ⟨ex v.1, hex v.1 v.2, fun t ht => ?_⟩
    have h1 : Φ v.1 = v.1 := congrArg Subtype.val hv
    have h2 : ex v.1 t = v.1 ⟨t, ht⟩ := by simp only [ex, ht, dite_true]
    rw [h2]
    conv_lhs => rw [← h1]
  choose zN hbox hfix using fin
  obtain ⟨z, hz, φ, hφ, hlim⟩ := (pbox_compact lo hi).tendsto_subseq hbox
  refine ⟨fun n => zN (φ n), z, hz, φ, hφ, fun n => hbox _, hlim, fun t => ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop t] with n hn using hfix _ t hn

end Paths

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## Payoffs -/

section Defs

variable (E : CEcon I κ J) (x : Path5)

/-- Claim shares at date `t`. -/
noncomputable def xC (t : ℕ) (j : I) : ℝ :=
  (th (blk E x) (x 0 4) j t - E.ℓ j * (1 - x t 4)) / x t 4

/-- Household `j`'s total wealth. -/
noncomputable def wealthC (t : ℕ) (j : I) : ℝ :=
  th (blk E x) (x 0 4) j t * (capC E x t / x t 4)

/-- Household `j`'s lifetime wealth when the split at date `t` is `τ`. Labour
also holds the value of later wages, total wealth less resources. -/
noncomputable def payTC (t : ℕ) (τ : ℝ) (j : I) : ℝ :=
  xC E x t j * ((E.P.α - τ * E.lam t) * YC E x t + (rnC E x t - IC E x t)
      + (1 - E.P.δ) * x t 0)
    + E.ℓ j * ((1 - E.P.α - E.P.γ - (1 - τ) * E.lam t) * YC E x t
      + (capC E x t / x t 4 - fC E x t))

/-- Next date's capacity when the investment share at date `t` is `θ`. -/
noncomputable def capNextC (t : ℕ) (θ : ℝ) : ℝ :=
  (1 - E.dc) * x t 1 + spend E x t θ / E.bc

/-- Household `j`'s income at the next date, from the compute market that
clears there at the capacity `capNextC t θ`. -/
noncomputable def incNextC (t : ℕ) (θ : ℝ) (j : I) : ℝ :=
  xC E x (t + 1) j * ((E.P.α - x (t + 1) 2 * E.lam (t + 1))
      * outC E.P (capNextC E x t θ) (x (t + 1) 0)
      + (rentC E.P (capNextC E x t θ) (x (t + 1) 0) - IC E x (t + 1)))
    + E.ℓ j * ((1 - E.P.α - E.P.γ - (1 - x (t + 1) 2) * E.lam (t + 1))
      * outC E.P (capNextC E x t θ) (x (t + 1) 0))

/-- Household `j`'s lifetime wealth when the investment share at date `t` is `θ`. -/
noncomputable def payIC (t : ℕ) (θ : ℝ) (j : I) : ℝ :=
  wealthC E x t j + xC E x t j * (IC E x t - spend E x t θ)
    + (incNextC E x t θ j - incNextC E x t (x t 3) j) / (blk E x).R (t + 1)

/-- The marginal product of capacity at the next date. -/
noncomputable def mpcC (t : ℕ) : ℝ :=
  E.P.γ * (bse E.P (x (t + 1) 0) * x (t + 1) 1 ^ (E.P.γ - 1))

/-- Household `j`'s marginal gain from moving the levy to capital income. -/
noncomputable def dTC (t : ℕ) (j : I) : ℝ := E.ℓ j - xC E x t j

/-- Household `j`'s marginal gain from investment, per unit invested. -/
noncomputable def dIC (t : ℕ) (j : I) : ℝ :=
  -xC E x t j + (xC E x (t + 1) j * ((E.P.α - x (t + 1) 2 * E.lam (t + 1)) * mpcC E x t
      + (E.P.γ * mpcC E x t - uc E.P))
    + E.ℓ j * ((1 - E.P.α - E.P.γ - (1 - x (t + 1) 2) * E.lam (t + 1)) * mpcC E x t))
      / (E.bc * (blk E x).R (t + 1))

/-- One step of the map at sharpness `n`. -/
noncomputable def G5 (n : ℕ) : Path5 := fun t =>
  ![nextK E x t, nextC E x t,
    clamp E.tlo E.thi (x t 2 + ∑ j, E.rule.weights (xC E x t) j * sg n (dTC E x t j)),
    clamp 0 1 (x t 3 + ∑ j, E.rule.weights (xC E x t) j * sg n (dIC E x t j)),
    (blk E x).a t * (1 - BC E x t + BC E x t * x (t + 1) 4)]

/-- **A consistent path:** capital is what households supply, capacity is
what investment builds, and `u` is the household side's own. -/
structure Consistent5 (E : CEcon I κ J) (b : Bds) (x : Path5) : Prop where
  box : x ∈ Box5 E b
  capital : ∀ t, x t 0 = nextK E x t
  capacity : ∀ t, x t 1 = nextC E x t
  wealth : ∀ t, x t 4 = (blk E x).a t * (1 - BC E x t + BC E x t * x (t + 1) 4)

/-- **A vote equilibrium.** At every date no split of the levy and no
investment share beats the one in force. -/
structure IsVoteEq5 (E : CEcon I κ J) (b : Bds) (x : Path5) : Prop
    extends Consistent5 E b x where
  split_unbeaten : ∀ t, ∀ τ ∈ Set.Icc E.tlo E.thi,
    ¬ Carries E.rule (xC E x t) (payTC E x t) τ (x t 2)
  invest_unbeaten : ∀ t, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    ¬ Carries E.rule (xC E x t) (payIC E x t) θ (x t 3)

end Defs

/-! ## Who gains -/

theorem payTC_sub (E : CEcon I κ J) (x : Path5) (t : ℕ) (τ τ' : ℝ) (j : I) :
    payTC E x t τ' j - payTC E x t τ j = (τ' - τ) * (E.lam t * YC E x t * dTC E x t j) := by
  unfold payTC dTC; ring

section Gains

variable [DecidableEq J] [Nonempty I] {E : CEcon I κ J} {b : Bds} (h : CHyp E b) {x : Path5}
  (hx : x ∈ Box5 E b)
include h hx

omit [Nonempty I] [DecidableEq J] in
/-- More investment never passes next date's demand. -/
theorem capNext_dem (t : ℕ) (hJ : 0 < topC E x t - baseC E x t) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 < capNextC E x t θ ∧ capNextC E x t θ ≤ computeAt E.P (x (t + 1) 0) := by
  have hb := h.bc_pos
  have hbase := base_nonneg h x t
  have h1 := mul_nonneg hθ.1 hJ.le
  have h2 := mul_le_mul_of_nonneg_right hθ.2 hJ.le
  have hsp0 : 0 ≤ spend E x t θ := by unfold spend; linarith
  have hsp1 : spend E x t θ ≤ topC E x t := by unfold spend; linarith
  have h3 : topC E x t ≤ E.bc * max 0 (computeAt E.P (x (t + 1) 0) - (1 - E.dc) * x t 1) :=
    min_le_right _ _
  have hpos : 0 < computeAt E.P (x (t + 1) 0) - (1 - E.dc) * x t 1 := by
    by_contra hn
    rw [max_eq_left (not_lt.mp hn), mul_zero] at h3
    linarith
  rw [max_eq_right hpos.le] at h3
  constructor
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [h.dc_lt_one]) (C_pos h hx t))
      (div_nonneg hsp0 hb.le)
  · have : spend E x t θ / E.bc ≤ computeAt E.P (x (t + 1) 0) - (1 - E.dc) * x t 1 := by
      rw [div_le_iff₀ hb]; linarith
    unfold capNextC; linarith

/-- **The gain from another investment share (PROVED).** -/
theorem payIC_le (hcap : ∀ t, x (t + 1) 1 = nextC E x (t + 1)) (t : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (j : I) :
    payIC E x t θ j - payIC E x t (x t 3) j
      ≤ (θ - x t 3) * ((topC E x t - baseC E x t) * dIC E x t j) := by
  have hC0 : capNextC E x t (x t 3) = x (t + 1) 1 := (hcap t).symm
  have hgap := base_le_top h hx t
  rcases (sub_nonneg.mpr hgap).eq_or_lt with hJ | hJ
  · have hs : ∀ θ, spend E x t θ = baseC E x t := fun θ => by unfold spend; rw [← hJ]; ring
    have h1 : payIC E x t θ j = payIC E x t (x t 3) j := by
      unfold payIC incNextC capNextC; rw [hs, hs]
    rw [h1, ← hJ]; simp
  · have hP := h.reg
    have hθ3 := (hx t).2.2.2.1
    have hK := K_pos h hx (t + 1)
    have hR : 0 < (blk E x).R (t + 1) := h.Rlo_pos.trans_le (ret_mem h hx (t + 1)).1
    have hb := h.bc_pos
    have hCz := C_pos h hx (t + 1)
    obtain ⟨hC, hD⟩ := capNext_dem h hx t hJ hθ
    obtain ⟨hC2, hDz⟩ := capNext_dem h hx t hJ hθ3
    have hbse := bse_pos hP hK
    have o1 := outC_binding hP hC hK hD
    have o2 := outC_binding hP hC2 hK hDz
    have r1 : rentC E.P (capNextC E x t θ) (x (t + 1) 0)
        = E.P.γ * outC E.P (capNextC E x t θ) (x (t + 1) 0) - uc E.P * capNextC E x t θ := by
      unfold rentC; rw [min_eq_right hD]
    have r2 : rentC E.P (capNextC E x t (x t 3)) (x (t + 1) 0)
        = E.P.γ * outC E.P (capNextC E x t (x t 3)) (x (t + 1) 0)
          - uc E.P * capNextC E x t (x t 3) := by
      unfold rentC; rw [min_eq_right hDz]
    set Y1 := outC E.P (capNextC E x t θ) (x (t + 1) 0) with hY1
    set Y2 := outC E.P (capNextC E x t (x t 3)) (x (t + 1) 0) with hY2
    set dC := capNextC E x t θ - capNextC E x t (x t 3) with hdC
    have hdC' : dC = (θ - x t 3) * (topC E x t - baseC E x t) / E.bc := by
      rw [hdC]; unfold capNextC spend; ring
    have hY : Y1 - Y2 ≤ mpcC E x t * dC := by
      have ht := rpow_tangent hP.γ_pos hP.γ_lt_one hC2 hC
      have := mul_le_mul_of_nonneg_left ht hbse.le
      rw [o1, o2]
      unfold mpcC
      rw [← hC0]
      calc _ ≤ bse E.P (x (t + 1) 0) * (capNextC E x t (x t 3) ^ E.P.γ
            + E.P.γ * capNextC E x t (x t 3) ^ (E.P.γ - 1)
              * (capNextC E x t θ - capNextC E x t (x t 3)))
            - bse E.P (x (t + 1) 0) * capNextC E x t (x t 3) ^ E.P.γ := by linarith
        _ = _ := by rw [hdC]; ring
    have hx' : 0 ≤ xC E x (t + 1) j := claims_nonneg h hx j (t + 1)
    obtain ⟨hc1, hc2⟩ := split_pos h hx (t + 1)
    set A := E.P.α - x (t + 1) 2 * E.lam (t + 1)
    set W := 1 - E.P.α - E.P.γ - (1 - x (t + 1) 2) * E.lam (t + 1)
    have hinc : incNextC E x t θ j - incNextC E x t (x t 3) j
        ≤ (xC E x (t + 1) j * (A * mpcC E x t + (E.P.γ * mpcC E x t - uc E.P))
          + E.ℓ j * (W * mpcC E x t)) * dC := by
      have e : incNextC E x t θ j - incNextC E x t (x t 3) j
          = (xC E x (t + 1) j * (A + E.P.γ) + E.ℓ j * W) * (Y1 - Y2)
            - xC E x (t + 1) j * uc E.P * dC := by
        unfold incNextC; rw [r1, r2, hdC]; ring
      rw [e]
      have hcoef : 0 ≤ xC E x (t + 1) j * (A + E.P.γ) + E.ℓ j * W :=
        add_nonneg (mul_nonneg hx' (by linarith [hP.γ_pos])) (mul_nonneg (h.ℓ_nonneg j) hc2.le)
      have := mul_le_mul_of_nonneg_left hY hcoef
      calc _ ≤ (xC E x (t + 1) j * (A + E.P.γ) + E.ℓ j * W) * (mpcC E x t * dC)
            - xC E x (t + 1) j * uc E.P * dC := by linarith
        _ = _ := by ring
    have hdiv := div_le_div_of_nonneg_right hinc hR.le
    have hsp : IC E x t - spend E x t θ = -((θ - x t 3) * (topC E x t - baseC E x t)) := by
      unfold IC spend; ring
    have hsp0 : IC E x t - spend E x t (x t 3) = 0 := sub_self _
    unfold payIC
    rw [sub_self, zero_div, hsp, hsp0]
    unfold dIC
    calc _ ≤ xC E x t j * -((θ - x t 3) * (topC E x t - baseC E x t))
          + (xC E x (t + 1) j * (A * mpcC E x t + (E.P.γ * mpcC E x t - uc E.P))
            + E.ℓ j * (W * mpcC E x t)) * dC / (blk E x).R (t + 1) := by linarith
      _ = _ := by rw [hdC']; field_simp; ring

end Gains

/-! ## Continuity on the box -/

section Continuity

variable [DecidableEq J] {E : CEcon I κ J} {b : Bds}

theorem co (t : ℕ) (i : Fin 5) {S : Set Path5} : ContinuousOn (fun x : Path5 => x t i) S :=
  ((continuous_apply i).comp (continuous_apply t)).continuousOn

theorem comp_pos5 {S : Set Path5} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0)) {g : Path5 → ℝ}
    (hg : ContinuousOn g S) (hpos : ∀ z ∈ S, 0 < g z) : ContinuousOn (fun z => f (g z)) S :=
  hf.comp hg fun z hz => hpos z hz

variable (h : CHyp E b)
include h

omit [DecidableEq J] h in
theorem bseC_contOn : ContinuousOn (bse E.P) (Set.Ioi 0) := by
  unfold bse FirmOptimalComputeDemand.base
  exact (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx => Or.inl (ne_of_gt hx))).mul
    continuousOn_const

omit [DecidableEq J] in
theorem demand_contOn : ContinuousOn (computeAt E.P) (Set.Ioi 0) := by
  unfold computeAt FirmOptimalComputeDemand.Cstar
  refine ContinuousOn.rpow_const ?_ fun x hx => Or.inl ?_
  · exact (continuousOn_const.mul (bseC_contOn)).div continuousOn_const
      fun _ _ => h.reg.unitCost_pos.ne'
  · exact (div_pos (mul_pos h.reg.γ_pos (bse_pos h.reg hx)) h.reg.unitCost_pos).ne'

omit [DecidableEq J] in
theorem YC_contOn (t : ℕ) : ContinuousOn (fun x => YC E x t) (Box5 E b) :=
  (comp_pos5 (outY_contOn h.reg) (co t 0) fun _ hx => K_pos h hx t).inf
    ((comp_pos5 (bseC_contOn) (co t 0) fun _ hx => K_pos h hx t).mul
      ((co t 1).rpow_const fun _ hx => Or.inl (C_pos h hx t).ne'))

omit [DecidableEq J] in
theorem rnC_contOn (t : ℕ) : ContinuousOn (fun x => rnC E x t) (Box5 E b) :=
  (continuousOn_const.mul (YC_contOn h t)).sub (continuousOn_const.mul
    ((comp_pos5 (demand_contOn h) (co t 0) fun _ hx => K_pos h hx t).inf (co t 1)))

omit [DecidableEq J] in
theorem IC_contOn (t : ℕ) : ContinuousOn (fun x => IC E x t) (Box5 E b) := by
  have hb : ContinuousOn (fun x => baseC E x t) (Box5 E b) :=
    continuousOn_const.mul (continuousOn_const.sup
      (continuousOn_const.sub (continuousOn_const.mul (co t 1))))
  have ht : ContinuousOn (fun x => topC E x t) (Box5 E b) :=
    (rnC_contOn h t).inf (continuousOn_const.mul (continuousOn_const.sup
      ((comp_pos5 (demand_contOn h) (co (t + 1) 0) fun _ hx => K_pos h hx (t + 1)).sub
        (continuousOn_const.mul (co t 1)))))
  exact hb.add ((co t 3).mul (ht.sub hb))

omit [DecidableEq J] in
theorem capC_contOn (t : ℕ) : ContinuousOn (fun x => capC E x t) (Box5 E b) :=
  (((continuousOn_const.sub ((co t 2).mul continuousOn_const)).mul (YC_contOn h t)).add
    ((rnC_contOn h t).sub (IC_contOn h t))).add (continuousOn_const.mul (co t 0))

omit [DecidableEq J] in
theorem fC_contOn (t : ℕ) : ContinuousOn (fun x => fC E x t) (Box5 E b) :=
  (capC_contOn h t).add ((continuousOn_const.sub
    ((continuousOn_const.sub (co t 2)).mul continuousOn_const)).mul (YC_contOn h t))

omit [DecidableEq J] in
theorem R_contOn (t : ℕ) : ContinuousOn (fun x => (blk E x).R t) (Box5 E b) :=
  (capC_contOn h t).div (co t 0) fun _ hx => (K_pos h hx t).ne'

theorem a_contOn (t : ℕ) : ContinuousOn (fun x => (blk E x).a t) (Box5 E b) :=
  (capC_contOn h t).div (fC_contOn h t) fun _ hx => (f_pos h hx t).ne'

/-- Saved fractions move continuously with the whole path of returns. -/
theorem phi_contOn (j : I) (t : ℕ) : ContinuousOn (fun x => phi (blk E x) j t) (Box5 E b) := by
  have hρ : ∀ t, ContinuousOn (fun x => rho (E.σ j) (E.P.β j) (blk E x).R t) (Box5 E b) := by
    intro t
    unfold rho
    simp_rw [kapT_eq]
    have hR : ∀ x ∈ Box5 E b, 0 < (blk E x).R (t + 1) := fun x hx =>
      h.Rlo_pos.trans_le (ret_mem h hx (t + 1)).1
    refine ContinuousOn.rpow_const (continuousOn_const.mul ((R_contOn h (t + 1)).rpow_const
      fun x hx => Or.inl (hR x hx).ne')) fun x hx => Or.inl ?_
    exact (mul_pos (h.reg.β_pos j) (Real.rpow_pos_of_pos (hR x hx) _)).ne'
  have hpath : ∀ x ∈ Box5 E b, PathHyp (E.σ j) (E.P.β j) (blk E x).R b.k := fun x hx =>
    (blk_hyp h hx).path j
  have hz : ∀ t, ContinuousOn (fun x => z (E.σ j) (E.P.β j) (blk E x).R t) (Box5 E b) := by
    intro t
    by_cases hne : (Box5 E b).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have H0 := hpath x0 hx0
      unfold z
      refine continuousOn_tsum (u := fun n => (b.k ^ (1 / E.σ j)) ^ n) (fun n => ?_)
        (summable_geometric_of_lt_one (Real.rpow_nonneg (k_pos H0).le _) (r_lt_one H0))
        fun n x hx => ?_
      · unfold prodRho
        exact continuousOn_finsetProd _ fun s _ => hρ _
      · rw [Real.norm_of_nonneg (prodRho_nonneg (hpath x hx) t n)]
        exact prodRho_le (hpath x hx) t n
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact continuousOn_empty _
  exact ((hρ t).mul (hz (t + 1))).div (hz t) fun x hx => (z_pos (hpath x hx) t).ne'

theorem Mn_contOn (t : ℕ) : ContinuousOn (fun x => Mn (blk E x) (x 0 4) t) (Box5 E b) := by
  unfold Mn th0 pr
  refine continuousOn_finsetSum _ fun j _ => ContinuousOn.mul ?_ ?_
  · exact (continuousOn_const.mul (co 0 4)).add
      (continuousOn_const.mul (continuousOn_const.sub (co 0 4)))
  · exact continuousOn_finsetProd _ fun s _ => phi_contOn h j s

theorem BC_contOn (t : ℕ) : ContinuousOn (fun x => BC E x t) (Box5 E b) :=
  (Mn_contOn h (t + 1)).div (Mn_contOn h t) fun _ hx =>
    (Mn_pos (blk_hyp h hx) (u0_in h hx) t).ne'

theorem xC_contOn (t : ℕ) (j : I) : ContinuousOn (fun x => xC E x t j) (Box5 E b) := by
  refine ContinuousOn.div (ContinuousOn.sub ?_ (continuousOn_const.mul
    (continuousOn_const.sub (co t 4)))) (co t 4) fun _ hx => (u_pos h hx t).ne'
  unfold th th0 pr
  refine ContinuousOn.div (ContinuousOn.mul ?_ ?_) (Mn_contOn h t) fun _ hx =>
    (Mn_pos (blk_hyp h hx) (u0_in h hx) t).ne'
  · exact (continuousOn_const.mul (co 0 4)).add
      (continuousOn_const.mul (continuousOn_const.sub (co 0 4)))
  · exact continuousOn_finsetProd _ fun s _ => phi_contOn h j s

theorem dIC_contOn (t : ℕ) (j : I) : ContinuousOn (fun x => dIC E x t j) (Box5 E b) := by
  have hm : ContinuousOn (fun x => mpcC E x t) (Box5 E b) :=
    continuousOn_const.mul ((comp_pos5 (bseC_contOn) (co (t + 1) 0)
      fun _ hx => K_pos h hx (t + 1)).mul
        ((co (t + 1) 1).rpow_const fun _ hx => Or.inl (C_pos h hx (t + 1)).ne'))
  refine (xC_contOn h t j).neg.add (ContinuousOn.div ?_ (continuousOn_const.mul
    (R_contOn h (t + 1))) fun x hx => ?_)
  · refine ((xC_contOn h (t + 1) j).mul (((continuousOn_const.sub
      ((co (t + 1) 2).mul continuousOn_const)).mul hm).add ((continuousOn_const.mul hm).sub
        continuousOn_const))).add (continuousOn_const.mul (ContinuousOn.mul ?_ hm))
    exact continuousOn_const.sub ((continuousOn_const.sub (co (t + 1) 2)).mul continuousOn_const)
  · exact (mul_pos h.bc_pos (h.Rlo_pos.trans_le (ret_mem h hx (t + 1)).1)).ne'

theorem weightsC_contOn (hw : ∀ j, Continuous fun y => E.rule.weights y j) (t : ℕ) (j : I) :
    ContinuousOn (fun x => E.rule.weights (xC E x t) j) (Box5 E b) :=
  (hw j).comp_continuousOn (continuousOn_pi.mpr fun i => xC_contOn h t i)

theorem den_contOn (t : ℕ) :
    ContinuousOn (fun x => 1 - BC E x t + BC E x t * x (t + 1) 4) (Box5 E b) :=
  (continuousOn_const.sub (BC_contOn h t)).add ((BC_contOn h t).mul (co (t + 1) 4))

theorem G5_contOn (hw : ∀ j, Continuous fun y => E.rule.weights y j) (n t : ℕ) (i : Fin 5) :
    ContinuousOn (fun x => G5 E x n t i) (Box5 E b) := by
  have hcl : ∀ lo hi : ℝ, Continuous (clamp lo hi) := fun lo hi =>
    continuous_const.max (continuous_const.min continuous_id)
  fin_cases i
  · show ContinuousOn (fun x => nextK E x t) _
    cases t with
    | zero => exact continuousOn_const
    | succ t =>
      exact (((BC_contOn h t).mul (co (t + 1) 4)).div (den_contOn h t)
        fun x hx => (den_bounds h hx t).1.ne').mul (fC_contOn h t)
  · show ContinuousOn (fun x => nextC E x t) _
    cases t with
    | zero => exact continuousOn_const
    | succ t => exact (continuousOn_const.mul (co t 1)).add ((IC_contOn h t).div_const _)
  · exact (hcl E.tlo E.thi).comp_continuousOn ((co t 2).add
      (continuousOn_finsetSum _ fun j _ => (weightsC_contOn h hw t j).mul
        ((sg_cont n).comp_continuousOn (continuousOn_const.sub (xC_contOn h t j)))))
  · exact (hcl 0 1).comp_continuousOn ((co t 3).add
      (continuousOn_finsetSum _ fun j _ => (weightsC_contOn h hw t j).mul
        ((sg_cont n).comp_continuousOn (dIC_contOn h t j))))
  · exact (a_contOn h t).mul (den_contOn h t)

end Continuity

/-! ## Existence -/

section Exists

variable [DecidableEq J] [Nonempty I] {E : CEcon I κ J} {b : Bds} (h : CHyp E b)
include h

omit [DecidableEq J] [Nonempty I] h in
theorem box5_eq (E : CEcon I κ J) (b : Bds) : Box5 E b = PBox ![b.m, E.cl, E.tlo, 0, b.ulo] ![b.M, b.ch, E.thi, 1, 1] := by
  ext x
  simp [Box5, PBox, Fin.forall_fin_succ]

omit [Nonempty I] in
theorem G5_mem {x : Path5} (hx : x ∈ Box5 E b) (n : ℕ) : G5 E x n ∈ Box5 E b := fun t =>
  ⟨nextK_mem h hx t, nextC_mem h hx t, clamp_mem h.tlo_le _, clamp_mem zero_le_one _,
    nextU_mem h hx t⟩

omit [Nonempty I] [DecidableEq J] in
/-- The return range is not empty. -/
theorem Rlo_le_Rhi : b.Rlo ≤ b.Rhi := by
  have hc := h.ret_hi
  have hd := h.ret_lo 0
  have hM : 0 < b.M := h.reg.K0_pos.trans_le h.le_M
  have h2 := (outC_div_anti h.reg (αγ h) h.cl_pos h.m_pos (h.m_le.trans h.le_M)).trans
    (div_le_div_of_nonneg_right (min_le_left _ _) h.m_pos.le)
  have h3 := div_pos (outC_pos h.reg h.cl_pos hM) hM
  have h4 := mul_nonneg (h.tlo_nonneg.trans h.tlo_le) (h.lam_nonneg 0)
  have h5 := h.reg.α_pos
  have h6 := h.reg.γ_pos
  have h7 : (E.P.α - E.thi * E.lam 0) * (outC E.P E.cl b.M / b.M)
      ≤ (E.P.α + E.P.γ) * (outC E.P E.cl b.M / b.M) :=
    mul_le_mul_of_nonneg_right (by linarith) h3.le
  have h8 := mul_le_mul_of_nonneg_left h2 (add_pos h5 h6).le
  linarith

omit [DecidableEq J] in
theorem r_nonneg : 0 ≤ b.r := by
  let j := Classical.arbitrary I
  have hk : 0 < b.k := (mul_pos (h.reg.β_pos j) (Real.rpow_pos_of_pos h.Rlo_pos _)).trans_le
    (h.hk j b.Rlo le_rfl (Rlo_le_Rhi h))
  exact (Real.rpow_nonneg hk.le _).trans (h.hr j)

omit [DecidableEq J] in
theorem corners (i : Fin 5) : (![b.m, E.cl, E.tlo, 0, b.ulo] : Fin 5 → ℝ) i
    ≤ (![b.M, b.ch, E.thi, 1, 1] : Fin 5 → ℝ) i := by
  have hu : b.ulo ≤ 1 := by
    have h1 := h.alo_pos
    have h2 := r_nonneg h
    unfold Bds.ulo
    nlinarith [h.alo_le_one, h.r_lt_one, mul_nonneg h1.le h2]
  fin_cases i
  · exact h.m_le.trans h.le_M
  · exact h.cl_le.trans h.le_ch
  · exact h.tlo_le
  · exact zero_le_one
  · exact hu

/-- What the limit of the finite-horizon paths gives. -/
theorem limit_path (hw : ∀ j, Continuous fun y => E.rule.weights y j) :
    ∃ w : ℕ → Path5, ∃ x ∈ Box5 E b, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ n, w n ∈ Box5 E b) ∧ Tendsto w atTop (𝓝 x) ∧
      ∀ t, ∀ᶠ n in atTop, ∀ i, w n t i = G5 E (w n) (φ n) t i := by
  have hB := box5_eq E b
  obtain ⟨w, x, hx, φ, hφ, hbox, hlim, hev⟩ := path_fixed_limit (corners h)
    (fun n x => G5 E x n)
    (fun n x hx => by rw [← hB] at hx ⊢; exact G5_mem h hx n)
    (fun n t i => by rw [← hB]; exact G5_contOn h hw n t i)
  rw [← hB] at hx
  exact ⟨w, x, hx, φ, hφ, fun n => by rw [hB]; exact hbox n, hlim, fun t =>
    (hev t).mono fun n hn i => congrFun hn i⟩

omit h [DecidableEq J] [Nonempty I] in
theorem G5_split (x : Path5) (n t : ℕ) : G5 E x n t 2
    = clamp E.tlo E.thi (x t 2 + ∑ j, E.rule.weights (xC E x t) j * sg n (dTC E x t j)) := rfl

omit h [DecidableEq J] [Nonempty I] in
theorem G5_inv (x : Path5) (n t : ℕ) : G5 E x n t 3
    = clamp 0 1 (x t 3 + ∑ j, E.rule.weights (xC E x t) j * sg n (dIC E x t j)) := rfl

omit h [DecidableEq J] [Nonempty I] in
theorem G5_K (x : Path5) (n t : ℕ) : G5 E x n t 0 = nextK E x t := rfl

omit h [DecidableEq J] [Nonempty I] in
theorem G5_C (x : Path5) (n t : ℕ) : G5 E x n t 1 = nextC E x t := rfl

omit h [DecidableEq J] [Nonempty I] in
theorem G5_u (x : Path5) (n t : ℕ) : G5 E x n t 4
    = (blk E x).a t * (1 - BC E x t + BC E x t * x (t + 1) 4) := rfl

/-- **Votes in equilibrium with CRRA households (PROVED).** -/
theorem vote_equilibrium_exists (hw : ∀ j, Continuous fun y => E.rule.weights y j) :
    ∃ x, IsVoteEq5 E b x := by
  obtain ⟨w, x, hx, φ, hφ, hbox, hlim, hev⟩ := limit_path h hw
  have lim : ∀ {f : Path5 → ℝ}, ContinuousOn f (Box5 E b) →
      Tendsto (fun n => f (w n)) atTop (𝓝 (f x)) := fun {f} hf =>
    (hf x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hbox⟩)
  -- an equation that the finite paths meet passes to the limit
  have pass : ∀ (t : ℕ) (i : Fin 5) (f : Path5 → ℝ), ContinuousOn f (Box5 E b) →
      (∀ n y, G5 E y n t i = f y) → x t i = f x := by
    intro t i f hf hi
    refine tendsto_nhds_unique (lim (co t i)) ((lim hf).congr' ?_)
    filter_upwards [hev t] with n hn
    rw [← hi (φ n) (w n)]
    exact (hn i).symm
  have hcons : Consistent5 E b x :=
    ⟨hx, fun t => pass t 0 _ (G5_contOn h hw 0 t 0) fun n y => (G5_K y n t).trans (G5_K y 0 t).symm,
      fun t => pass t 1 _ (G5_contOn h hw 0 t 1) fun n y => (G5_C y n t).trans (G5_C y 0 t).symm,
      fun t => pass t 4 _ ((a_contOn h t).mul (den_contOn h t)) fun n y => G5_u y n t⟩
  have hxn : ∀ {y : Path5}, y ∈ Box5 E b → ∀ t j, 0 ≤ xC E y t j := fun hy t j =>
    claims_nonneg h hy j t
  refine ⟨x, hcons, fun t τ hτ => ?_, fun t θ hθ => ?_⟩
  · refine ballot_limit (N := φ) hφ.tendsto_atTop E.rule h.quota (lim (co t 2))
      (x := fun n => xC E (w n) t) (fun n j => hxn (hbox _) t j) (hxn hx t)
      (fun j => lim (weightsC_contOn h hw t j)) (d := fun n j => dTC E (w n) t j)
      (d0 := dTC E x t) (fun j => lim (continuousOn_const.sub (xC_contOn h t j))) ?_
      (c := E.lam t * YC E x t) (mul_nonneg (h.lam_nonneg t) (Y_pos h hx t).le) hτ
      fun j => (payTC_sub E x t (x t 2) τ j).le
    filter_upwards [hev t] with n hn
    exact (hn 2).trans (G5_split _ _ _)
  · refine ballot_limit (N := φ) hφ.tendsto_atTop E.rule h.quota (lim (co t 3))
      (x := fun n => xC E (w n) t) (fun n j => hxn (hbox _) t j) (hxn hx t)
      (fun j => lim (weightsC_contOn h hw t j)) (d := fun n j => dIC E (w n) t j)
      (d0 := dIC E x t) (fun j => lim (dIC_contOn h t j)) ?_
      (c := topC E x t - baseC E x t) (sub_nonneg.mpr (base_le_top h hx t)) hθ
      fun j => payIC_le h hx (fun t => hcons.capacity (t + 1)) t hθ j
    filter_upwards [hev t] with n hn
    exact (hn 3).trans (G5_inv _ _ _)

end Exists

end CompleteLoopVoteCRRAExistence

#print axioms CompleteLoopVoteCRRAExistence.pbox_compact
#print axioms CompleteLoopVoteCRRAExistence.path_fixed_limit
#print axioms CompleteLoopVoteCRRAExistence.payTC_sub
#print axioms CompleteLoopVoteCRRAExistence.capNext_dem
#print axioms CompleteLoopVoteCRRAExistence.payIC_le
#print axioms CompleteLoopVoteCRRAExistence.co
#print axioms CompleteLoopVoteCRRAExistence.comp_pos5
#print axioms CompleteLoopVoteCRRAExistence.bseC_contOn
#print axioms CompleteLoopVoteCRRAExistence.demand_contOn
#print axioms CompleteLoopVoteCRRAExistence.YC_contOn
#print axioms CompleteLoopVoteCRRAExistence.rnC_contOn
#print axioms CompleteLoopVoteCRRAExistence.IC_contOn
#print axioms CompleteLoopVoteCRRAExistence.capC_contOn
#print axioms CompleteLoopVoteCRRAExistence.fC_contOn
#print axioms CompleteLoopVoteCRRAExistence.R_contOn
#print axioms CompleteLoopVoteCRRAExistence.a_contOn
#print axioms CompleteLoopVoteCRRAExistence.phi_contOn
#print axioms CompleteLoopVoteCRRAExistence.Mn_contOn
#print axioms CompleteLoopVoteCRRAExistence.BC_contOn
#print axioms CompleteLoopVoteCRRAExistence.xC_contOn
#print axioms CompleteLoopVoteCRRAExistence.dIC_contOn
#print axioms CompleteLoopVoteCRRAExistence.weightsC_contOn
#print axioms CompleteLoopVoteCRRAExistence.den_contOn
#print axioms CompleteLoopVoteCRRAExistence.G5_contOn
#print axioms CompleteLoopVoteCRRAExistence.box5_eq
#print axioms CompleteLoopVoteCRRAExistence.G5_mem
#print axioms CompleteLoopVoteCRRAExistence.Rlo_le_Rhi
#print axioms CompleteLoopVoteCRRAExistence.r_nonneg
#print axioms CompleteLoopVoteCRRAExistence.corners
#print axioms CompleteLoopVoteCRRAExistence.limit_path
#print axioms CompleteLoopVoteCRRAExistence.G5_split
#print axioms CompleteLoopVoteCRRAExistence.G5_inv
#print axioms CompleteLoopVoteCRRAExistence.G5_K
#print axioms CompleteLoopVoteCRRAExistence.G5_C
#print axioms CompleteLoopVoteCRRAExistence.G5_u
#print axioms CompleteLoopVoteCRRAExistence.vote_equilibrium_exists
