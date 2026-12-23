/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteHoursWitness

/-!
# The votes' capital range, derived for every small enough capacity floor

`CompleteLoopVoteCRRA` assumes a capital range (`top`, `bot`), a range of
returns (`ret_lo`, `ret_hi`) and bounds on discounted factors (`hk`, `hρ`,
`hr`). This file derives all of them from technology, patience and the levy
(`Prims`). The capacity floor has to be small: one level `cl0 > 0` works for
every floor at or below it.

**Why small floors.** Upkeep of the floor is the first call on the rent. As
capital falls the rent falls too, so one fixed floor cannot be paid at every
low level of capital. A lower floor lets the range reach lower. For a given
floor the least capital `m` is the level where the floor is one fixed part
of demand.

## The argument

- **Upper edge.** Goods alone: output per unit of capital vanishes and some
  capital wears out.
- **Returns from below.** Undepreciated capital alone returns `1 - δ`. With
  curvature above one the discounted factor is largest at the lowest return,
  so `β_j (1-δ)^(1-σ_j) < 1` bounds it at every return.
- **Lower edge.** Near zero capital output per unit of capital `y` is large.
  The least saved fraction falls like `y^(1/σ - 1)`, and resources per unit
  of capital rise like `y`. The product rises like `y^(1/σ)`, so households
  always carry forward more than `m`.

## Results

- `range_for_small_floors` (**PROVED**): there is `cl0 > 0` such that every
  floor in `(0, cl0]` has bounds that meet `CHyp`.
- `votes_from_primitives` (**PROVED**): for every such floor a vote
  equilibrium exists and the milestone chain closes at every date.
- `hours_votes_from_primitives` (**PROVED**): the same with chosen hours.
- `fixedL_edge`, `hours_edge` (**PROVED**): the core's production and
  production at chosen hours meet the conditions at small and large capital.
- `floors_witness` (**PROVED**, non-vacuity): the two-ballot economy for all
  small floors at once. Net wages at date 0 are `45` under votes by claims
  and `60` under one household one vote, at every one of these floors.
- `hours_floors_witness` (**PROVED**, non-vacuity): the same two ballots
  where households choose their hours, at every small floor.

## NEGATIVE

- `high_floor_NEGATIVE`: drop only "small". In the same economy, with dearer
  capacity and the floor at the starting capacity, every condition in
  `Prims` holds. No bounds meet `CHyp`, and no investment that the rent of
  date 0 can pay keeps the floor.

## Limits

- **Patience.** `β_j (1-δ)^(1-σ_j) < 1` with curvature above one. At
  depreciation `0.08` and curvature two it asks for patience below `0.92`.
  `CompleteLoopCapitalRange` needs only patience below one, but its economy
  has one output function for all dates, and here output moves with voted
  capacity. The case of higher patience is **OPEN** for the votes.
- One curvature, labour with the most patient, and starting claims of at
  least `ℓ_j (1 - alo (1 - r))` are still asked.
- `cl0` is proved to exist and is not computed.
-/

namespace CompleteLoopVoteRange

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  CompleteLoopCore CompleteLoopRationed CompleteLoopJoins CompleteLoopCRRADated
  CompleteLoopVoteEconomy CompleteLoopVoteHouseholds CompleteLoopVoteBallot
  CompleteLoopVoteMarket CompleteLoopVoteCRRA CompleteLoopVoteCRRAExistence
  CompleteLoopVoteCRRAChain CompleteLoopHours CompleteLoopVoteHours
open CompleteLoopSavingWorkers (lamI)
open CompleteLoopProduction hiding res

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## Conditions -/

/-- Production at small and at large capital: compute at demand costs its
share of output, output vanishes with capital, and output per unit of
capital is unbounded near zero and vanishes at large capital. -/
structure MktEdge (m : Mkt) : Prop where
  dem : ∀ {K}, 0 < K → m.γ * m.top K = m.uc * m.D K
  small : Tendsto m.top (𝓝[>] 0) (𝓝 0)
  steep : Tendsto (fun K => m.top K / K) (𝓝[>] 0) atTop
  flat : Tendsto (fun K => m.top K / K) atTop (𝓝 0)

/-- **Technology, patience, the levy and the ballot.** No capital range, no
return range, and nothing about the floor. The numbers `k`, `r` and `alo`
are bounds on primitives: discounting at the return `1 - δ`, the saved
fraction, and capital's share of income under any split. -/
structure Prims (E : CEcon I κ J) (lbar alo k r : ℝ) : Prop where
  reg : Regular E.P
  mreg : MktReg E.prod
  edge : MktEdge E.prod
  δ_pos : 0 < E.P.δ
  δ_lt_one : E.P.δ < 1
  σ_gt_one : ∀ j, 1 < E.σ j
  ℓ_nonneg : ∀ j, 0 ≤ E.ℓ j
  ℓ_sum : ∑ j, E.ℓ j = 1
  lam_nonneg : ∀ t, 0 ≤ E.lam t
  lam_le : ∀ t, E.lam t ≤ lbar
  dc_nonneg : 0 ≤ E.dc
  dc_lt_one : E.dc < 1
  bc_pos : 0 < E.bc
  tlo_nonneg : 0 ≤ E.tlo
  tlo_le : E.tlo ≤ E.thi
  thi_le_one : E.thi ≤ 1
  cap_ok : E.thi * lbar < E.prod.α
  wage_ok : (1 - E.tlo) * lbar < E.prod.ω
  alo_pos : 0 < alo
  alo_le_one : alo ≤ 1
  share_lo : ∀ t, alo * (E.prod.α + E.prod.ω - E.lam t) ≤ E.prod.α - E.thi * E.lam t
  k_lt_one : k < 1
  impatient : ∀ j, E.P.β j * (1 - E.P.δ) ^ (1 - E.σ j) ≤ k
  r_lt_one : r < 1
  saved : ∀ j, k ^ (1 / E.σ j) ≤ r
  one_curvature : ∀ i j, E.σ i = E.σ j
  patient_labour : ∀ j, 0 < E.ℓ j → ∀ i, E.P.β i ≤ E.P.β j
  start_claims : ∀ j, E.ℓ j * (1 - alo * (1 - r)) ≤ E.P.x0 j
  quota : 1 / 2 ≤ E.rule.quota

/-- The same economy with another capacity floor. -/
noncomputable def atFloor (E : CEcon I κ J) (cl : ℝ) : CEcon I κ J := { E with cl := cl }

/-! ## Technology with power branches -/

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem pow_small {A θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun K : ℝ => A * K ^ θ) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun K : ℝ => A * K ^ θ) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le))
  have h1 := h.tendsto
  simp only [Real.zero_rpow hθ.ne', mul_zero] at h1
  exact h1.mono_left nhdsWithin_le_nhds

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem pow_steep {A θ : ℝ} (hA : 0 < A) (hθ : θ < 1) :
    Tendsto (fun K : ℝ => A * K ^ θ / K) (𝓝[>] 0) atTop := by
  refine ((tendsto_rpow_neg_nhdsGT_zero (by linarith : θ - 1 < 0)).const_mul_atTop hA).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with K hK
  rw [Real.rpow_sub_one (ne_of_gt hK), mul_div_assoc]

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem pow_flat {A θ : ℝ} (hθ : θ < 1) :
    Tendsto (fun K : ℝ => A * K ^ θ / K) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - θ)).const_mul A
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  rw [neg_sub, Real.rpow_sub_one (ne_of_gt hK), mul_div_assoc]

omit [DecidableEq I] in
/-- The core's production, with labour fixed and compute rationed. -/
theorem fixedL_edge [DecidableEq J] {P : CanonicalPrimitives I κ J} (hP : Regular P)
    (hαγ : P.α + P.γ < 1) : MktEdge (fixedL P) := by
  have hR := fixedL_reg hP hαγ
  have hθ0 : 0 < theta P := div_pos hP.α_pos (by linarith [hP.γ_lt_one])
  have hθ1 : theta P < 1 := by
    unfold theta; rw [div_lt_one (by linarith [hP.γ_lt_one])]; linarith
  have e : ∀ {K : ℝ}, 0 < K → (fixedL P).top K = Atil P * K ^ theta P := fun hK => outY_power hP hK
  refine ⟨fun {K} hK => ?_, ?_, ?_, ?_⟩
  · have h1 := hR.at_demand hK
    have h2 := hR.D_pos hK
    rw [← h1, Real.rpow_sub_one h2.ne']
    show P.γ * (bse P K * computeAt P K ^ P.γ) = P.γ * (bse P K * (computeAt P K ^ P.γ
      / computeAt P K)) * computeAt P K
    have h2 : 0 < computeAt P K := h2
    field_simp
  · refine (pow_small (A := Atil P) hθ0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K hK using (e hK).symm
  · refine (pow_steep (Atil_pos hP) hθ1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K hK using by rw [e hK]
  · refine (pow_flat (A := Atil P) hθ1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK using by rw [e hK]

omit [DecidableEq I] in
/-- Production at chosen hours. -/
theorem hours_edge {G : HEcon I κ J} (H : HReg G) : MktEdge (hoursMkt G) := by
  have hR := hoursMkt_reg H
  have hq := qx_gt H
  have h1 := q1_pos H
  have hθ := theta_mem H
  have hr1 := r1_eq H
  have hs : 0 < s1 G := mul_pos (inv_pos.mpr (G0_pos H))
    (Real.rpow_pos_of_pos (mul_pos (G0_pos H) (D1_pos H.reg)) _)
  have hθ0 : 0 < theta G.P * (qx G / (qx G - r1 G.P)) := mul_pos hθ.1 (div_pos (by linarith) h1)
  have hθ1 : theta G.P * (qx G / (qx G - r1 G.P)) < 1 := by
    rw [mul_div_assoc', div_lt_one h1, hr1]
    nlinarith [mul_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hq)]
  refine ⟨fun {K} _ => ?_, pow_small hθ0, pow_steep hs hθ1, pow_flat hθ1⟩
  have hu := hR.uc_pos.ne'
  show _ = (hoursMkt G).uc * ((hoursMkt G).γ * (hoursMkt G).top K / (hoursMkt G).uc)
  field_simp

/-! ## The range -/

/-- A return times the root of its discounted factor. -/
theorem ret_root {σ β R : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hR : 0 < R) :
    R * (β * R ^ (1 - σ)) ^ (1 / σ) = (β * R) ^ (1 / σ) := by
  have h1 : R = (R ^ σ) ^ (1 / σ) := by
    rw [← Real.rpow_mul hR.le, mul_one_div_cancel hσ.ne', Real.rpow_one]
  have hs := Real.rpow_pos_of_pos hR σ
  have hs' := Real.rpow_pos_of_pos hR (1 - σ)
  calc R * (β * R ^ (1 - σ)) ^ (1 / σ)
      = (R ^ σ) ^ (1 / σ) * (β * R ^ (1 - σ)) ^ (1 / σ) := by rw [← h1]
    _ = (R ^ σ * (β * R ^ (1 - σ))) ^ (1 / σ) := (Real.mul_rpow hs.le (by positivity)).symm
    _ = (β * R) ^ (1 / σ) := by
        congr 1
        rw [show R ^ σ * (β * R ^ (1 - σ)) = β * (R ^ σ * R ^ (1 - σ)) by ring,
          ← Real.rpow_add hR, add_sub_cancel, Real.rpow_one]

/-- **One part of demand that the rent always keeps.** With capacity at the
part `q` of demand, the rent covers its running cost and its upkeep. -/
theorem part_exists {uc dc bc g : ℝ} (hu : 0 < uc) (hd0 : 0 ≤ dc) (hd : dc < 1) (hb : 0 < bc)
    (hg : g < 1) : ∃ q, 0 < q ∧ q ≤ 1 - dc ∧ (uc / (1 - dc) + bc * dc) * q ≤ uc * q ^ g := by
  have hd' : 0 < 1 - dc := by linarith
  have hc : 0 < uc / (1 - dc) + bc * dc := by
    have := div_pos hu hd'; have := mul_nonneg hb.le hd0; linarith
  have hx := div_pos hu hc
  have he : 0 < 1 / (1 - g) := one_div_pos.mpr (by linarith)
  refine ⟨min (1 - dc) ((uc / (uc / (1 - dc) + bc * dc)) ^ (1 / (1 - g))),
    lt_min hd' (Real.rpow_pos_of_pos hx _), min_le_left _ _, ?_⟩
  set q := min (1 - dc) ((uc / (uc / (1 - dc) + bc * dc)) ^ (1 / (1 - g))) with hq
  have hq0 : 0 < q := lt_min hd' (Real.rpow_pos_of_pos hx _)
  have h1 : q ^ (1 - g) ≤ uc / (uc / (1 - dc) + bc * dc) := by
    refine (Real.rpow_le_rpow hq0.le (min_le_right _ _) (by linarith)).trans ?_
    rw [← Real.rpow_mul hx.le, one_div_mul_cancel (by linarith : 1 - g ≠ 0), Real.rpow_one]
  have h2 : q = q ^ (1 - g) * q ^ g := by
    rw [← Real.rpow_add hq0, sub_add_cancel, Real.rpow_one]
  rw [le_div_iff₀ hc] at h1
  calc (uc / (1 - dc) + bc * dc) * q
      = q ^ (1 - g) * (uc / (1 - dc) + bc * dc) * q ^ g := by
        conv_lhs => rw [h2]
        ring
    _ ≤ uc * q ^ g := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hq0.le _)

/-- **The bounds exist for every small enough floor (PROVED).** Technology,
patience and the levy give one level `cl0 > 0`, and every floor in
`(0, cl0]` has a capital range, a return range and bounds on discounted
factors that meet the standing conditions of the votes. -/
theorem range_for_small_floors [Nonempty I] {E : CEcon I κ J} {lbar alo k r : ℝ}
    (p : Prims E lbar alo k r) :
    ∃ cl0, 0 < cl0 ∧ ∀ cl, 0 < cl → cl ≤ cl0 →
      ∃ b : Bds, b.alo = alo ∧ b.r = r ∧ b.Rlo = 1 - E.P.δ ∧ CHyp (atFloor E cl) b := by
  classical
  have hP := p.mreg
  have hγ := hP.γ_pos
  have hα := hP.α_pos
  have hu := hP.uc_pos
  have hg0 : 0 < E.prod.g := hγ.trans_le hP.γ_le_g
  have hδ : 0 < 1 - E.P.δ := by linarith [p.δ_lt_one]
  have hag : E.prod.α + E.prod.γ < 1 := αγ_lt_one hP
  have hl0 : 0 ≤ lbar := (p.lam_nonneg 0).trans (p.lam_le 0)
  have hA : 0 < E.prod.α + E.prod.ω - lbar := by
    nlinarith [p.cap_ok, p.wage_ok, mul_nonneg (sub_nonneg.mpr p.tlo_le) hl0]
  obtain ⟨j0⟩ := (inferInstance : Nonempty I)
  set σ := E.σ j0 with hσdef
  have hσ : 1 < σ := p.σ_gt_one j0
  have hσ0 : 0 < σ := by linarith
  -- the least patience
  obtain ⟨j1, -, hj1⟩ := Finset.exists_min_image Finset.univ E.P.β Finset.univ_nonempty
  set β := E.P.β j1 with hβdef
  have hβ : 0 < β := p.reg.β_pos j1
  have hk0 : 0 < k := (mul_pos hβ (Real.rpow_pos_of_pos hδ _)).trans_le (p.impatient j1)
  -- the part of demand that the rent keeps
  obtain ⟨q, hq0, hq1, hq2⟩ := part_exists hu p.dc_nonneg p.dc_lt_one p.bc_pos hP.g_lt_one
  have hqle : q ≤ 1 := by linarith [p.dc_nonneg]
  have hqg := Real.rpow_pos_of_pos hq0 E.prod.g
  have hr0 : 0 < r := (Real.rpow_pos_of_pos hk0 _).trans_le (p.saved j0)
  set ulo := alo * (1 - r) with hulo
  have hu0 : 0 < ulo := mul_pos p.alo_pos (by linarith [p.r_lt_one])
  set a := ulo * (E.prod.α + E.prod.ω - lbar) * q ^ E.prod.g with ha
  have ha0 : 0 < a := mul_pos (mul_pos hu0 hA) hqg
  -- near zero capital
  have hev : ∀ᶠ m in 𝓝[>] (0 : ℝ), m ≤ E.P.K0 ∧ 1 ≤ E.prod.top m / m ∧
      4 / a ≤ (β * (2 * (E.prod.top m / m))) ^ (1 / σ) := by
    have h1 : ∀ᶠ m in 𝓝[>] (0 : ℝ), m ≤ E.P.K0 :=
      (eventually_le_nhds p.reg.K0_pos).filter_mono nhdsWithin_le_nhds
    have h2 := ((tendsto_rpow_atTop (one_div_pos.mpr hσ0)).comp
      ((p.edge.steep.const_mul_atTop two_pos).const_mul_atTop hβ)).eventually_ge_atTop (4 / a)
    filter_upwards [h1, p.edge.steep.eventually_ge_atTop 1, h2] with m a1 a2 a3
      using ⟨a1, a2, a3⟩
  obtain ⟨m0, hm00, hm0⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  have hm00 : 0 < m0 := hm00
  -- the upper edge
  obtain ⟨M, hM0, hM1⟩ : ∃ M, E.P.K0 ≤ M ∧ E.prod.top M / M ≤ E.P.δ :=
    ((eventually_ge_atTop E.P.K0).and (p.edge.flat.eventually_le_const p.δ_pos)).exists
  have hMpos : 0 < M := p.reg.K0_pos.trans_le hM0
  have htopM : 0 ≤ E.prod.top M :=
    (hP.Y_pos (one_pos) hMpos).le.trans (hP.Y_le_top one_pos hMpos)
  have hM2 : E.prod.top M + (1 - E.P.δ) * M ≤ M := by
    rw [div_le_iff₀ hMpos] at hM1; linarith
  -- demand vanishes with capital
  have hDsmall : Tendsto E.prod.D (𝓝[>] 0) (𝓝 0) := by
    have h1 := p.edge.small.const_mul (E.prod.γ / E.prod.uc)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K hK
    rw [div_mul_eq_mul_div, p.edge.dem hK]; field_simp
  refine ⟨min (q * E.prod.D m0) (capTot E.P),
    lt_min (mul_pos hq0 (hP.D_pos hm00)) (capTot_pos p.reg), fun cl hcl hcle => ?_⟩
  -- the least capital: where the floor is the part `q` of demand
  obtain ⟨m, hm, hmD⟩ : ∃ m ∈ Set.Ioc 0 m0, q * E.prod.D m = cl := by
    have h1 : ∀ᶠ K in 𝓝[>] (0 : ℝ), E.prod.D K < cl / q ∧ K ∈ Set.Ioc 0 m0 :=
      (hDsmall.eventually_lt_const (div_pos hcl hq0)).and (Ioc_mem_nhdsGT hm00)
    obtain ⟨x, hx1, hx2⟩ := h1.exists
    have h2 : cl / q ∈ Set.Icc (E.prod.D x) (E.prod.D m0) :=
      ⟨hx1.le, by rw [div_le_iff₀ hq0]; linarith [hcle.trans (min_le_left _ _)]⟩
    obtain ⟨m, hm, hmD⟩ := intermediate_value_Icc hx2.2
      (hP.D_cont.mono fun u hu => hx2.1.trans_le hu.1) h2
    exact ⟨m, ⟨hx2.1.trans_le hm.1, hm.2⟩, by rw [hmD]; field_simp⟩
  have hmpos : 0 < m := hm.1
  obtain ⟨g1, g2, g3⟩ := hm0 hm
  set y := E.prod.top m / m with hy
  have hy0 : 0 < y := by linarith
  have hDm := hP.D_pos hmpos
  have hclD : cl ≤ E.prod.D m := by rw [← hmD]; exact mul_le_of_le_one_left hDm.le hqle
  -- output at the floor and the least capital
  have hbsD : E.prod.bs m * E.prod.D m ^ E.prod.g = E.prod.top m := by
    have h1 := hP.at_demand hmpos
    have h2 := p.edge.dem hmpos
    rw [Real.rpow_sub_one hDm.ne'] at h1
    have h3 : E.prod.γ * (E.prod.bs m * E.prod.D m ^ E.prod.g) = E.prod.uc * E.prod.D m := by
      rw [← h1]; field_simp
    exact mul_left_cancel₀ hγ.ne' (h3.trans h2.symm)
  have hbscl : E.prod.bs m * cl ^ E.prod.g = q ^ E.prod.g * E.prod.top m := by
    rw [← hmD, Real.mul_rpow hq0.le hDm.le, ← hbsD]; ring
  have hYm : E.prod.Y cl m = q ^ E.prod.g * E.prod.top m := by
    rw [hP.Y_binding hcl hmpos hclD, hbscl]
  have htm : E.prod.top m = y * m := by rw [hy]; field_simp
  -- the least discounted factor
  set Rhi := 2 * y with hRhi
  have hRhi0 : 0 < Rhi := by linarith
  set ρ := (β * Rhi ^ (1 - σ)) ^ (1 / σ) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (mul_pos hβ (Real.rpow_pos_of_pos hRhi0 _)) _
  have hanti : ∀ {R R' : ℝ}, 0 < R → R ≤ R' → R' ^ (1 - σ) ≤ R ^ (1 - σ) := fun hR h =>
    Real.rpow_le_rpow_of_nonpos hR h (by linarith)
  have hρ1 : ρ ≤ 1 := by
    have h1 : β * Rhi ^ (1 - σ) ≤ k := by
      refine le_trans (mul_le_mul_of_nonneg_left (hanti hδ (by linarith [p.δ_pos])) hβ.le) ?_
      have := p.impatient j1
      rwa [p.one_curvature j1 j0] at this
    refine (Real.rpow_le_rpow (by positivity) h1 (one_div_pos.mpr hσ0).le).trans ?_
    exact (p.saved j0).trans p.r_lt_one.le
  have hρy : 2 / a ≤ ρ * y := by
    have h1 := ret_root hσ0 hβ hRhi0
    have h2 : Rhi * ρ = (β * (2 * y)) ^ (1 / σ) := h1
    have h3 : 4 / a ≤ 2 * (ρ * y) := by
      rw [show 2 * (ρ * y) = Rhi * ρ by rw [hRhi]; ring, h2]; exact g3
    have h4 : 4 / a = 2 * (2 / a) := by ring
    linarith
  have hbot : m ≤ ρ / (1 + ρ) * ulo * ((E.prod.α + E.prod.ω - lbar) * (q ^ E.prod.g * E.prod.top m))
      := by
    rw [htm, show ρ / (1 + ρ) * ulo * ((E.prod.α + E.prod.ω - lbar) * (q ^ E.prod.g * (y * m)))
      = ρ * y * a / (1 + ρ) * m by rw [ha]; ring]
    refine le_mul_of_one_le_left hmpos.le ?_
    rw [one_le_div (by linarith)]
    have := (div_le_iff₀ ha0).mp hρy
    linarith
  refine ⟨⟨m, M, max (capTot E.P) (E.prod.D M), 1 - E.P.δ, Rhi, k, ρ, r, alo⟩, rfl, rfl, rfl, ?_⟩
  have hlt : ∀ t, E.lam t ≤ lbar := p.lam_le
  exact
    { reg := p.reg
      mreg := hP
      σ_pos := fun j => zero_lt_one.trans (p.σ_gt_one j)
      σ_ne_one := fun j => (p.σ_gt_one j).ne'
      ℓ_nonneg := p.ℓ_nonneg
      ℓ_sum := p.ℓ_sum
      lam_nonneg := p.lam_nonneg
      dc_nonneg := p.dc_nonneg
      dc_lt_one := p.dc_lt_one
      bc_pos := p.bc_pos
      tlo_nonneg := p.tlo_nonneg
      tlo_le := p.tlo_le
      thi_le_one := p.thi_le_one
      cap_ok := fun t => (mul_le_mul_of_nonneg_left (hlt t)
        (p.tlo_nonneg.trans p.tlo_le)).trans_lt p.cap_ok
      wage_ok := fun t => (mul_le_mul_of_nonneg_left (hlt t)
        (show 0 ≤ 1 - E.tlo by linarith [p.tlo_le, p.thi_le_one])).trans_lt p.wage_ok
      alo_pos := p.alo_pos
      alo_le_one := p.alo_le_one
      share_lo := p.share_lo
      m_pos := hmpos
      m_le := g1
      le_M := hM0
      top := by
        have h1 : 0 ≤ E.prod.top M + (1 - E.P.δ) * M := by positivity
        exact (mul_le_of_le_one_left h1 p.r_lt_one.le).trans hM2
      bot := fun t => by
        refine hbot.trans ?_
        show _ ≤ ρ / (1 + ρ) * ulo * ((E.prod.α + E.prod.ω - E.lam t) * E.prod.Y cl m
          + (1 - E.P.δ) * m)
        rw [hYm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : 0 ≤ q ^ E.prod.g * E.prod.top m := by rw [htm]; positivity
        have h2 := mul_le_mul_of_nonneg_right
          (show E.prod.α + E.prod.ω - lbar ≤ E.prod.α + E.prod.ω - E.lam t by linarith [hlt t]) h1
        have h3 := mul_pos hδ hmpos
        linarith
      cl_pos := hcl
      cl_le := hcle.trans (min_le_right _ _)
      le_ch := le_max_left _ _
      demand_ch := le_max_right _ _
      cl_demand := by
        show cl ≤ (1 - E.dc) * E.prod.D m
        rw [← hmD]; exact mul_le_mul_of_nonneg_right hq1 hDm.le
      floor_rent := by
        show (E.prod.uc / (1 - E.dc) + E.bc * E.dc) * cl ≤ E.prod.γ * (E.prod.bs m * cl ^ E.prod.g)
        rw [hbscl]
        have h1 := mul_le_mul_of_nonneg_right hq2 hDm.le
        have h2 := p.edge.dem hmpos
        calc (E.prod.uc / (1 - E.dc) + E.bc * E.dc) * cl
            = (E.prod.uc / (1 - E.dc) + E.bc * E.dc) * q * E.prod.D m := by rw [← hmD]; ring
          _ ≤ E.prod.uc * q ^ E.prod.g * E.prod.D m := h1
          _ = q ^ E.prod.g * (E.prod.uc * E.prod.D m) := by ring
          _ = _ := by rw [← h2]; ring
      Rlo_pos := hδ
      ret_lo := fun t => by
        show 1 - E.P.δ ≤ (E.prod.α - E.thi * E.lam t) * (E.prod.Y cl M / M) + (1 - E.P.δ)
        have h1 : 0 < E.prod.α - E.thi * E.lam t := by
          have := mul_le_mul_of_nonneg_left (hlt t) (p.tlo_nonneg.trans p.tlo_le)
          linarith [p.cap_ok]
        have := mul_pos h1 (div_pos (hP.Y_pos hcl hMpos) hMpos)
        linarith
      ret_hi := by
        show (E.prod.α + E.prod.γ) * y + (1 - E.P.δ) ≤ 2 * y
        have := mul_le_mul_of_nonneg_right hag.le hy0.le
        linarith [p.δ_pos]
      k_lt_one := p.k_lt_one
      hk := fun j R h1 _ => by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (p.reg.β_pos j).le) (p.impatient j)
        exact Real.rpow_le_rpow_of_nonpos hδ h1
          (show 1 - E.σ j ≤ 0 by linarith [p.σ_gt_one j])
      ρlo_pos := hρ0
      hρ := fun j R h1 h2 => by
        show ρ ≤ (E.P.β j * R ^ (1 - E.σ j)) ^ (1 / E.σ j)
        rw [p.one_curvature j j0]
        have hR : 0 < R := hδ.trans_le h1
        refine Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr hσ0).le
        exact mul_le_mul (hj1 j (Finset.mem_univ j)) (hanti hR h2) (by positivity)
          (p.reg.β_pos j).le
      r_lt_one := p.r_lt_one
      hr := p.saved
      one_curvature := p.one_curvature
      patient_labour := p.patient_labour
      start_claims := p.start_claims
      quota := p.quota }

/-- **Votes from technology, patience and the levy (PROVED).** For every
small enough capacity floor a vote equilibrium exists and the milestone
chain closes at every date. No capital range, no return range and no bound
on discounted returns are assumed. -/
theorem votes_from_primitives [Nonempty I] {E : CEcon I κ J} {lbar alo k r : ℝ}
    (p : Prims E lbar alo k r) (hw : ∀ j, Continuous fun y => E.rule.weights y j) {u : ℝ}
    {x0 : InstitutionalState} {d : ℕ → Disturbance} (hlam : E.lam = lamI u x0 d)
    (hx0 : InstitutionalViability x0) :
    ∃ cl0, 0 < cl0 ∧ ∀ cl, 0 < cl → cl ≤ cl0 → ∃ b x, CHyp (atFloor E cl) b ∧
      IsVoteEq5 (atFloor E cl) b x ∧ ∀ t, VoteChain5 (atFloor E cl) u x0 d x t := by
  obtain ⟨cl0, h0, h⟩ := range_for_small_floors p
  refine ⟨cl0, h0, fun cl h1 h2 => ?_⟩
  obtain ⟨b, -, -, -, hb⟩ := h cl h1 h2
  obtain ⟨x, hx⟩ := vote_chain5_exists hb hw hlam hx0
  exact ⟨b, x, hb, hx⟩

/-- **The same with chosen hours (PROVED).** The labour market clears at
every date, and no plan of consumption, hours and claims does better. -/
theorem hours_votes_from_primitives [DecidableEq J] [Nonempty I] {G : HEcon I κ J} (H : HReg G)
    {rl : VotingRulesOnMenu.VotingRule I} {dc bc tlo thi c lbar alo k r : ℝ}
    (p : Prims (hoursEcon G rl dc bc tlo thi c) lbar alo k r)
    (hw : ∀ j, Continuous fun y => rl.weights y j) {u : ℝ}
    {x0 : InstitutionalState} {d : ℕ → Disturbance} (hlam : G.lam = lamI u x0 d)
    (hx0 : InstitutionalViability x0) :
    ∃ cl0, 0 < cl0 ∧ ∀ cl, 0 < cl → cl ≤ cl0 → ∃ b x,
      IsVoteEq5 (hoursEcon G rl dc bc tlo thi cl) b x ∧
      (∀ t, VoteChain5 (hoursEcon G rl dc bc tlo thi cl) u x0 d x t ∧
        HoursDate G (hoursEcon G rl dc bc tlo thi cl) x t) ∧
      HoursPlans G (hoursEcon G rl dc bc tlo thi cl) x := by
  obtain ⟨cl0, h0, h⟩ := range_for_small_floors p
  refine ⟨cl0, h0, fun cl h1 h2 => ?_⟩
  obtain ⟨b, -, -, -, hb⟩ := h cl h1 h2
  obtain ⟨x, hx⟩ := hours_votes_exist H (cl := cl) hb hw hlam hx0
  exact ⟨b, x, hx⟩

/-! ## Witness -/

section Witness

open CompleteLoopVoteCRRAWitness

/-- The two-ballot economy with half of the votes or more needed, at any
cost `bc` of capacity. -/
theorem cE_prims {rl : VotingRulesOnMenu.VotingRule (Fin 3)} (hq : 1 / 2 ≤ rl.quota) {bc : ℝ}
    (hbc : 0 < bc) : Prims { cE rl with bc := bc } (1 / 16) (7 / 11) (1 / 64) (1 / 8) where
  reg := vP_regular
  mreg := fixedL_reg vP_regular (by norm_num [vP])
  edge := fixedL_edge vP_regular (by norm_num [vP])
  δ_pos := by norm_num [cE, vP]
  δ_lt_one := by norm_num [cE, vP]
  σ_gt_one := fun _ => by norm_num [cE]
  ℓ_nonneg := (cE_base rl).ℓ_nonneg
  ℓ_sum := (cE_base rl).ℓ_sum
  lam_nonneg := (cE_base rl).lam_nonneg
  lam_le := fun t => (vLam_eq t).le
  dc_nonneg := by norm_num [cE]
  dc_lt_one := by norm_num [cE]
  bc_pos := hbc
  tlo_nonneg := le_rfl
  tlo_le := by norm_num [cE]
  thi_le_one := le_rfl
  cap_ok := by show (1 : ℝ) * (1 / 16) < 1 / 2; norm_num
  wage_ok := by show (1 - 0 : ℝ) * (1 / 16) < 1 - 1 / 2 - 1 / 4; norm_num
  alo_pos := by norm_num
  alo_le_one := by norm_num
  share_lo := (cE_base rl).share_lo
  k_lt_one := by norm_num
  impatient := fun j => by
    show 1 / 128 * (1 - 1 / 2 : ℝ) ^ (1 - 2 : ℝ) ≤ 1 / 64
    rw [neg_one_pow]; norm_num
  r_lt_one := by norm_num
  saved := fun j => by
    show (1 / 64 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / 8
    rw [m_half]
  one_curvature := fun _ _ => rfl
  patient_labour := fun _ _ _ => le_rfl
  start_claims := fun j => by fin_cases j <;> norm_num [cE, vP]
  quota := hq

/-- Date 0 at any floor and any bounds, when votes go by claims. -/
theorem claim_floor {cl : ℝ} {b : Bds} (h : CHyp (atFloor claimE cl) b) {x : Path5}
    (hz : IsVoteEq5 (atFloor claimE cl) b x) : x 0 2 = 0 ∧ wgC (atFloor claimE cl) x 0 = 45 := by
  have hc := hz.toConsistent5
  have hx0 : xC (atFloor claimE cl) x 0 0 = 5 / 9 := xC_zero h hc 0
  have hl0 : (atFloor claimE cl).ℓ 0 = 0 := rfl
  have hlam : (atFloor claimE cl).lam 0 = 1 / 16 := vLam_eq 0
  have hd : VotingPower.Decisive ((atFloor claimE cl).rule.weights (xC (atFloor claimE cl) x 0))
      (atFloor claimE cl).rule.quota {0} := by
    have h1 : ∑ k, xC (atFloor claimE cl) x 0 k = 1 := xC_sum h hc 0
    unfold VotingPower.Decisive VotingPower.weight
    show 1 / 2 * ∑ k, xC (atFloor claimE cl) x 0 k < ∑ k ∈ {0}, xC (atFloor claimE cl) x 0 k
    rw [h1, sum_singleton, hx0]; norm_num
  have t0 : x 0 2 = 0 := split_bottom5 h hz 0 (by rw [hlam]; norm_num) hd fun j hj => by
    rw [mem_singleton.mp hj, hl0, hx0]; norm_num
  have hY : YC (atFloor claimE cl) x 0 = 240 := by
    show outC vP (x 0 1) (x 0 0) = 240
    rw [show x 0 0 = 1 from hc.capital 0, show x 0 1 = (15 / 16) ^ 4 from (hc.capacity 0).trans vP_cap]
    show min (outY vP 1) (bse vP 1 * ((15 / 16 : ℝ) ^ 4) ^ (1 / 4 : ℝ)) = 240
    rw [vP_out one_pos, vP_bse, Real.one_rpow, Real.one_rpow, quarter _ (by norm_num)]
    norm_num
  refine ⟨t0, ?_⟩
  show (1 - 1 / 2 - 1 / 4 - (1 - x 0 2) * vLam 0) * YC (atFloor claimE cl) x 0 = 45
  rw [hY, t0, vLam_eq]; norm_num

/-- Date 0 at any floor and any bounds, with one household one vote. -/
theorem head_floor {cl : ℝ} {b : Bds} (h : CHyp (atFloor headcE cl) b) {x : Path5}
    (hz : IsVoteEq5 (atFloor headcE cl) b x) : x 0 2 = 1 ∧ wgC (atFloor headcE cl) x 0 = 60 := by
  have hc := hz.toConsistent5
  have hlam : (atFloor headcE cl).lam 0 = 1 / 16 := vLam_eq 0
  have hd : VotingPower.Decisive ((atFloor headcE cl).rule.weights (xC (atFloor headcE cl) x 0))
      (atFloor headcE cl).rule.quota {1, 2} := by
    unfold VotingPower.Decisive VotingPower.weight
    show (1 / 2 : ℝ) * ∑ _k : Fin 3, (1 : ℝ) < ∑ _k ∈ ({1, 2} : Finset (Fin 3)), (1 : ℝ)
    rw [sum_const, sum_const, card_univ, Fintype.card_fin,
      show ({1, 2} : Finset (Fin 3)).card = 2 by decide]
    norm_num
  have t0 : x 0 2 = 1 := split_top5 h hz 0 (by rw [hlam]; norm_num) hd fun j hj => by
    rw [show xC (atFloor headcE cl) x 0 j = vP.x0 j from xC_zero h hc j]
    show vP.x0 j < (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) j
    fin_cases j
    · exact absurd hj (by decide)
    · norm_num [vP]
    · norm_num [vP]
  have hY : YC (atFloor headcE cl) x 0 = 240 := by
    show outC vP (x 0 1) (x 0 0) = 240
    rw [show x 0 0 = 1 from hc.capital 0, show x 0 1 = (15 / 16) ^ 4 from (hc.capacity 0).trans vP_cap]
    show min (outY vP 1) (bse vP 1 * ((15 / 16 : ℝ) ^ 4) ^ (1 / 4 : ℝ)) = 240
    rw [vP_out one_pos, vP_bse, Real.one_rpow, Real.one_rpow, quarter _ (by norm_num)]
    norm_num
  refine ⟨t0, ?_⟩
  show (1 - 1 / 2 - 1 / 4 - (1 - x 0 2) * vLam 0) * YC (atFloor headcE cl) x 0 = 60
  rw [hY, t0, vLam_eq]; norm_num

/-- **The two ballots at every small floor (PROVED, non-vacuity).** There is
one level of the floor such that, at every floor at or below it, an
equilibrium exists under each ballot with the milestone chain at every
date. At any of these floors and for any bounds that meet the conditions,
every equilibrium has net wages of `45` at date 0 under votes by claims, and
of `60` with one household one vote. -/
theorem floors_witness : ∃ cl0, 0 < cl0 ∧ ∀ cl, 0 < cl → cl ≤ cl0 →
    ((∃ b x, CHyp (atFloor claimE cl) b ∧ IsVoteEq5 (atFloor claimE cl) b x ∧
        ∀ t, VoteChain5 (atFloor claimE cl) (1 / 6400) canonicalInstitutionalState quiet x t) ∧
      ∀ b x, CHyp (atFloor claimE cl) b → IsVoteEq5 (atFloor claimE cl) b x →
        x 0 2 = 0 ∧ wgC (atFloor claimE cl) x 0 = 45) ∧
    ((∃ b x, CHyp (atFloor headcE cl) b ∧ IsVoteEq5 (atFloor headcE cl) b x ∧
        ∀ t, VoteChain5 (atFloor headcE cl) (1 / 6400) canonicalInstitutionalState quiet x t) ∧
      ∀ b x, CHyp (atFloor headcE cl) b → IsVoteEq5 (atFloor headcE cl) b x →
        x 0 2 = 1 ∧ wgC (atFloor headcE cl) x 0 = 60) := by
  have hq1 : (1 : ℝ) / 2 ≤ (VotingRulesOnMenu.majorityRule (I := Fin 3)).quota := le_rfl
  have hq2 : (1 : ℝ) / 2 ≤ (CompleteLoopVoteWitness.headRule (Fin 3)).quota := le_rfl
  obtain ⟨c1, h1, k1⟩ := votes_from_primitives (E := claimE)
    (cE_prims hq1 (by norm_num : (0 : ℝ) < 1 / 500)) (fun j => continuous_apply j)
    (u := 1 / 6400) (d := quiet) rfl canonical_institutional_viability
  obtain ⟨c2, h2, k2⟩ := votes_from_primitives (E := headcE)
    (cE_prims hq2 (by norm_num : (0 : ℝ) < 1 / 500)) (fun _ => continuous_const)
    (u := 1 / 6400) (d := quiet) rfl canonical_institutional_viability
  exact ⟨min c1 c2, lt_min h1 h2, fun cl a1 a2 =>
    ⟨⟨k1 cl a1 (a2.trans (min_le_left _ _)), fun _ _ h hz => claim_floor h hz⟩,
      ⟨k2 cl a1 (a2.trans (min_le_right _ _)), fun _ _ h hz => head_floor h hz⟩⟩⟩

/-- The two-ballot economy with capacity at the cost `60` a unit, and the
floor at the starting capacity. -/
noncomputable def highFloor : CEcon (Fin 3) (Fin 1) (Fin 1) :=
  atFloor { claimE with bc := 60 } (capTot vP)

/-- **NEGATIVE: drop only "small".** The conditions on technology, patience
and the levy all hold with the floor at the starting capacity. Upkeep of
that floor costs more than the rent of date 0, so no investment that this
rent can pay keeps capacity at the floor, and no bounds meet `CHyp`. -/
theorem high_floor_NEGATIVE :
    Prims highFloor (1 / 16) (7 / 11) (1 / 64) (1 / 8) ∧
      (∀ i, i ≤ highFloor.prod.rn (capTot highFloor.P) highFloor.P.K0 →
        (1 - highFloor.dc) * capTot highFloor.P + i / highFloor.bc < highFloor.cl) ∧
      ¬ ∃ b, CHyp highFloor b := by
  have hq1 : (1 : ℝ) / 2 ≤ (VotingRulesOnMenu.majorityRule (I := Fin 3)).quota := le_rfl
  have hp := cE_prims hq1 (by norm_num : (0 : ℝ) < 60)
  refine ⟨{ hp with }, fun i hi => ?_, ?_⟩
  · have hrn : highFloor.prod.rn (capTot highFloor.P) highFloor.P.K0
        = 60 - 64 * (15 / 16) ^ 4 := by
      have hY : outC vP ((15 / 16) ^ 4) 1 = 240 := by
        show min (outY vP 1) (bse vP 1 * ((15 / 16 : ℝ) ^ 4) ^ (1 / 4 : ℝ)) = 240
        rw [vP_out one_pos, vP_bse, Real.one_rpow, Real.one_rpow, quarter _ (by norm_num)]
        norm_num
      show rentC vP (capTot vP) 1 = _
      rw [vP_cap]
      unfold rentC
      rw [hY]
      show (1 / 4 : ℝ) * 240 - uc vP * min (computeAt vP 1) ((15 / 16) ^ 4) = _
      rw [vP_uc, vP_compute one_pos, Real.one_rpow, min_eq_right (by norm_num)]
      norm_num
    rw [hrn] at hi
    show (1 - 1 / 4) * capTot vP + i / 60 < capTot vP
    rw [vP_cap]
    norm_num at hi ⊢
    linarith
  · rintro ⟨b, h⟩
    have h1 := h.cl_demand
    have h2 : highFloor.prod.D b.m ≤ highFloor.prod.D 1 := h.mreg.D_mono h.m_pos h.m_le
    have h3 : highFloor.prod.D 1 = 1 := by
      show computeAt vP 1 = 1
      rw [vP_compute one_pos, Real.one_rpow]
    have h4 : highFloor.cl = (15 / 16) ^ 4 := vP_cap
    have h5 : (1 - highFloor.dc) = 3 / 4 := by norm_num [highFloor, atFloor, cE]
    rw [h4, h5] at h1
    rw [h3] at h2
    norm_num at h1
    linarith

end Witness

section HoursWitness

open CompleteLoopVoteHoursWitness
open CompleteLoopVoteCRRAWitness (quiet neg_one_pow m_half)

theorem hE_prims {rl : VotingRulesOnMenu.VotingRule (Fin 3)} (hq : 1 / 2 ≤ rl.quota) :
    Prims (hE rl) (1 / 40) (7 / 11) (1 / 64) (1 / 8) where
  reg := hP_regular
  mreg := hoursMkt_reg hG_reg
  edge := hours_edge hG_reg
  δ_pos := by norm_num [hoursEcon, hG, hP, CompleteLoopVoteCRRAWitness.vP]
  δ_lt_one := by norm_num [hoursEcon, hG, hP, CompleteLoopVoteCRRAWitness.vP]
  σ_gt_one := fun _ => by norm_num [hoursEcon, hG]
  ℓ_nonneg := (hE_base rl).ℓ_nonneg
  ℓ_sum := (hE_base rl).ℓ_sum
  lam_nonneg := (hE_base rl).lam_nonneg
  lam_le := fun t => (hLam_eq t).le
  dc_nonneg := (hE_base rl).dc_nonneg
  dc_lt_one := (hE_base rl).dc_lt_one
  bc_pos := (hE_base rl).bc_pos
  tlo_nonneg := le_rfl
  tlo_le := (hE_base rl).tlo_le
  thi_le_one := le_rfl
  cap_ok := by show (1 : ℝ) * (1 / 40) < 2 / 5; norm_num
  wage_ok := by show (1 - 0 : ℝ) * (1 / 40) < (hoursMkt hG).ω; rw [mω]; norm_num
  alo_pos := by norm_num
  alo_le_one := by norm_num
  share_lo := (hE_base rl).share_lo
  k_lt_one := by norm_num
  impatient := fun j => by
    show 1 / 128 * (1 - 1 / 2 : ℝ) ^ (1 - 2 : ℝ) ≤ 1 / 64
    rw [neg_one_pow]; norm_num
  r_lt_one := by norm_num
  saved := fun j => by
    show (1 / 64 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / 8
    rw [m_half]
  one_curvature := fun _ _ => rfl
  patient_labour := fun _ _ _ => le_rfl
  start_claims := fun j => by
    show ell hG j * (1 - 7 / 11 * (1 - 1 / 8)) ≤ hP.x0 j
    rw [hG_ell]; fin_cases j <;> norm_num [hP, CompleteLoopVoteCRRAWitness.vP]
  quota := hq

/-- **Both ballots with chosen hours at every small floor (PROVED,
non-vacuity).** -/
theorem hours_floors_witness : ∃ cl0, 0 < cl0 ∧ ∀ cl, 0 < cl → cl ≤ cl0 →
    ∀ rl ∈ ({VotingRulesOnMenu.majorityRule, CompleteLoopVoteWitness.headRule (Fin 3)} :
      Set (VotingRulesOnMenu.VotingRule (Fin 3))),
      ∃ b x, IsVoteEq5 (hoursEcon hG rl (1 / 3) (1 / 500) 0 1 cl) b x ∧
        (∀ t, VoteChain5 (hoursEcon hG rl (1 / 3) (1 / 500) 0 1 cl) (1 / 16000)
          canonicalInstitutionalState quiet x t ∧
          HoursDate hG (hoursEcon hG rl (1 / 3) (1 / 500) 0 1 cl) x t) ∧
        HoursPlans hG (hoursEcon hG rl (1 / 3) (1 / 500) 0 1 cl) x := by
  obtain ⟨c1, h1, k1⟩ := hours_votes_from_primitives hG_reg
    (hE_prims (rl := VotingRulesOnMenu.majorityRule) le_rfl) (fun j => continuous_apply j)
    (u := 1 / 16000) (d := quiet) rfl canonical_institutional_viability
  obtain ⟨c2, h2, k2⟩ := hours_votes_from_primitives hG_reg
    (hE_prims (rl := CompleteLoopVoteWitness.headRule (Fin 3)) le_rfl) (fun _ => continuous_const)
    (u := 1 / 16000) (d := quiet) rfl canonical_institutional_viability
  refine ⟨min c1 c2, lt_min h1 h2, fun cl a1 a2 rl hrl => ?_⟩
  rcases hrl with rfl | hrl
  · exact k1 cl a1 (a2.trans (min_le_left _ _))
  · rw [Set.mem_singleton_iff.mp hrl]; exact k2 cl a1 (a2.trans (min_le_right _ _))

end HoursWitness

end CompleteLoopVoteRange

#print axioms CompleteLoopVoteRange.pow_small
#print axioms CompleteLoopVoteRange.pow_steep
#print axioms CompleteLoopVoteRange.pow_flat
#print axioms CompleteLoopVoteRange.fixedL_edge
#print axioms CompleteLoopVoteRange.hours_edge
#print axioms CompleteLoopVoteRange.ret_root
#print axioms CompleteLoopVoteRange.part_exists
#print axioms CompleteLoopVoteRange.range_for_small_floors
#print axioms CompleteLoopVoteRange.votes_from_primitives
#print axioms CompleteLoopVoteRange.hours_votes_from_primitives
#print axioms CompleteLoopVoteRange.cE_prims
#print axioms CompleteLoopVoteRange.claim_floor
#print axioms CompleteLoopVoteRange.head_floor
#print axioms CompleteLoopVoteRange.floors_witness
#print axioms CompleteLoopVoteRange.high_floor_NEGATIVE
#print axioms CompleteLoopVoteRange.hE_prims
#print axioms CompleteLoopVoteRange.hours_floors_witness
