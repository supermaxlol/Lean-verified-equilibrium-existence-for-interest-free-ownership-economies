/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeChain
import CompleteLoopVoteHours
import CompleteLoopRepairEquilibrium
import CompleteLoopNodeRange

/-!
# The capital range with votes, and votes on every finite tree

`CompleteLoopVoteTree` proves a vote equilibrium with one input, `RangeIn`:
capital stays in a band. This file proves that input. The votes are one
family in the sense of `CompleteLoopNodeRange`. Whatever the ballots choose,
claims keep at least the share `α - thi lbar` of output, labour keeps at least
`ω - (1 - tlo) lbar`, and output is at least a fixed part of full output,
because capacity has a floor.

## Results

- `least_output` (**PROVED**): with capacity at least the part `q` of the demand
  at capital `s m`, output is at least the part `(q s)^g` of full output at any
  capital up to `m`. That part does not depend on `m`, so `m` can be chosen
  after it.
- `votes_range` (**PROVED**): `RangeIn`, for every rule and quota, every levy up
  to `lbar`, and every finite tree with at most `k` closures in a row.
- `votes_from_every_start` (**PROVED**): the same from every start of capital and
  capacity inside one band, when financing is open there. The band does not
  depend on the start.
- `votes_on_every_tree` (**PROVED**): vote equilibria on every finite tree from
  `VoteBase`, which mentions no tree and no range. One floor of capital, one
  top and one floor of capacity serve all of them. `votes_on_every_ballot`: they also
  serve every ballot on the split inside the economy's own.
- `votes_chain_from_primitives` (**PROVED**): the milestone chain with votes at
  every node of every finite tree of shocks, for every law and every levy rule
  that costs at most `lbar` of output. The floors depend on the bound `k` on
  failed repairs in a row and not on the length of the tree.
- `fixedL_top`, `hoursMkt_top`, `hours_work` (**PROVED**): production with fixed
  hours and with chosen hours meet the conditions. With chosen hours the
  output not paid out is the sum of the households' costs of work.

The witnesses are in `CompleteLoopVoteTreeWitness` and
`CompleteLoopVoteTreeHours`. The NEGATIVE for the least output is
`CompleteLoopNodeRange.least_output_needed_NEGATIVE`.

## Limits

- The tree is finite.
- The condition on closures is on their number in a row. A levy that reacts to a
  failure gives one at most (`CompleteLoopVoteTreeWitness.raise_row`). On a tree
  of a given length the length itself is a bound (`row_le_rank`).
- `cap_ok` and `wage_ok` ask that capital and labour keep something when the
  largest levy falls on them as far as the ballot allows.
- The floor of capacity comes first in the use of the rent. It is a rule of the
  economy and is not voted.
- The levy counts as used up, as in `CompleteLoopVoteTreeChain`.
-/

namespace CompleteLoopVoteTreeRange

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopJoins
  CompleteLoopRationed CompleteLoopOneChain CompleteLoopCapitalRange CompleteLoopTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopTreeRange CompleteLoopNodeRange CrraGeneralSigma

universe w

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## Production with enough capacity -/

/-- **What the range asks of full output `top`**: it is reached when capacity
meets demand, it is unbounded per unit of capital near zero capital, and it
vanishes per unit at large capital. -/
structure TopReg (μ : Mkt) : Prop where
  full : ∀ {K}, 0 < K → μ.top K ≤ μ.Y (μ.D K) K
  zero : Tendsto (fun K => μ.top K / K) (𝓝[>] 0) atTop
  inf : Tendsto (fun K => μ.top K / K) atTop (𝓝 0)

section Tech

variable {μ : Mkt} (H : MktReg μ) (T : TopReg μ)
include H T

theorem top_eq {K : ℝ} (hK : 0 < K) : μ.top K = μ.bs K * μ.D K ^ μ.g := by
  have h1 := H.Y_binding (H.D_pos hK) hK le_rfl
  exact le_antisymm (h1 ▸ T.full hK) (h1 ▸ H.Y_le_top (H.D_pos hK) hK)

omit T in
theorem top_pos' {K : ℝ} (hK : 0 < K) : 0 < μ.top K :=
  (H.Y_pos (H.D_pos hK) hK).trans_le (H.Y_le_top (H.D_pos hK) hK)

theorem top_cont : ContinuousOn μ.top (Set.Ioi 0) :=
  (H.bs_cont.mul (H.D_cont.rpow_const fun _ hK => Or.inl (H.D_pos hK).ne')).congr
    fun _ hK => top_eq H T hK

/-- Demand for compute is a fixed multiple of full output. -/
theorem demand_top {K : ℝ} (hK : 0 < K) : μ.uc * μ.D K = μ.γ * μ.top K := by
  have hD := H.D_pos hK
  rw [top_eq H T hK, ← H.at_demand hK, Real.rpow_sub_one hD.ne']
  field_simp

/-- Demand falls no faster than capital. -/
theorem demand_scale {K s : ℝ} (hK : 0 < K) (hs : 0 < s) (hs1 : s ≤ 1) :
    s * μ.D K ≤ μ.D (s * K) := by
  have hsK := mul_pos hs hK
  have h1 := H.top_div_anti hsK (mul_le_of_le_one_left hK.le hs1)
  rw [div_le_div_iff₀ hK hsK] at h1
  have h2 : s * μ.top K ≤ μ.top (s * K) := le_of_mul_le_mul_right (by linarith) hK
  have h3 := mul_le_mul_of_nonneg_left h2 H.γ_pos.le
  have h4 := demand_top H T hK
  have h5 := demand_top H T hsK
  refine le_of_mul_le_mul_left ?_ H.uc_pos
  calc μ.uc * (s * μ.D K) = s * (μ.uc * μ.D K) := by ring
    _ = μ.γ * (s * μ.top K) := by rw [h4]; ring
    _ ≤ _ := by rw [h5]; exact h3

/-- **The least output (PROVED).** With capacity at least the part `q` of the
demand at capital `s m`, output at any capital up to `m` is at least the part
`(q s)^g` of full output. That part does not depend on `m`. -/
theorem least_output {C K x m q s : ℝ} (hx : 0 < x) (hxK : x ≤ K) (hxm : x ≤ m) (hq : 0 < q)
    (hq1 : q ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hC : q * μ.D (s * m) ≤ C) :
    (q * s) ^ μ.g * μ.top x ≤ μ.Y C K := by
  have hg : 0 ≤ μ.g := H.γ_pos.le.trans H.γ_le_g
  have hm := hx.trans_le hxm
  have hD := H.D_pos hx
  have hqs := mul_pos hq hs
  have hc0 : 0 < q * s * μ.D x := mul_pos hqs hD
  have hcC : q * s * μ.D x ≤ C := by
    have h1 := demand_scale H T hm hs hs1
    have h2 := mul_le_mul_of_nonneg_left (H.D_mono hx hxm) hs.le
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hq.le
    linarith
  refine le_trans (le_of_eq ?_) (H.Y_mono hc0 hcC hx hxK)
  rw [H.Y_binding hc0 hx (mul_le_of_le_one_left hD.le ((mul_le_of_le_one_left hs.le hq1).trans hs1)),
    top_eq H T hx, Real.mul_rpow hqs.le hD.le]
  ring

end Tech

omit [DecidableEq I] in
/-- The core's production, with labour fixed, meets these conditions. -/
theorem fixedL_top [DecidableEq J] {P : CanonicalPrimitives I κ J} (hP : Regular P)
    (hαγ : P.α + P.γ < 1) : TopReg (fixedL P) where
  full := fun {K} _ => by
    show outY P K ≤ min (outY P K) (bse P K * computeAt P K ^ P.γ)
    exact le_min le_rfl le_rfl
  zero := by
    refine Tendsto.congr' ?_ ((tendsto_rpow_neg_nhdsGT_zero (by linarith [theta_lt_one hP hαγ] :
      theta P - 1 < 0)).const_mul_atTop (Atil_pos hP))
    filter_upwards [self_mem_nhdsWithin] with K hK
    exact (outY_div hP hK).symm
  inf := by
    have h := (tendsto_rpow_neg_atTop (by linarith [theta_lt_one hP hαγ] :
      0 < 1 - theta P)).const_mul (Atil P)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    rw [neg_sub]
    exact (outY_div hP hK).symm

section Hours

open CompleteLoopHours CompleteLoopHoursMarket CompleteLoopVoteHours

variable {E : HEcon I κ J} (H : HReg E)
include H

omit [DecidableEq I] in
/-- Production at chosen hours meets them too. -/
theorem hoursMkt_top : TopReg (hoursMkt E) := by
  have hR := hoursMkt_reg H
  have hq0 : 0 < qx E := by linarith [qx_gt H]
  have hA : 0 < s1 E := mul_pos (inv_pos.mpr (G0_pos H))
    (Real.rpow_pos_of_pos (mul_pos (G0_pos H) (D1_pos H.reg)) _)
  set θ := theta E.P * (qx E / (qx E - r1 E.P)) with hθ
  have hθ1 : θ - 1 < 0 := by
    have hm := theta_mem H
    rw [hθ, mul_div_assoc', sub_neg, div_lt_one (q1_pos H), r1_eq H]
    nlinarith [mul_pos (sub_pos.mpr hm.2) (sub_pos.mpr (qx_gt H))]
  have hdiv : ∀ {K : ℝ}, 0 < K → (hoursMkt E).top K / K = s1 E * K ^ (θ - 1) := fun {K} hK => by
    show s1 E * K ^ θ / K = _
    rw [Real.rpow_sub_one hK.ne', mul_div_assoc]
  refine ⟨fun {K} hK => ?_, ?_, ?_⟩
  · have h1 := hR.Y_binding (hR.D_pos hK) hK le_rfl
    rw [h1]
    exact (hours_meet H hK).ge
  · refine Tendsto.congr' ?_ ((tendsto_rpow_neg_nhdsGT_zero hθ1).const_mul_atTop hA)
    filter_upwards [self_mem_nhdsWithin] with K hK
    exact (hdiv hK).symm
  · have h := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - θ)).const_mul (s1 E)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    rw [neg_sub]
    exact (hdiv hK).symm

omit [DecidableEq I] in
/-- **With chosen hours the gap is the cost of work (PROVED).** What is left of
output after capital, compute and labour's net pay is exactly the sum of what
the hours that households choose cost them. -/
theorem hours_work {C K : ℝ} (hC : 0 < C) (hK : 0 < K) :
    (∀ j, 0 ≤ cost E.ψ (E.χ j) (hM E K C 0 j)) ∧
      ∑ j, cost E.ψ (E.χ j) (hM E K C 0 j)
        = (1 - (hoursMkt E).α - (hoursMkt E).γ - (hoursMkt E).ω) * (hoursMkt E).Y C K := by
  have hag := one_sub_ag_pos H
  have hψ := H.ψ_pos
  refine ⟨fun j => cost_nK_nonneg (mkt_reg H hC le_rfl hag) hK j, ?_⟩
  have h1 := workCost_eq H hK hC le_rfl hag
  unfold workCost at h1
  rw [h1, hours_out H hK hC]
  show _ = (1 - E.P.α - E.P.γ - (1 - E.P.α - E.P.γ) / (1 + E.ψ)) * YM E K C 0
  have : (1 : ℝ) + E.ψ ≠ 0 := by linarith
  field_simp
  ring

end Hours

/-! ## The votes are one family -/

/-- The economy with enough capacity: full output `top`. -/
noncomputable def full (D : VData I κ J) : Econ I κ J where
  P := { D.P with α := D.prod.α, γ := D.prod.γ }
  σ := D.σ
  ℓ := D.ℓ
  Y := D.prod.top
  lam := fun _ => 0
  shi := 0

/-- **The conditions that do not mention a tree.** -/
structure Base (D : VData I κ J) (lbar : ℝ) : Prop where
  reg : Regular D.P
  mreg : MktReg D.prod
  top : TopReg D.prod
  β_lt_one : ∀ j, D.P.β j < 1
  σ_gt_one : ∀ j, 1 < D.σ j
  ℓ_nonneg : ∀ j, 0 ≤ D.ℓ j
  ℓ_sum : ∑ j, D.ℓ j = 1
  δ_pos : 0 < D.P.δ
  δ_lt_one : D.P.δ < 1
  lbar_nonneg : 0 ≤ lbar
  tlo_nonneg : 0 ≤ D.tlo
  tlo_le : D.tlo ≤ D.thi
  thi_le_one : D.thi ≤ 1
  /-- capital keeps something at the largest levy and the split worst for it -/
  cap_ok : D.thi * lbar < D.prod.α
  /-- labour keeps something at the largest levy and the split worst for it -/
  wage_ok : (1 - D.tlo) * lbar < D.prod.ω

theorem full_prim {D : VData I κ J} {lbar : ℝ} (b : Base D lbar) : Prim (full D) 0 where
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
  σ_pos := fun j => one_pos.trans (b.σ_gt_one j)
  σ_ne_one := fun j => (b.σ_gt_one j).ne'
  β_lt_one := b.β_lt_one
  δ_nonneg := b.δ_pos.le
  ℓ_nonneg := b.ℓ_nonneg
  ℓ_sum := b.ℓ_sum
  lam_nonneg := fun _ => le_rfl
  lam_le := fun _ => le_rfl
  levy := by
    show D.prod.α + D.prod.γ + 0 < 1
    linarith [αγ_lt_one b.mreg]

section Range

variable {Nd : Type*} {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}

/-- The capital that the votes read is the capital of the general result. -/
theorem read_eq (h : VHypT V lbar M ch ψ) {z : Plan Nd} {a : I → Nd → ℝ}
    (hc : ∀ n, z n 0 = ∑ j, a j n) (n : Nd) :
    readK (full V.toVData) V.tr ψ M (fun n => ∑ j, a j n) n = kN V (hold ψ M) z n := by
  unfold readK capAt floorAt kN
  rcases V.tr.par n with _ | i
  · show max V.P.K0 (min V.P.K0 M) = V.P.K0
    rw [min_eq_left h.K0_le, max_self]
  · show max (ψ i) (min (∑ j, a j i) M) = hold ψ M i (z i 0)
    rw [hc]; rfl

end Range

section From

variable {Nd : Type*} [Fintype Nd] [DecidableEq Nd]

/-- **The edges of the range for the votes (PROVED).** One `m1` and one `M` from
technology, patience, the levy bound `lbar`, a part `q` and a bound `k` on
closures in a row. -/
theorem votes_edges [Nonempty I] {D : VData I κ J} {lbar q : ℝ} (b : Base D lbar) (hq : 0 < q)
    (hq1 : q ≤ 1) (k : ℕ) :
    ∃ m1 M, FamEdges (full D) ((1 - D.topUp) * (D.prod.α - D.thi * lbar)) (D.prod.ω - (1 - D.tlo) * lbar)
      ((q * (1 - D.P.δ) ^ k) ^ D.prod.g) ((1 - D.P.δ) ^ k) m1 M ∧ m1 ≤ D.P.K0 := by
  have p := full_prim b
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have hd1 : 1 - D.P.δ ≤ 1 := by linarith [b.δ_pos]
  have hs := pow_pos hd k
  have hs1 : (1 - D.P.δ) ^ k ≤ 1 := pow_le_one₀ hd.le hd1
  have ha' : 0 < D.prod.α - D.thi * lbar := by linarith [b.cap_ok]
  have ha : 0 < (1 - D.topUp) * (D.prod.α - D.thi * lbar) := mul_pos (sub_pos.2 D.topUp_ok.2) ha'
  have hw : 0 < D.prod.ω - (1 - D.tlo) * lbar := by linarith [b.wage_ok]
  have haw : (1 - D.topUp) * (D.prod.α - D.thi * lbar) + (D.prod.ω - (1 - D.tlo) * lbar) < 1 := by
    have h1 := mul_nonneg (b.tlo_nonneg.trans b.tlo_le) b.lbar_nonneg
    have h2 := mul_nonneg (sub_nonneg.mpr (b.tlo_le.trans b.thi_le_one)) b.lbar_nonneg
    linarith [b.mreg.shares, b.mreg.γ_pos, mul_nonneg D.topUp_ok.1 ha'.le]
  have hqs := mul_pos hq hs
  exact fam_edges_exist p ha hw haw (Real.rpow_pos_of_pos hqs D.prod.g)
    (Real.rpow_le_one hqs.le ((mul_le_of_le_one_left hs.le hq1).trans hs1)
      (b.mreg.γ_pos.le.trans b.mreg.γ_le_g)) hs hs1 b.δ_pos b.δ_lt_one b.top.zero b.top.inf

/-- **The capital range, with a floor that starts again (PROVED).** As in `ballot_range_from`, and capital carried out of a
node is at least `m (1-δ)^row`. So after one open date it is back at `m`, however low the start was. -/
theorem ballot_range_rows {V : VTree Nd I κ J} {lbar q m1 M ch m lo hi : ℝ} {k : ℕ}
    (b : Base V.toVData lbar) (hlo : lo ≤ V.tlo) (hhi : V.thi ≤ hi) (hha : hi * lbar < V.prod.α)
    (hwa : (1 - lo) * lbar < V.prod.ω) (hq : 0 < q) (hq1 : q ≤ 1)
    (e : FamEdges (full V.toVData) ((1 - V.topUp) * (V.prod.α - hi * lbar)) (V.prod.ω - (1 - lo) * lbar)
      ((q * (1 - V.P.δ) ^ k) ^ V.prod.g) ((1 - V.P.δ) ^ k) m1 M)
    (hm : 0 < m) (hmm : m ≤ m1) (h : VHypT V lbar M ch (fun _ => m * (1 - V.P.δ) ^ k))
    (h0 : ∀ n, V.tr.par n = none → m ≤ V.P.K0 ∨ V.kap n = 1 ∧ (1 - V.P.δ) ^ k * m ≤ V.P.K0)
    (hrow : ∀ n, row V.tr V.kap n ≤ k)
    (hsum : ∀ n, (∃ c, V.tr.par c = some n) →
      ∑ c ∈ univ.filter (fun c => V.tr.par c = some n), V.pr c = V.pr n)
    (hroot : q * V.prod.D (m * (1 - V.P.δ) ^ k) ≤ capTot V.P)
    (hcl : ∀ n, q * V.prod.D (m * (1 - V.P.δ) ^ k) ≤ V.cl n) :
    ∀ z a, VoteEq V (hold (fun _ => m * (1 - V.P.δ) ^ k) M) z a → ∀ n, Inner V n →
      m * (1 - V.P.δ) ^ row V.tr V.kap n ≤ z n 0 ∧ z n 0 ≤ M := by
  intro z a hv n hn
  have p := full_prim b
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
  obtain ⟨MM, hz⟩ := CompleteLoopVoteTreeChain.in_box h hv
  have hread := read_eq h hv.clear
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
    { lab := ⟨lab_nonneg h, V.keep.lab_sum h.ℓ_sum, V.keep.lab_shut⟩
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
            have hK := kN_pos h z n
            have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show V.prod.α - hi * lbar ≤ V.prod.α - V.thi * lbar by
              linarith) (sub_nonneg.2 V.topUp_ok.2.le)) (yN_pos h hz n).le
            have h6 := pay_low h hz n (hz n).2.2.2
            show _ + (1 - V.P.δ) ≤ capI V _ z n / kN V _ z n
            rw [le_div_iff₀ hK, add_mul, div_mul_cancel₀ _ hK.ne']
            unfold CompleteLoopVoteTree.capI iN
            linarith
          wage := fun j n => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (show V.prod.ω - (1 - lo) * lbar ≤ V.prod.ω - (1 - z n 2) * V.lam n by
              linarith [(split_pos h hz n).2.1]) (yN_pos h hz n).le) (lab_nonneg h j n)
          pay := fun j n => by
            rw [hread]
            have hK := kN_pos h z n
            have hY := (yN_pos h hz n).le
            have hd' := mul_nonneg hd.le hK.le
            have h5 : V.prod.ω - (1 - z n 2) * V.lam n ≤ 1 := by
              have := mul_nonneg (sub_nonneg.mpr (((hz n).2.2.1.2.trans (V.keep.hi_le n)).trans h.thi_le_one))
                (h.lam_nonneg n)
              linarith [b.mreg.shares, b.mreg.α_pos, b.mreg.γ_pos]
            have h6 := mul_le_mul_of_nonneg_right h5 hY
            have h7 := b.mreg.Y_le_top (cap_pos h hz n) hK
            refine mul_le_mul_of_nonneg_left ?_ (lab_nonneg h j n)
            show wgN V _ z n ≤ V.prod.top (kN V _ z n) + (1 - V.P.δ) * kN V _ z n
            unfold wgN
            unfold yN at h6 hY ⊢
            linarith
          goods := fun n => by
            rw [hread]
            have hK := kN_pos h z n
            have hY := yN_pos h hz n
            show CompleteLoopVoteTree.capI V _ z n / kN V _ z n * kN V _ z n + ∑ j, V.lab j n * wgN V _ z n ≤ _
            rw [div_mul_cancel₀ _ hK.ne', ← sum_mul, V.keep.lab_sum h.ℓ_sum n, one_mul]
            have h5 := (spN_bounds h hz n (hz n).2.2.2).1
            have h6 := (rnN_bounds h hz n).2
            have h7 := mul_nonneg (h.lam_nonneg n) hY.le
            have h8 := mul_le_mul_of_nonneg_right b.mreg.shares hY.le
            have h9 := b.mreg.Y_le_top (cap_pos h hz n) hK
            show CompleteLoopVoteTree.capI V _ z n + wgN V _ z n ≤ V.prod.top (kN V _ z n) + (1 - V.P.δ) * kN V _ z n
            unfold CompleteLoopVoteTree.capI wgN iN
            unfold yN at h6 h7 h8 ⊢
            linarith } }
  have h4 := family_range_from p ha hw hη b.δ_lt_one e hm hmm h0 hrow hF n hn
  rw [hv.clear n]
  exact h4

/-- **The capital range for the votes, from any start (PROVED).** Edges found once
serve every start. It may be as low as `m (1-δ)^k` when financing is open there.
Capital read above that floor and capacity above the part `q` of the demand at
it never leave the band. The edges may be those of a wider ballot, from `lo` to `hi`, so
one pair serves every ballot inside it. -/
theorem ballot_range_from {V : VTree Nd I κ J} {lbar q m1 M ch m lo hi : ℝ} {k : ℕ}
    (b : Base V.toVData lbar) (hlo : lo ≤ V.tlo) (hhi : V.thi ≤ hi) (hha : hi * lbar < V.prod.α)
    (hwa : (1 - lo) * lbar < V.prod.ω) (hq : 0 < q) (hq1 : q ≤ 1)
    (e : FamEdges (full V.toVData) ((1 - V.topUp) * (V.prod.α - hi * lbar)) (V.prod.ω - (1 - lo) * lbar)
      ((q * (1 - V.P.δ) ^ k) ^ V.prod.g) ((1 - V.P.δ) ^ k) m1 M)
    (hm : 0 < m) (hmm : m ≤ m1) (h : VHypT V lbar M ch (fun _ => m * (1 - V.P.δ) ^ k))
    (h0 : ∀ n, V.tr.par n = none → m ≤ V.P.K0 ∨ V.kap n = 1 ∧ (1 - V.P.δ) ^ k * m ≤ V.P.K0)
    (hrow : ∀ n, row V.tr V.kap n ≤ k)
    (hsum : ∀ n, (∃ c, V.tr.par c = some n) →
      ∑ c ∈ univ.filter (fun c => V.tr.par c = some n), V.pr c = V.pr n)
    (hroot : q * V.prod.D (m * (1 - V.P.δ) ^ k) ≤ capTot V.P)
    (hcl : ∀ n, q * V.prod.D (m * (1 - V.P.δ) ^ k) ≤ V.cl n) :
    RangeIn V (fun _ => m * (1 - V.P.δ) ^ k) M := by
  intro z a hv n hn
  have hd : 0 < 1 - V.P.δ := by linarith [b.δ_lt_one]
  obtain ⟨h1, h2⟩ := ballot_range_rows b hlo hhi hha hwa hq hq1 e hm hmm h h0 hrow hsum hroot hcl z a hv n hn
  exact ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le (by linarith [b.δ_pos]) (hrow n)) hm.le).trans h1, h2⟩

/-- **The capital range for the votes, from any start (PROVED).** Edges found once
serve every start. It may be as low as `m (1-δ)^k` when financing is open there.
Capital read above that floor and capacity above the part `q` of the demand at
it never leave the band. -/
theorem votes_range_from {V : VTree Nd I κ J} {lbar q m1 M ch m : ℝ} {k : ℕ}
    (b : Base V.toVData lbar) (hq : 0 < q) (hq1 : q ≤ 1)
    (e : FamEdges (full V.toVData) ((1 - V.topUp) * (V.prod.α - V.thi * lbar)) (V.prod.ω - (1 - V.tlo) * lbar)
      ((q * (1 - V.P.δ) ^ k) ^ V.prod.g) ((1 - V.P.δ) ^ k) m1 M)
    (hm : 0 < m) (hmm : m ≤ m1) (h : VHypT V lbar M ch (fun _ => m * (1 - V.P.δ) ^ k))
    (h0 : ∀ n, V.tr.par n = none → m ≤ V.P.K0 ∨ V.kap n = 1 ∧ (1 - V.P.δ) ^ k * m ≤ V.P.K0)
    (hrow : ∀ n, row V.tr V.kap n ≤ k)
    (hsum : ∀ n, (∃ c, V.tr.par c = some n) →
      ∑ c ∈ univ.filter (fun c => V.tr.par c = some n), V.pr c = V.pr n)
    (hroot : q * V.prod.D (m * (1 - V.P.δ) ^ k) ≤ capTot V.P)
    (hcl : ∀ n, q * V.prod.D (m * (1 - V.P.δ) ^ k) ≤ V.cl n) :
    RangeIn V (fun _ => m * (1 - V.P.δ) ^ k) M :=
  ballot_range_from b le_rfl le_rfl b.cap_ok b.wage_ok hq hq1 e hm hmm h h0 hrow hsum hroot hcl

end From

/-- **The capital range for the votes (PROVED).** Take a part `q` and a bound
`k` on closures in a row. Then one `M`, and every `m` up to one level `m1`,
serve every finite tree, whatever its length, chances and levies up to
`lbar`. If capital is read above the constant floor `m (1-δ)^k`, and
capacity never falls below the part `q` of the demand at that floor, then no
vote equilibrium leaves the band. This is the input `RangeIn` of
`vote_equilibrium_on_tree`, for every rule and quota. -/
theorem votes_range [Nonempty I] {D : VData I κ J} {lbar q : ℝ} (b : Base D lbar) (hq : 0 < q)
    (hq1 : q ≤ 1) (k : ℕ) :
    ∃ m1 M, 0 < m1 ∧ m1 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ ∀ m, 0 < m → m ≤ m1 →
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J) (ch : ℝ),
        V.toVData = D → VHypT V lbar M ch (fun _ => m * (1 - D.P.δ) ^ k) →
        (∀ n, row V.tr V.kap n ≤ k) →
        (∀ n, (∃ c, V.tr.par c = some n) →
          ∑ c ∈ univ.filter (fun c => V.tr.par c = some n), V.pr c = V.pr n) →
        q * D.prod.D (m * (1 - D.P.δ) ^ k) ≤ capTot D.P →
        (∀ n, q * D.prod.D (m * (1 - D.P.δ) ^ k) ≤ V.cl n) →
        RangeIn V (fun _ => m * (1 - D.P.δ) ^ k) M := by
  obtain ⟨m1, M, e, hmK⟩ := votes_edges b hq hq1 k
  refine ⟨m1, M, e.m_pos, hmK, e.le_M, fun m hm hmm Nd _ _ V ch hV h hrow hsum hroot hcl => ?_⟩
  subst hV
  exact votes_range_from b hq hq1 e hm hmm h (fun _ _ => .inl (hmm.trans hmK)) hrow hsum hroot hcl

/-! ## Votes on every tree, from primitives -/

/-- **All conditions that do not mention a tree**: those of the range, the
first shares of claims, the cost of work, the wear and the cost of compute
capacity, and the voting rule. -/
structure VoteBase (D : VData I κ J) (lbar : ℝ) : Prop extends Base D lbar where
  x0_nonneg : ∀ j, 0 ≤ D.x0 j
  /-- each household has some labour or some claims at the start -/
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

/-- **All conditions on a tree**: levies between zero and `lbar`, financing
open or closed with at most `k` closures in a row, and chances that are
positive and add up. -/
structure TreeOK {Nd : Type*} [Fintype Nd] [DecidableEq Nd] (tr : CompleteLoopTree.Tree Nd)
    (lam kap pr : Nd → ℝ) (lbar : ℝ) (k : ℕ) : Prop where
  lam_nonneg : ∀ n, 0 ≤ lam n
  lam_le : ∀ n, lam n ≤ lbar
  open_or : ∀ n, kap n = 0 ∨ kap n = 1
  rows : ∀ n, row tr kap n ≤ k
  pr_pos : ∀ n, 0 < pr n
  pr_sum : ∀ n, (∃ c, tr.par c = some n) →
    ∑ c ∈ univ.filter (fun c => tr.par c = some n), pr c = pr n

/-- **The standing conditions on a tree (PROVED)**, from the conditions that do not
mention one and four constants: a floor `m0` and a top `M` for capital, a floor
`c` and a top `ch` for capacity. The start has to be inside them. -/
theorem hyp_of_base {Nd : Type*} [Fintype Nd] [DecidableEq Nd] {V : VTree Nd I κ J}
    {lbar m0 M c ch : ℝ} {k : ℕ} (b : VoteBase V.toVData lbar)
    (t : TreeOK V.tr V.lam V.kap V.pr lbar k) (hcl : V.cl = fun _ => c) (hm : 0 < m0)
    (hmK : m0 ≤ V.P.K0) (hKM : V.P.K0 ≤ M) (hc0 : 0 < c) (hcT : c ≤ capTot V.P)
    (hTch : capTot V.P ≤ ch) (hDch : V.prod.D M ≤ ch) (hcD : c ≤ V.prod.D m0)
    (hrent : ∀ C K, c ≤ C → m0 ≤ K → V.bc * (c - (1 - V.dc) * C) ≤ V.prod.rn C K) :
    VHypT V lbar M ch (fun _ => m0) where
  reg := b.reg
  mreg := b.mreg
  x0_nonneg := b.x0_nonneg
  x0_sum := b.x0_sum
  work_nonneg := b.work_nonneg
  work_sum := b.work_sum
  σ_gt_one := b.σ_gt_one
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

/-- The conditions hold on every ballot inside the economy's own. -/
theorem VoteBase.ballot {D : VData I κ J} {lbar lo hi : ℝ} (b : VoteBase D lbar) (hlo : D.tlo ≤ lo)
    (hlh : lo ≤ hi) (hhi : hi ≤ D.thi) : VoteBase { D with tlo := lo, thi := hi } lbar :=
  { b with
    tlo_nonneg := b.tlo_nonneg.trans hlo
    tlo_le := hlh
    thi_le_one := hhi.trans b.thi_le_one
    cap_ok := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hhi b.lbar_nonneg) b.cap_ok
    wage_ok := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_left hlo 1) b.lbar_nonneg)
      b.wage_ok }

/-- **The same constants for every ballot (PROVED).** `votes_on_every_ballot` with one floor and
one top for capital and one floor for capacity that serve every ballot `[lo, hi]` inside
the economy's own, a single split among them. -/
theorem votes_on_every_ballot [Nonempty I] {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar)
    (k : ℕ) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (lo hi : ℝ), D.tlo ≤ lo → lo ≤ hi → hi ≤ D.thi →
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J),
        V.toVData = { D with tlo := lo, thi := hi } →
        V.cl = (fun _ => c) → TreeOK V.tr V.lam V.kap V.pr lbar k →
        VHypT V lbar M ch (fun _ => m0) ∧ ∃ z a, VoteEq V plain z a ∧ Slopes V plain z a ∧
          ∀ n, CompleteLoopVoteTree.Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M := by
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have hs := pow_pos hd k
  have hs1 : (1 - D.P.δ) ^ k ≤ 1 := pow_le_one₀ hd.le (by linarith [b.δ_pos])
  have hK0 := b.reg.K0_pos
  have hD0 := b.mreg.D_pos hK0
  have hct := capTot_pos b.reg
  obtain ⟨q0, h1, h2, hq⟩ := CompleteLoopVoteTreeChain.floor_share b.mreg b.dc_nonneg b.dc_lt_one b.bc_pos
  set q := min q0 (capTot D.P / D.prod.D D.P.K0) with hqd
  have hq0 : 0 < q := lt_min h1 (div_pos hct hD0)
  have hq1 : q ≤ 1 := (min_le_left _ _).trans h2
  obtain ⟨m, M, e, h4⟩ := votes_edges b.toBase hq0 hq1 k
  have h3 := e.m_pos
  have h5 := e.le_M
  set m0 := m * (1 - D.P.δ) ^ k with hm0
  have hm : 0 < m0 := mul_pos h3 hs
  have hmK : m0 ≤ D.P.K0 := (mul_le_of_le_one_right h3.le hs1).trans h4
  have hDm := b.mreg.D_pos hm
  set c := q * D.prod.D m0 with hc
  have hc0 : 0 < c := mul_pos hq0 hDm
  have hcq : c ≤ q0 * D.prod.D m0 := mul_le_mul_of_nonneg_right (min_le_left _ _) hDm.le
  obtain ⟨hcD, hrent⟩ := hq m0 hm c hc0 hcq
  have hcT : c ≤ capTot D.P := by
    have h6 := mul_le_mul_of_nonneg_left (b.mreg.D_mono hm hmK) hq0.le
    have h7 := mul_le_mul_of_nonneg_right (min_le_right q0 (capTot D.P / D.prod.D D.P.K0)) hD0.le
    rw [div_mul_cancel₀ _ hD0.ne'] at h7
    exact h6.trans h7
  refine ⟨m0, M, c, max (capTot D.P) (D.prod.D M), hm, hmK, h5, hc0,
    fun lo hi hlo hlh hhi Nd _ _ V hV hcl t => ?_⟩
  have bV : VoteBase V.toVData lbar := hV ▸ b.ballot hlo hlh hhi
  obtain ⟨D', tr, lam, kap, pr, cl, lq, lab, lo', hi', rl, keep⟩ := V
  obtain rfl : D' = _ := hV
  set V : VTree Nd I κ J := ⟨{ D with tlo := lo, thi := hi }, tr, lam, kap, pr, cl,
    lq, lab, lo', hi', rl, keep⟩ with hVd
  have h : VHypT V lbar M (max (capTot V.P) (V.prod.D M)) (fun _ => m0) :=
    hyp_of_base bV t hcl hm hmK h5 hc0 hcT (le_max_left _ _) (le_max_right _ _) hcD hrent
  exact ⟨h, vote_equilibrium_on_tree h (ballot_range_from (V := V) bV.toBase hlo hhi b.cap_ok b.wage_ok
    hq0 hq1 e h3 le_rfl h (fun _ _ => .inl h4) t.rows t.pr_sum hcT fun n => by rw [hcl])⟩

/-- **Votes on every finite tree, from primitives (PROVED).** Technology,
patience, labour, the levy bound `lbar` and a bound `k` on closures in a row
give a floor `m0` and a top `M` for capital, and a floor `c` for capacity.
These serve every finite tree, whatever its length, chances, levies and
closures. On each there are plans, capital, capacity, splits and investment
that form a vote equilibrium. Capital carried out is never below `m0` and
never above `M` at a node with a next date. No range is assumed. -/
theorem votes_on_every_tree [Nonempty I] {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar)
    (k : ℕ) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J), V.toVData = D →
        V.cl = (fun _ => c) → TreeOK V.tr V.lam V.kap V.pr lbar k →
        VHypT V lbar M ch (fun _ => m0) ∧ ∃ z a, VoteEq V plain z a ∧ Slopes V plain z a ∧
          ∀ n, CompleteLoopVoteTree.Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, h⟩ := votes_on_every_ballot.{w} b k
  exact ⟨m0, M, c, ch, h1, h2, h3, h4, h D.tlo D.thi le_rfl b.tlo_le le_rfl⟩

/-! ## Any start inside the band -/

/-- **The same data from another start**: capital `K`, total compute capacity `C`
split over the units as before, and shares `x` of the claims. -/
noncomputable def startV (D : VData I κ J) (K C : ℝ) (x : I → ℝ) : VData I κ J :=
  { D with
    P := { D.P with K0 := K, cap := fun j => D.P.cap j * (C / capTot D.P) }
    x0 := x }

theorem start_cap {D : VData I κ J} (hD : Regular D.P) (K C : ℝ) (x : I → ℝ) :
    capTot (startV D K C x).P = C := by
  show ∑ j, D.P.cap j * (C / capTot D.P) = C
  rw [← sum_mul]
  exact mul_div_cancel₀ _ (capTot_pos hD).ne'

/-- The first start is one of them. -/
theorem start_self {D : VData I κ J} (hD : Regular D.P) :
    startV D D.P.K0 (capTot D.P) D.x0 = D := by
  unfold startV
  simp only [div_self (capTot_pos hD).ne', mul_one]

/-- **Shares of claims that can start the economy**: none is negative, they add up
to one, and a household without labour holds some. -/
structure Shares (D : VData I κ J) (x : I → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ x j
  sum : ∑ j, x j = 1
  able : ∀ j, 0 < D.ℓ j ∨ 0 < x j

theorem start_base {D : VData I κ J} {lbar K C : ℝ} {x : I → ℝ} (b : VoteBase D lbar)
    (hK : 0 < K) (hC : 0 < C) (hx : Shares D x) : VoteBase (startV D K C x) lbar :=
  { b with
    reg := { b.reg with
      K0_pos := hK
      cap_nonneg := fun j => mul_nonneg (b.reg.cap_nonneg j)
        (div_nonneg hC.le (capTot_pos b.reg).le)
      cap_pos := lt_of_lt_of_eq hC (start_cap b.reg K C x).symm }
    x0_nonneg := hx.nonneg
    x0_sum := hx.sum
    able := hx.able }

/-- **Votes on every finite tree, from every start in the band (PROVED).** One
floor `m0` and one top `M` for capital, and one floor `c` and one top `ch` for
capacity, come from technology, patience, the levy bound and the bound `k` on
closures in a row. They serve every start inside them at which financing is
open, whatever the shares of the claims. From each start there is a vote
equilibrium on every finite tree. Capital and capacity carried out stay between
the same floors and tops. So a start may be where an earlier plan was left, and
nothing falls each time people start again. -/
theorem votes_from_every_start [Nonempty I] {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar)
    (k : ℕ) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧ c ≤ capTot D.P ∧ capTot D.P ≤ ch ∧
      ∀ (K C : ℝ) (x : I → ℝ), m0 ≤ K → K ≤ M → c ≤ C → C ≤ ch → Shares D x →
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J),
        V.toVData = startV D K C x → V.cl = (fun _ => c) → TreeOK V.tr V.lam V.kap V.pr lbar k →
        (∀ n, V.tr.par n = none → V.kap n = 1) →
        VHypT V lbar M ch (fun _ => m0) ∧ ∃ z a, VoteEq V plain z a ∧ Slopes V plain z a ∧
          ∀ n, CompleteLoopVoteTree.Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M := by
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have hs := pow_pos hd k
  have hs1 : (1 - D.P.δ) ^ k ≤ 1 := pow_le_one₀ hd.le (by linarith [b.δ_pos])
  have hD0 := b.mreg.D_pos b.reg.K0_pos
  have hct := capTot_pos b.reg
  obtain ⟨q0, h1, h2, hq⟩ := CompleteLoopVoteTreeChain.floor_share b.mreg b.dc_nonneg b.dc_lt_one b.bc_pos
  set q := min q0 (capTot D.P / D.prod.D D.P.K0) with hqd
  have hq0 : 0 < q := lt_min h1 (div_pos hct hD0)
  have hq1 : q ≤ 1 := (min_le_left _ _).trans h2
  obtain ⟨m, M, e, h4⟩ := votes_edges b.toBase hq0 hq1 k
  set m0 := m * (1 - D.P.δ) ^ k with hm0
  have hm : 0 < m0 := mul_pos e.m_pos hs
  have hmK : m0 ≤ D.P.K0 := (mul_le_of_le_one_right e.m_pos.le hs1).trans h4
  have hDm := b.mreg.D_pos hm
  set c := q * D.prod.D m0 with hc
  have hc0 : 0 < c := mul_pos hq0 hDm
  obtain ⟨hcD, hrent⟩ := hq m0 hm c hc0 (mul_le_mul_of_nonneg_right (min_le_left _ _) hDm.le)
  have hcT : c ≤ capTot D.P := by
    have h6 := mul_le_mul_of_nonneg_left (b.mreg.D_mono hm hmK) hq0.le
    have h7 := mul_le_mul_of_nonneg_right (min_le_right q0 (capTot D.P / D.prod.D D.P.K0)) hD0.le
    rw [div_mul_cancel₀ _ hD0.ne'] at h7
    exact h6.trans h7
  refine ⟨m0, M, c, max (capTot D.P) (D.prod.D M), hm, hmK, e.le_M, hc0, hcT, le_max_left _ _,
    fun K C x hK hKM hC hCh hx Nd _ _ V hV hcl t ho => ?_⟩
  have b' := start_base b (hm.trans_le hK) (hc0.trans_le hC) hx
  have hcap := start_cap b.reg K C x
  rw [← hV] at b' hcap
  have hP : V.P.δ = D.P.δ ∧ V.P.K0 = K ∧ V.prod = D.prod ∧ V.bc = D.bc ∧ V.dc = D.dc := by
    rw [hV]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have e' : FamEdges (full V.toVData) ((1 - V.topUp) * (V.prod.α - V.thi * lbar)) (V.prod.ω - (1 - V.tlo) * lbar)
      ((q * (1 - V.P.δ) ^ k) ^ V.prod.g) ((1 - V.P.δ) ^ k) m M := by
    rw [hV]
    exact ⟨e.m_pos, e.m_le, hKM, e.top, e.drift, e.hold_own, e.hold_wage⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP
  have h : VHypT V lbar M (max (capTot D.P) (D.prod.D M)) (fun _ => m0) :=
    hyp_of_base b' t hcl hm (by rw [p2]; exact hK) (by rw [p2]; exact hKM) hc0
      (by rw [hcap]; exact hC) (by rw [hcap]; exact hCh) (by rw [p3]; exact le_max_right _ _)
      (by rw [p3]; exact hcD) (by rw [p3, p4, p5]; exact hrent)
  refine ⟨h, vote_equilibrium_on_tree h ?_⟩
  have := votes_range_from (ch := max (capTot D.P) (D.prod.D M)) b'.toBase hq0 hq1 e' e.m_pos le_rfl
    (by rw [p1]; exact h)
    (fun n hn => .inr ⟨ho n hn, by rw [p1, p2, mul_comm]; exact hK⟩) t.rows t.pr_sum
    (by rw [p1, p3, hcap]; exact hC) (fun n => by rw [p1, p3, hcl])
  rw [p1] at this
  exact this

/-! ## The milestone chain with votes, from primitives -/

section Institution

open InstitutionalAccessControl CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopVoteTreeChain

universe w'

/-- What the milestone chain with votes says at one node: the economy's links,
the shock that leads to the node, the institution's links exactly where
financing is open, and what a failed repair leaves where it is closed. -/
def FullChainAt {Nd St : Type*} [Fintype Nd] (tr : CompleteLoopTree.Tree Nd) (hl : Nd → List St)
    (e : St → Disturbance) (x0 : InstitutionalState) (f : LevyRule St) (P : List St → St → ℝ)
    (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) : Prop :=
  VoteAt V z a n ∧ EventOn tr hl e x0 f P n ∧
    (FinancingOpen (stateAt e x0 f (hl n)) ↔ InstAt x0 (stateAt e x0 f (hl n))) ∧
    (¬ FinancingOpen (stateAt e x0 f (hl n)) → VoteClosed x0 e f hl V z a n)

/-- **The milestone chain with votes on every tree of shocks, from primitives
(PROVED).** Take the conditions of `VoteBase`, a cost `u ≥ 0` of one unit of
levy as a share of output, and a bound `k` on failed repairs in a row. Then
one floor for capital, one top, and one floor for capacity serve every
finite set of shocks, every law, every levy rule that costs at most `lbar` of
output and every length `T` of the tree. On each there is an equilibrium in
which households plan for the risk, vote on who pays the levy and on new
capacity, and the chain holds at every node. No range is assumed. -/
theorem votes_chain_from_primitives [Nonempty I] {D : VData I κ J} {lbar u : ℝ}
    (b : VoteBase D lbar) (hu : 0 ≤ u) (k : ℕ) :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St : Type w') [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState)
        (f : LevyRule St) (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)]
        [DecidableEq (RHist P T)], InstitutionalViability x0 → (∀ h s, 0 ≤ P h s) →
        (∀ h, ∑ s, P h s = 1) → (∀ n : RHist P T, levyAt e x0 f (nodeList n.1) * u ≤ lbar) →
        (∀ n, row (reachTree P T) (fun n => switchAt e x0 f (nodeList n.1)) n ≤ k) →
        ∃ z a, VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u fun _ => c)
            plain z a ∧
          (∀ n, (∃ c, (reachTree P T).par c = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
          ∀ n, FullChainAt (reachTree P T) (fun n => nodeList n.1) e x0 f P
            (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u fun _ => c) z a n := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, h⟩ := votes_on_every_tree.{w'} b k
  refine ⟨m0, M, c, h1, h2, h3, h4, fun St _ e x0 f P T _ _ hx0 hP0 hP1 hlev hrow => ?_⟩
  have hw := reach_weights (T := T) hP0 hP1 (E := houses (full D) D.x0 (reachTree P T)
    (fun _ => 1) fun n => nodeProb P n.1) rfl b.reg.β_pos fun j n => rfl
  obtain ⟨hV, z, a, hv, -, hr⟩ := h _ (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u
    fun _ => c) rfl rfl
    { lam_nonneg := fun n => mul_nonneg (Nat.cast_nonneg _) hu
      lam_le := hlev
      open_or := fun n => by
        show switchAt e x0 f _ = 0 ∨ switchAt e x0 f _ = 1
        unfold switchAt; split_ifs <;> simp
      rows := hrow
      pr_pos := hw.p_pos
      pr_sum := hw.p_children }
  exact ⟨z, a, hv, hr, fun n => vote_chain reach_follows hx0 hV hv hr n⟩

end Institution

end CompleteLoopVoteTreeRange

#print axioms CompleteLoopVoteTreeRange.top_eq
#print axioms CompleteLoopVoteTreeRange.top_pos'
#print axioms CompleteLoopVoteTreeRange.top_cont
#print axioms CompleteLoopVoteTreeRange.demand_top
#print axioms CompleteLoopVoteTreeRange.demand_scale
#print axioms CompleteLoopVoteTreeRange.least_output
#print axioms CompleteLoopVoteTreeRange.fixedL_top
#print axioms CompleteLoopVoteTreeRange.hoursMkt_top
#print axioms CompleteLoopVoteTreeRange.hours_work
#print axioms CompleteLoopVoteTreeRange.full_prim
#print axioms CompleteLoopVoteTreeRange.read_eq
#print axioms CompleteLoopVoteTreeRange.votes_edges
#print axioms CompleteLoopVoteTreeRange.ballot_range_from
#print axioms CompleteLoopVoteTreeRange.votes_range_from
#print axioms CompleteLoopVoteTreeRange.votes_range
#print axioms CompleteLoopVoteTreeRange.hyp_of_base
#print axioms CompleteLoopVoteTreeRange.VoteBase.ballot
#print axioms CompleteLoopVoteTreeRange.votes_on_every_ballot
#print axioms CompleteLoopVoteTreeRange.votes_on_every_tree
#print axioms CompleteLoopVoteTreeRange.start_cap
#print axioms CompleteLoopVoteTreeRange.start_self
#print axioms CompleteLoopVoteTreeRange.start_base
#print axioms CompleteLoopVoteTreeRange.votes_from_every_start
#print axioms CompleteLoopVoteTreeRange.votes_chain_from_primitives
