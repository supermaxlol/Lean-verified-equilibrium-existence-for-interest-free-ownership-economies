/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeRange

/-!
# Votes on the tree at yearly numbers

- `votes_tree_witness` (**PROVED**): the yearly economy with scarce compute.
  Hours are fixed, one of the two households starts with no claims, votes go by
  claims with a simple majority, and a levy that reacts follows a budget cut
  with chance `1/4` a year. One floor of capital and one of capacity serve
  trees of every length. Compute earns a rent at the start. Capacity really
  differs between dates: in every such equilibrium it falls from the first date
  to the next (`capacity_falls`), since the rent cannot pay for its upkeep.
- `raise_row` (**PROVED**): a levy that covers any shock after a failure gives at
  most one closure in a row.

The numbers are an example and are not fitted to data. Nothing is claimed
about which way each vote goes here.
-/

namespace CompleteLoopVoteTreeWitness

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopJoins CompleteLoopOneChain CompleteLoopCapitalRange
  CompleteLoopTree CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairEquilibrium CompleteLoopTreeRange
  CompleteLoopTreeRangeWitness CompleteLoopNodeRange CompleteLoopVoteEconomy CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange

/-! ## A levy that reacts gives no two closures in a row -/

theorem raise_row {St : Type*} {e : St → Disturbance} {x0 : InstitutionalState}
    (hx0 : InstitutionalViability x0) {P : List St → St → ℝ} {T lo hi : ℕ}
    (hcost : ∀ h s, Reach P (s :: h) → ¬ FinancingOpen (stateAt e x0 (raiseRule lo hi) h) →
      repairCost (stateAt e x0 (raiseRule lo hi) h) (e s) ≤ hi) (n : RHist P T) :
    row (reachTree P T) (fun n => switchAt e x0 (raiseRule lo hi) (nodeList n.1)) n ≤ 1 := by
  classical
  rw [row_eq]
  split_ifs with hn
  · exact Nat.zero_le _
  · unfold rowBefore
    rcases hp : (reachTree P T).par n with _ | i
    · exact le_rfl
    · have hi1 : switchAt e x0 (raiseRule lo hi) (nodeList i.1) = 1 := by
        by_contra hi0
        refine hn ?_
        have ho : ¬ FinancingOpen (stateAt e x0 (raiseRule lo hi) (nodeList i.1)) := fun h =>
          hi0 (ite_eq_left h)
        exact ite_eq_left (raise_reopens_on reach_follows hx0 hcost hp ho)
      show row _ _ i + 1 ≤ 1
      rw [row_eq, ite_eq_left hi1]

/-! ## The economy -/

/-- **The yearly economy with votes.** Capital share `0.33`, compute share
`0.05`, depreciation `0.08`, curvature two, patience `0.96` and `0.94`, labour
split evenly. The second household starts with no claims. Hours are fixed, so
work costs nothing and labour gets all that capital and compute leave.
Compute capacity wears out by a fifth a year, and a unit costs 100. The split
of the levy may be anything from all on labour to all on capital, and votes
go by claims with a simple majority. -/
noncomputable def yearD : VData (Fin 2) (Fin 1) (Fin 1) where
  P := scarceP
  x0 := ![1, 0]
  σ := fun _ => 2
  ℓ := fun _ => 1 / 2
  prod := fixedL scarceP
  work := fun _ _ _ => 0
  dc := 1 / 5
  bc := 100
  tlo := 0
  thi := 1
  rule := VotingRulesOnMenu.majorityRule

theorem yearD_base : VoteBase yearD (1 / 50) where
  reg := scarceP_regular
  mreg := fixedL_reg scarceP_regular (by norm_num [scarceP, ordP])
  top := fixedL_top scarceP_regular (by norm_num [scarceP, ordP])
  β_lt_one := yearE_plain.β_lt_one
  σ_gt_one := fun _ => by norm_num [yearD]
  ℓ_nonneg := fun _ => by norm_num [yearD]
  ℓ_sum := by simp [yearD]
  δ_pos := yearE_plain.δ_pos
  δ_lt_one := by show yearE.P.δ < 1; rw [year_num.1]; norm_num
  lbar_nonneg := by norm_num
  tlo_nonneg := le_rfl
  tlo_le := by norm_num [yearD]
  thi_le_one := le_rfl
  cap_ok := by norm_num [yearD, fixedL, scarceP, ordP]
  wage_ok := by norm_num [yearD, fixedL, scarceP, ordP]
  x0_nonneg := fun j => by fin_cases j <;> norm_num [yearD]
  x0_sum := by simp [yearD]
  able := fun _ => Or.inl (by norm_num [yearD])
  work_nonneg := fun _ _ _ _ _ => le_rfl
  work_sum := fun C K _ _ => by
    show ∑ _j : Fin 2, (0 : ℝ) = (1 - scarceP.α - scarceP.γ - (1 - scarceP.α - scarceP.γ)) * _
    simp
  dc_nonneg := by norm_num [yearD]
  dc_lt_one := by norm_num [yearD]
  bc_pos := by norm_num [yearD]
  quota := le_rfl
  weights_cont := fun j => continuous_apply j

/-- Capacity at the start, and the rent it earns there. -/
theorem year_start : capTot scarceP = 1 / 4 ∧ 0 < rentC scarceP (capTot scarceP) 64 ∧
    rentC scarceP (capTot scarceP) 64 ≤ 16 / 5 := by
  have hP := scarceP_regular
  have hag : scarceP.α + scarceP.γ < 1 := by norm_num [scarceP, ordP]
  have h64 : (0 : ℝ) < 64 := by norm_num
  have hc : capTot scarceP = 1 / 4 := by simp [capTot, scarceP]
  have hc0 : 0 < capTot scarceP := capTot_pos hP
  have hr : rentC scarceP (capTot scarceP) 64 = rent scarceP 64 := by
    rw [rentC_eq hP hag hc0 h64]
    have : atCap scarceP (capTot scarceP) = scarceP := by
      unfold atCap; simp only [div_self hc0.ne', mul_one]
    rw [this]
  refine ⟨hc, hr ▸ yearE_rent, ?_⟩
  have h1 := (fixedL_reg hP hag).rn_eq hc0 h64
  have h2 : outC scarceP (capTot scarceP) 64 ≤ 64 := by
    refine (min_le_right _ _).trans ?_
    have hb : bse scarceP 64 = 16 * (64 : ℝ) ^ (33 / 100 : ℝ) := by
      unfold bse FirmOptimalComputeDemand.base
      simp [scarceP, ordP, witY]
    have h3 : (64 : ℝ) ^ (33 / 100 : ℝ) ≤ 4 := by
      calc (64 : ℝ) ^ (33 / 100 : ℝ) ≤ (64 : ℝ) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by
            rw [show (64 : ℝ) = 4 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have h4 : capTot scarceP ^ scarceP.γ ≤ 1 :=
      Real.rpow_le_one hc0.le (by rw [hc]; norm_num) hP.γ_pos.le
    have h5 := Real.rpow_nonneg hc0.le scarceP.γ
    rw [hb]
    nlinarith [Real.rpow_nonneg h64.le (33 / 100 : ℝ)]
  have h6 : rentC scarceP (capTot scarceP) 64
      ≤ scarceP.γ * outC scarceP (capTot scarceP) 64 := rn_le (fixedL_reg hP hag) hc0 h64
  have h7 : scarceP.γ = 1 / 20 := rfl
  rw [h7] at h6
  linarith

/-- Capacity falls at the first date in every vote equilibrium: the rent there
is at most `3.2`, and keeping capacity up would take 5. -/
theorem capacity_falls {Nd : Type*} [Fintype Nd] {V : VTree Nd (Fin 2) (Fin 1) (Fin 1)}
    (hV : V.toVData = yearD) {z : Plan Nd} {a : Fin 2 → Nd → ℝ} {n k : Nd}
    (hn : V.tr.par n = none) (hk : V.tr.par k = some n) (hv : VoteAt V z a n) :
    cap V z n = 1 / 4 ∧ 0 < rnN V plain z n ∧ cap V z k < cap V z n := by
  obtain ⟨D', tr, lam, kap, pr, cl, lq, lab, lo, hi, rl, keep⟩ := V
  obtain rfl : D' = _ := hV
  obtain ⟨h1, h2, h3⟩ := year_start
  have hK : (yearD.P).K0 = 64 := year_num.2
  have e1 : cap (⟨yearD, tr, lam, kap, pr, cl, lq, lab, lo, hi, rl, keep⟩ : VTree Nd (Fin 2) (Fin 1) (Fin 1)) z n
      = capTot scarceP := by unfold cap; rw [hn]; rfl
  have e2 : kN (⟨yearD, tr, lam, kap, pr, cl, lq, lab, lo, hi, rl, keep⟩ : VTree Nd (Fin 2) (Fin 1) (Fin 1)) plain z n = 64 := by
    unfold kN; rw [hn]; exact hK
  have e3 : rnN (⟨yearD, tr, lam, kap, pr, cl, lq, lab, lo, hi, rl, keep⟩ : VTree Nd (Fin 2) (Fin 1) (Fin 1)) plain z n
      = rentC scarceP (capTot scarceP) 64 := by unfold rnN; rw [e1, e2]; rfl
  obtain ⟨-, h4, h5⟩ := hv.capacity
  rw [h5 k hk, e3, e1, h1]
  rw [topUpN_zero _ _ _ rfl, add_zero, e3] at h4
  refine ⟨rfl, h1 ▸ h2, ?_⟩
  show (1 - (1 / 5 : ℝ)) * (1 / 4) + _ / 100 < 1 / 4
  linarith

/-- **Witness (PROVED).** Yearly numbers with scarce compute at the start, two
households of which one starts with nothing, votes by claims, a budget cut
with chance `1/4` a year, and a levy that costs 1.5% of output and 2% after a
failed repair. One floor of capital, one top and one floor of capacity serve
trees of every length. On each there is a vote equilibrium and the milestone
chain holds at every node. Compute earns a rent at the start, and capacity
really differs between dates: it falls from the first date to the next. -/
theorem votes_tree_witness :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ 64 ∧ 64 ≤ M ∧ 0 < c ∧ ∀ (T : ℕ)
      [Fintype (RHist (cutLaw (1 / 4)) T)] [DecidableEq (RHist (cutLaw (1 / 4)) T)],
      ∃ z a, VoteEq (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
          canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4)) yearD (1 / 10000)
          fun _ => c) plain z a ∧
        (∀ n, (∃ k, (reachTree (cutLaw (1 / 4)) T).par k = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
        (∀ n, FullChainAt (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
          canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4))
          (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
            canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4)) yearD (1 / 10000)
            fun _ => c) z a n) ∧
        ∀ n k, (reachTree (cutLaw (1 / 4)) T).par n = none →
          (reachTree (cutLaw (1 / 4)) T).par k = some n →
          0 < rnN (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
            canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4)) yearD (1 / 10000)
            fun _ => c) plain z n ∧
          cap (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
            canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4)) yearD (1 / 10000)
            fun _ => c) z k
          < cap (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
            canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4)) yearD (1 / 10000)
            fun _ => c) z n := by
  have hv := canonical_institutional_viability
  obtain ⟨m0, M, c, h1, h2, h3, h4, h⟩ :=
    votes_chain_from_primitives yearD_base (u := 1 / 10000) (by norm_num) 1
  have hK : (yearD.P).K0 = 64 := year_num.2
  rw [hK] at h2 h3
  refine ⟨m0, M, c, h1, h2, h3, h4, fun T _ _ => ?_⟩
  obtain ⟨z, a, e1, e2, e3⟩ := h Disturbance id canonicalInstitutionalState (raiseRule 150 200)
    (cutLaw (1 / 4)) T hv (cutLaw_nonneg quarter0 quarter1) (cutLaw_sum _) (fun n => by
      have hl : (levyAt id canonicalInstitutionalState (raiseRule 150 200) (nodeList n.1) : ℝ)
          ≤ 200 := by
        exact_mod_cast raise_le _ _
      linarith) (raise_row hv fun h s hr _ => wit_le _ hr)
  refine ⟨z, a, e1, e2, e3, fun n k hn hk => ?_⟩
  exact (capacity_falls rfl hn hk (e3 n).1).2

end CompleteLoopVoteTreeWitness

#print axioms CompleteLoopVoteTreeWitness.raise_row
#print axioms CompleteLoopVoteTreeWitness.yearD_base
#print axioms CompleteLoopVoteTreeWitness.year_start
#print axioms CompleteLoopVoteTreeWitness.capacity_falls
#print axioms CompleteLoopVoteTreeWitness.votes_tree_witness
