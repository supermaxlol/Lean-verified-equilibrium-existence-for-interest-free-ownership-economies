/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopTreeRangeInfinite
import CompleteLoopTreeRangeWitness

/-!
# No last date: yearly witness and NEGATIVE

- `stI_inv`, `kapI_ich` (**PROVED**): with the levy of 150 a budget cut closes
  financing after every history, and the next quiet date reopens it after
  every history, also after several cuts in a row.
- `yearly_infinite_witness` (**PROVED**, non-vacuity): the yearly economy of
  `CompleteLoopTreeRangeWitness` on the infinite tree, a cut with chance `1/4`
  after every history. The growth condition holds, the economy meets `IHyp`,
  and every cut economy has an equilibrium in the band.

## NEGATIVE

- `closed_for_good_NEGATIVE`: drop the limit on closures. With financing
  closed at every node and curvature four, all else at yearly numbers, every
  household's discounted utility falls below every bound along every path that
  clears with no borrowing and positive consumption. `steep_not_rare`: the
  growth condition fails there.
- `only_rare_dropped_NEGATIVE`: the same on the witness's tree, with every
  other condition of `infinite_from_plain` stated and met. Only `ClosureRare`
  fails.

The numbers are an example and are not fitted to data.
-/

namespace CompleteLoopTreeRangeInfiniteWitness

open Finset Filter Topology
open InstitutionalAccessControl DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopJoins CompleteLoopRationed CompleteLoopOneChain CompleteLoopCapitalRange
  CompleteLoopTree CompleteLoopTreeEconomy CompleteLoopTreeRange CompleteLoopTreeInf
  CompleteLoopRepairRisk CompleteLoopTreeRangeInfinite CompleteLoopTreeRangeWitness
  CrraGeneralSigma

/-! ## The institution on the infinite tree -/

/-- A history as a list, newest shock first. -/
def ilist (n : IHist Bool) : List Bool := (List.ofFn n.2).reverse

theorem ilist_ich (n : IHist Bool) (s : Bool) : ilist (ich n s) = s :: ilist n := by
  unfold ilist ich
  simp only
  rw [List.ofFn_succ_last]
  simp

/-- The institution's state after a history, with the levy of 150. -/
def stI (h : List Bool) : InstitutionalState :=
  stateAt shock canonicalInstitutionalState flatLevy h

/-- After every history the administrative cost is 100 and at least 50 units are left. -/
theorem stI_inv : ∀ h, adminCost (stI h) = 100 ∧ 50 ≤ (stI h).budget
  | [] => by decide
  | s :: h => by
      obtain ⟨h1, h2⟩ := stI_inv h
      have e : stI (s :: h) = riskStep canonicalInstitutionalState (stI h) 150 (shock s) := rfl
      rw [e, adminCost_riskStep, budget_riskStep, adminCost_disturbed]
      cases s
      · rw [ite_eq_right (show shock false ≠ Disturbance.costSurge by decide), h1]
        show 100 = 100 ∧ 50 ≤ (stI h).budget + 150 - 100
        omega
      · rw [ite_eq_right (show shock true ≠ Disturbance.costSurge by decide), h1]
        show 100 = 100 ∧ 50 ≤ 0 + 150 - 100
        omega

open Classical in
/-- The switch on the infinite tree: one where financing is open. -/
noncomputable def kapI (n : IHist Bool) : ℝ := if FinancingOpen (stI (ilist n)) then 1 else 0

/-- The levy at a node as a share of output. -/
noncomputable def txI (n : IHist Bool) (K : ℝ) : ℝ :=
  uO * flatLevy (ilist n) (stI (ilist n)) * yearE.Y K

/-- The chance of a history. -/
noncomputable def pI (n : IHist Bool) : ℝ := histProb cutP (ilist n)

/-- **A cut always closes financing, and the next quiet date always reopens it.** -/
theorem kapI_ich (n : IHist Bool) : kapI (ich n true) = 0 ∧ kapI (ich n false) = 1 := by
  obtain ⟨h1, h2⟩ := stI_inv (ilist n)
  have hv := canonical_institutional_viability
  have key : ∀ s, FinancingOpen (stI (ilist (ich n s))) ↔
      repairCost (stI (ilist n)) (shock s) ≤ 150 := fun s => by
    rw [ilist_ich]
    exact (viable_cons_iff hv (ilist n) s).2
  constructor
  · refine ite_eq_right ?_
    rw [key]
    unfold repairCost
    rw [adminCost_disturbed]
    simp only [shock, disturbedState, h1, ite_true, reduceCtorEq, ite_false]
    norm_num
  · refine ite_eq_left ?_
    rw [key]
    unfold repairCost
    rw [adminCost_disturbed]
    simp only [shock, disturbedState, h1, Bool.false_eq_true, ite_false, reduceCtorEq]
    omega

theorem pI_ich (n : IHist Bool) (s : Bool) : pI (ich n s) = (if s then 1 / 4 else 3 / 4) * pI n := by
  unfold pI; rw [ilist_ich]; rfl

/-- The chance of a closure after every history is `1/4`. -/
theorem year_chance : IChance kapI pI (1 / 4) where
  p_pos := fun n => by
    have : ∀ h, 0 < histProb cutP h := fun h => by
      induction h with
      | nil => exact one_pos
      | cons s h ih => exact mul_pos (by unfold cutP; split_ifs <;> norm_num) ih
    exact this _
  p_root := fun h => by
    have : ilist ⟨0, h⟩ = [] := by simp [ilist]
    unfold pI; rw [this]; rfl
  p_sum := fun n => by
    rw [Fintype.sum_bool, pI_ich, pI_ich]
    simp only [ite_true, Bool.false_eq_true, ite_false]; ring
  close := fun n => by
    rw [Fintype.sum_bool, (kapI_ich n).1, (kapI_ich n).2, pI_ich]
    norm_num

theorem year_levy : ILevy yearE (1 / 50) txI kapI := by
  have hY : ∀ {K}, 0 < K → 0 < yearE.Y K := fun hK => outR_pos scarceP_regular hK
  have hu : ∀ n, uO * flatLevy (ilist n) (stI (ilist n)) = 3 / 400 := fun n => by
    show uO * ((150 : ℕ) : ℝ) = _
    norm_num [uO]
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n K hK => ?_, fun n K hK => ?_⟩
  · unfold kapI; split_ifs <;> norm_num
  · unfold kapI; split_ifs <;> norm_num
  · exact continuousOn_const.mul yearE_plain.toPrim.Y_cont
  · unfold txI; rw [hu]; have := hY hK; positivity
  · unfold txI; rw [hu]; have := hY hK; nlinarith

theorem year_rare : ClosureRare yearE (1 / 4) := fun j => by
  have e : (1 - yearE.P.δ) ^ (1 - yearE.σ j) = 25 / 23 := by
    show (1 - 2 / 25 : ℝ) ^ (1 - (2 : ℝ)) = _
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
  rw [e]
  fin_cases j <;> norm_num [yearE, scarceP, ordP]

/-- **Witness with no last date (PROVED).** At yearly numbers, on the infinite
tree: a cut comes with chance `1/4` after every history, always closes
financing, and the next quiet date reopens it. The growth condition holds,
the economy meets `IHyp`, and the economy cut at any date has an equilibrium
in one band, node by node. -/
theorem yearly_infinite_witness :
    (∀ n, kapI (ich n true) = 0 ∧ kapI (ich n false) = 1) ∧ ClosureRare yearE (1 / 4) ∧
    0 < rent yearE.P yearE.P.K0 ∧
    ∃ m M, 0 < m ∧ m ≤ 64 ∧ 64 ≤ M ∧
      IHyp (prodTree yearE (rent yearE.P) (itree Bool) txI kapI pI (fun j => crraE (yearE.σ j)))
        (lowK yearE (itree Bool) kapI m) (fun _ => M) (wageLow yearE (1 / 50) m kapI)
        (topU yearE.σ) ∧
      ∀ T d0, 0 < d0 → ∃ d, 0 < d ∧ d ≤ d0 ∧ ∃ Sp a,
        FinEq (prodTree yearE (rent yearE.P) (itree Bool) txI kapI pI
          (fun j => crraE (yearE.σ j))) T d Sp a ∧
        ∀ n, Kof (trunc (prodTree yearE (rent yearE.P) (itree Bool) txI kapI pI
            (fun j => crraE (yearE.σ j))) T d) Sp n
          ∈ Set.Icc (lowK yearE (itree Bool) kapI m (emb T n)) M := by
  refine ⟨kapI_ich, year_rare, yearE_rent, ?_⟩
  obtain ⟨m, M, h1, h2, h3, h⟩ := infinite_from_plain (S := Bool) yearE_plain
    (by norm_num [yearE, scarceP, ordP]) (fun _ => by norm_num [yearE])
    (fun _ => by norm_num [yearE])
  obtain ⟨h4, h5⟩ := h txI kapI pI (1 / 4) year_chance year_levy (by norm_num) (by norm_num) year_rare
  exact ⟨m, M, h1, h2, h3, h4, h5⟩

/-! ## NEGATIVE: closures for good -/

theorem yearY_zero : yearE.Y 0 = 0 := by
  show min (outY scarceP 0) (capY scarceP 0) = 0
  have hb : FirmOptimalComputeDemand.base scarceP.A scarceP.α scarceP.γ 0 scarceP.Lbar = 0 := by
    unfold FirmOptimalComputeDemand.base
    rw [Real.zero_rpow (by norm_num [scarceP, ordP])]; ring
  unfold outY capY bse
  rw [hb]; simp

/-- The yearly economy with curvature four. -/
noncomputable def steepE : Econ (Fin 2) (Fin 1) (Fin 1) := { yearE with σ := fun _ => 4 }

/-- With closures certain the growth condition fails here. -/
theorem steep_not_rare : ¬ ClosureRare steepE 1 := fun h => by
  have h0 := h 0
  have e : (1 - steepE.P.δ) ^ (1 - steepE.σ 0) = (25 / 23) ^ 3 := by
    show (1 - 2 / 25 : ℝ) ^ (1 - (4 : ℝ)) = _
    rw [show (1 : ℝ) - 4 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  rw [e] at h0
  norm_num [steepE, yearE, scarceP, ordP] at h0

section Decay

variable {S : Type*} {tx : IHist S → ℝ → ℝ} {p : IHist S → ℝ} {Sp : IHist S → ℝ}
  {a : Fin 2 → IHist S → ℝ}

/-- The economy with financing closed at every node. -/
noncomputable def shutE (tx : IHist S → ℝ → ℝ) (p : IHist S → ℝ) : TreeEcon (IHist S) (Fin 2) :=
  prodTree steepE (rent steepE.P) (itree S) tx (fun _ => 0) p (fun j => crraE (steepE.σ j))

theorem shut_total (hcl : ∀ n, Sp n = ∑ j, a j n) (n : IHist S) :
    ∑ j, ain (shutE tx p) j (a j) n = Kof (shutE tx p) Sp n := by
  unfold ain Kof
  rcases (shutE tx p).tr.par n with _ | i
  · show ∑ j, steepE.P.x0 j * steepE.P.K0 = steepE.P.K0
    rw [← sum_mul, show ∑ j, steepE.P.x0 j = 1 from scarceP_regular.x0_sum, one_mul]
  · exact (hcl i).symm

/-- Capital wears out at every date. -/
theorem shut_decay (hf : ∀ j, Feasible (shutE tx p) Sp j (a j)) (hcl : ∀ n, Sp n = ∑ j, a j n)
    (n : IHist S) : Kof (shutE tx p) Sp n ≤ 64 * (23 / 25) ^ n.1 := by
  refine Tree.induction (itree S) (fun n => Kof (shutE tx p) Sp n ≤ 64 * (23 / 25) ^ n.1)
    (fun n hn => ?_) (fun n i hni ih => ?_) n
  · have h0 : n.1 = 0 := (itree S).rank_root n hn
    have e : Kof (shutE tx p) Sp n = 64 := by
      unfold Kof
      rw [show (shutE tx p).tr.par n = none from hn]; rfl
    rw [e, h0]; norm_num
  · have hr : n.1 = i.1 + 1 := (itree S).rank_par n i hni
    have e : Kof (shutE tx p) Sp n = Sp i := by
      unfold Kof
      rw [show (shutE tx p).tr.par n = some i from hni]
    have h1 : Sp i ≤ 23 / 25 * Kof (shutE tx p) Sp i := by
      rw [hcl i, ← shut_total (tx := tx) (p := p) hcl i, mul_sum]
      refine sum_le_sum fun j _ => ?_
      have h2 := ((hf j i).2).trans (min_le_left _ _)
      have h3 : (shutE tx p).κ i = 0 := rfl
      have h4 : (shutE tx p).dep = 2 / 25 := rfl
      rw [h3, h4] at h2
      linarith
    rw [e, hr, pow_succ]
    linarith

/-- Consumption is at most a constant times `(0.92 ^ 0.33) ^ t`. -/
theorem shut_cns (htx : ∀ n K, 0 ≤ K → 0 ≤ tx n K) (hf : ∀ j, Feasible (shutE tx p) Sp j (a j))
    (hcl : ∀ n, Sp n = ∑ j, a j n) {j : Fin 2} {n : IHist S}
    (hpos : 0 < cnsA (shutE tx p) Sp j (a j) n) :
    cnsA (shutE tx p) Sp j (a j) n ≤ 1088 * ((23 / 25 : ℝ) ^ (33 / 100 : ℝ)) ^ n.1 := by
  have hx0 : ∀ i, 0 ≤ ain (shutE tx p) i (a i) n := fun i => by
    unfold ain
    rcases (shutE tx p).tr.par n with _ | k
    · exact mul_nonneg (scarceP_regular.x0_pos i).le scarceP_regular.K0_pos.le
    · exact (hf i k).1
  have hsum := shut_total (tx := tx) (p := p) hcl n
  set K := Kof (shutE tx p) Sp n with hK
  have hxK : ain (shutE tx p) j (a j) n ≤ K := by
    rw [← hsum]
    exact single_le_sum (f := fun i => ain (shutE tx p) i (a i) n) (fun i _ => hx0 i) (mem_univ j)
  have hc : cnsA (shutE tx p) Sp j (a j) n ≤ retN steepE (rent steepE.P) K
      * ain (shutE tx p) j (a j) n + 1 / 2 * ((1 - steepE.P.α - steepE.P.γ) * steepE.Y K - tx n K) := by
    have := (hf j n).1
    show VA (shutE tx p) Sp j (a j) n - a j n ≤ _
    have e : VA (shutE tx p) Sp j (a j) n = retN steepE (rent steepE.P) K
      * ain (shutE tx p) j (a j) n
      + 1 / 2 * ((1 - steepE.P.α - steepE.P.γ) * steepE.Y K - tx n K) := rfl
    linarith
  have hP := scarceP_regular
  have hKd := shut_decay hf hcl n
  rw [← hK] at hKd
  have hK0 : 0 ≤ K := by rw [← hsum]; exact sum_nonneg fun i _ => hx0 i
  rcases hK0.eq_or_lt with h0 | hKp
  · -- no capital, no output and no consumption
    exfalso
    have hY : steepE.Y 0 = 0 := yearY_zero
    have h1 : ain (shutE tx p) j (a j) n = 0 := le_antisymm (by rw [h0]; exact hxK) (hx0 j)
    rw [← h0, h1, hY] at hc
    linarith [htx n 0 le_rfl]
  have hYb : steepE.Y K ≤ 16 * K ^ (33 / 100 : ℝ) := by
    refine le_trans (min_le_right _ _) ?_
    show bse scarceP K * capTot scarceP ^ scarceP.γ ≤ _
    have hb : bse scarceP K = 16 * K ^ (33 / 100 : ℝ) := by
      unfold bse FirmOptimalComputeDemand.base
      simp [scarceP, ordP, witY]
    have hct : capTot scarceP = 1 / 4 := by simp [capTot, scarceP]
    rw [hb, hct]
    have : (1 / 4 : ℝ) ^ scarceP.γ ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) hP.γ_pos.le
    have h2 := Real.rpow_pos_of_pos hKp (33 / 100 : ℝ)
    nlinarith
  have hαγ : scarceP.α + scarceP.γ < 1 := by norm_num [scarceP, ordP]
  have hR : retN steepE (rent steepE.P) K * K ≤ (33 / 100 + 1 / 20) * steepE.Y K + K := by
    have h1 : retN steepE (rent steepE.P) K * K
        = 33 / 100 * steepE.Y K + (1 - 2 / 25) * K + rent scarceP K :=
      div_mul_cancel₀ _ hKp.ne'
    have h2 : rent scarceP K ≤ 1 / 20 * steepE.Y K := CompleteLoopComputeRent.rent_le hP hαγ hKp
    linarith
  have hY0 : 0 < steepE.Y K := outR_pos hP hKp
  have hRn : 0 ≤ retN steepE (rent steepE.P) K := by
    refine div_nonneg (add_nonneg (add_nonneg ?_ ?_)
      (CompleteLoopComputeRent.rent_nonneg hP hαγ hKp)) hKp.le
    · exact mul_nonneg hP.α_pos.le hY0.le
    · exact mul_nonneg (by linarith [hP.δ_le_one] : 0 ≤ 1 - scarceP.δ) hKp.le
  have h1 := mul_le_mul_of_nonneg_left hxK hRn
  have h2 := htx n K hKp.le
  have h3 : (1 - steepE.P.α - steepE.P.γ) = 31 / 50 := by norm_num [steepE, yearE, scarceP, ordP]
  rw [h3] at hc
  -- both parts are powers of the decay
  set g : ℝ := (23 / 25 : ℝ) ^ n.1 with hg
  have hg0 : 0 < g := by positivity
  have hg1 : g ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hgp : ((23 / 25 : ℝ) ^ (33 / 100 : ℝ)) ^ n.1 = g ^ (33 / 100 : ℝ) := by
    rw [hg, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have h4 : g ≤ g ^ (33 / 100 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hg0 hg1 (by norm_num : (33 / 100 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have h5 : K ^ (33 / 100 : ℝ) ≤ 64 * g ^ (33 / 100 : ℝ) := by
    refine le_trans (Real.rpow_le_rpow hKp.le hKd (by norm_num)) ?_
    rw [Real.mul_rpow (by norm_num) hg0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hg0.le _)
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 64)
      (by norm_num : (33 / 100 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  rw [hgp]
  linarith

/-- **NEGATIVE (closures for good).** Financing is closed at every node and
curvature is four, all else at yearly numbers. Then along every path of
capital and plans that clears, with no borrowing and positive consumption,
every household's discounted utility falls below every bound. So with no
last date there is nothing to compare, and some limit on closures is
needed. -/
theorem closed_for_good_NEGATIVE [Fintype S] {kap : IHist S → ℝ} {q : ℝ} (H : IChance kap p q)
    (htx : ∀ n K, 0 ≤ K → 0 ≤ tx n K) (hf : ∀ j, Feasible (shutE tx p) Sp j (a j))
    (hcl : ∀ n, Sp n = ∑ j, a j n) (hpos : ∀ j n, 0 < cnsA (shutE tx p) Sp j (a j) n)
    (j : Fin 2) (L : ℝ) : ∃ N, valN (shutE tx p) Sp j (a j) N < L := by
  set h : ℝ := (23 / 25 : ℝ) ^ (33 / 100 : ℝ) with hh
  have hh0 : 0 < h := Real.rpow_pos_of_pos (by norm_num) _
  set b := steepE.P.β j with hb
  have hb0 : 0 < b := scarceP_regular.β_pos j
  have hb1 : b < 1 := by rw [hb]; fin_cases j <;> norm_num [steepE, yearE, scarceP, ordP]
  have hb2 : 47 / 50 ≤ b := by rw [hb]; fin_cases j <;> norm_num [steepE, yearE, scarceP, ordP]
  -- `h ^ 3 ≤ 0.94`
  have hh3 : h ^ 3 ≤ b := by
    refine le_trans ?_ hb2
    have h1 : h ^ 3 ≤ (23 / 25 : ℝ) ^ (3 / 4 : ℝ) := by
      rw [hh, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : (47 / 50 : ℝ) = ((47 / 50 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h3 : (23 / 25 : ℝ) ^ (3 / 4 : ℝ) = ((23 / 25 : ℝ) ^ (3 : ℕ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2]
    refine le_trans h1 ?_
    rw [h3]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  set D : ℝ := (1088 ^ 3)⁻¹ with hD
  have hD0 : 0 < D := by positivity
  -- one date
  have hdat : ∀ t, dat t (fun n => (shutE tx p).π j n
      * (shutE tx p).u j (cnsA (shutE tx p) Sp j (a j) n)) ≤ (b ^ t - D) / 3 := fun t => by
    have h1 : dat t (fun n => (b ^ t - D) / 3 * p n) = (b ^ t - D) / 3 := by
      rw [dat_mul, dat_p H t, mul_one]
    rw [← h1]
    refine dat_mono fun n hn => ?_
    have hp := H.p_pos n
    have hbt := pow_pos hb0 t
    have hc := shut_cns htx hf hcl (hpos j n)
    rw [hn, ← hh] at hc
    have hx : 0 < 1088 * h ^ t := by positivity
    have hu : (shutE tx p).u j (cnsA (shutE tx p) Sp j (a j) n)
        ≤ (1 - ((1088 * h ^ t) ^ 3)⁻¹) / 3 := by
      show crraE 4 _ ≤ _
      rw [crraE_eq (hpos j n)]
      refine le_trans (crra_mono (by norm_num) (by norm_num) (hpos j n) hc) (le_of_eq ?_)
      unfold crraUtility
      rw [show (1 : ℝ) - 4 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]
      push_cast; ring
    have hπ : (shutE tx p).π j n = b ^ t * p n := by
      show steepE.P.β j ^ n.1 * p n = _
      rw [hn]
    have hk : D ≤ b ^ t * ((1088 * h ^ t) ^ 3)⁻¹ := by
      rw [mul_pow, mul_inv, ← hD]
      have h2 : (h ^ t) ^ 3 ≤ b ^ t := by
        rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) hh3 t
      have h3 : 1 ≤ b ^ t * ((h ^ t) ^ 3)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
      nlinarith
    rw [hπ]
    calc b ^ t * p n * _ ≤ b ^ t * p n * ((1 - ((1088 * h ^ t) ^ 3)⁻¹) / 3) :=
          mul_le_mul_of_nonneg_left hu (mul_pos hbt hp).le
      _ = (b ^ t - b ^ t * ((1088 * h ^ t) ^ 3)⁻¹) / 3 * p n := by ring
      _ ≤ (b ^ t - D) / 3 * p n := mul_le_mul_of_nonneg_right (by linarith) hp.le
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / (1 - b) - 3 * L) / D)
  refine ⟨N, ?_⟩
  rw [div_lt_iff₀ hD0] at hN
  have hsum := sum_le_sum fun t (_ : t ∈ range N) => hdat t
  have hgeo : ∑ t ∈ range N, b ^ t ≤ 1 / (1 - b) := by
    rw [one_div, ← tsum_geometric_of_lt_one hb0.le hb1]
    exact (summable_geometric_of_lt_one hb0.le hb1).sum_le_tsum _ fun t _ => pow_nonneg hb0.le t
  rw [← sum_div, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  show dsum N _ < L
  rw [dsum_eq]
  linarith

/-- **NEGATIVE: only the growth condition is dropped.** On the infinite tree of
the witness, with curvature four and financing closed at every node, every
other condition of `infinite_from_plain` holds with `q = 1`. `ClosureRare`
fails, and every household's discounted utility falls below every bound. -/
theorem only_rare_dropped_NEGATIVE :
    Plain steepE (1 / 50) ∧ steepE.P.δ < 1 ∧ (∀ j, 0 < steepE.ℓ j) ∧ (∀ j, 1 < steepE.σ j) ∧
    IChance (fun _ => 0) pI 1 ∧ ILevy steepE (1 / 50) txI (fun _ => 0) ∧ ¬ ClosureRare steepE 1 ∧
    ∀ (Sp : IHist Bool → ℝ) (a : Fin 2 → IHist Bool → ℝ),
      (∀ j, Feasible (shutE txI pI) Sp j (a j)) → (∀ n, Sp n = ∑ j, a j n) →
      (∀ j n, 0 < cnsA (shutE txI pI) Sp j (a j) n) →
      ∀ j L, ∃ N, valN (shutE txI pI) Sp j (a j) N < L := by
  have hpl : Plain steepE (1 / 50) :=
    { yearE_plain with
      σ_pos := fun _ => by norm_num [steepE]
      σ_ne_one := fun _ => by norm_num [steepE] }
  have hch : IChance (fun _ => 0) pI 1 :=
    { p_pos := year_chance.p_pos
      p_root := year_chance.p_root
      p_sum := year_chance.p_sum
      close := fun n => by
        have h := year_chance.p_sum n
        rw [Fintype.sum_bool] at h ⊢
        simp only [zero_ne_one, ite_false, one_mul]
        exact h.le }
  have hlv : ILevy steepE (1 / 50) txI (fun _ => 0) :=
    { kap_nonneg := fun _ => le_rfl
      kap_le := fun _ => zero_le_one
      tx_cont := year_levy.tx_cont
      tx_nonneg := year_levy.tx_nonneg
      tx_le := year_levy.tx_le }
  refine ⟨hpl, by norm_num [steepE, yearE, scarceP, ordP], fun _ => by norm_num [steepE, yearE],
    fun _ => by norm_num [steepE], hch, hlv, steep_not_rare, fun Sp a hf hcl hpos j L =>
    closed_for_good_NEGATIVE hch (fun n K hK => ?_) hf hcl hpos j L⟩
  rcases hK.eq_or_lt with h0 | h0
  · rw [← h0]; unfold txI; rw [yearY_zero, mul_zero]
  · exact year_levy.tx_nonneg n K h0

end Decay

end CompleteLoopTreeRangeInfiniteWitness

#print axioms CompleteLoopTreeRangeInfiniteWitness.ilist_ich
#print axioms CompleteLoopTreeRangeInfiniteWitness.stI_inv
#print axioms CompleteLoopTreeRangeInfiniteWitness.kapI_ich
#print axioms CompleteLoopTreeRangeInfiniteWitness.pI_ich
#print axioms CompleteLoopTreeRangeInfiniteWitness.year_chance
#print axioms CompleteLoopTreeRangeInfiniteWitness.year_levy
#print axioms CompleteLoopTreeRangeInfiniteWitness.year_rare
#print axioms CompleteLoopTreeRangeInfiniteWitness.yearly_infinite_witness
#print axioms CompleteLoopTreeRangeInfiniteWitness.yearY_zero
#print axioms CompleteLoopTreeRangeInfiniteWitness.steep_not_rare
#print axioms CompleteLoopTreeRangeInfiniteWitness.shut_total
#print axioms CompleteLoopTreeRangeInfiniteWitness.shut_decay
#print axioms CompleteLoopTreeRangeInfiniteWitness.shut_cns
#print axioms CompleteLoopTreeRangeInfiniteWitness.closed_for_good_NEGATIVE
#print axioms CompleteLoopTreeRangeInfiniteWitness.only_rare_dropped_NEGATIVE
