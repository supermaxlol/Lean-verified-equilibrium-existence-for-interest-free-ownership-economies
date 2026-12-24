/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopTreeRange
import CompleteLoopRepairRisk

/-!
# Production on the event tree: yearly witness and NEGATIVEs

- `yearly_tree_witness` (**PROVED**, non-vacuity): capital share `0.33`,
  compute share `0.05`, depreciation `0.08`, curvature two, patience `0.96`
  and `0.94`, both households working. A budget cut comes with chance `1/4`.
  The levy of 150 units, `0.75` per cent of output, covers a quiet date and
  not a cut, so the node after a cut is closed. The chances, the levy and the
  switch are those of `CompleteLoopRepairRisk`. Compute is scarce at the
  starting capital, so there is a rent there. `tree_from_plain` applies, with
  one range for every length of the tree.

## NEGATIVE

- `old_conditions_NEGATIVE`: on that economy no constants meet
  `CompleteLoopTree.THyp`, because income is zero at zero capital.
- `uniform_floor_NEGATIVE`: with financing closed at every node, no positive
  floor holds on trees of every length. Drops the closures from the floor.
- `full_depreciation_floor_NEGATIVE`: with `δ = 1` a closed root leaves nothing
  to its children. Drops `δ < 1`.

The numbers are an example and are not fitted to data. Rent is shown to be
positive at the root only.
-/

namespace CompleteLoopTreeRangeWitness

open Finset Filter Topology
open InstitutionalAccessControl DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopJoins CompleteLoopRationed CompleteLoopOneChain CompleteLoopCapitalRange
  CompleteLoopTree CompleteLoopTreeEconomy CompleteLoopTreeRange CompleteLoopRepairRisk
  CompleteLoopComputeRent

/-! ## Yearly numbers with scarce compute -/

/-- The yearly numbers of `ordP`, with compute capacity `1/4`. -/
noncomputable def scarceP : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { ordP with cap := fun _ => 1 / 4 }

theorem scarceP_regular : Regular scarceP :=
  { ordP_regular with
    cap_nonneg := fun _ => by norm_num [scarceP]
    cap_pos := by norm_num [scarceP] }

/-- **The yearly economy**: capital share `0.33`, compute share `0.05`,
depreciation `0.08`, curvature two, patience `0.96` and `0.94`, labour split
evenly, rationed output. -/
noncomputable def yearE : Econ (Fin 2) (Fin 1) (Fin 1) where
  P := scarceP
  σ := fun _ => 2
  ℓ := fun _ => 1 / 2
  Y := outR scarceP
  lam := fun _ => 0
  shi := 0

theorem yearE_plain : Plain yearE (1 / 50) where
  reg := scarceP_regular
  out := rfl
  δ_pos := by norm_num [yearE, scarceP, ordP]
  β_lt_one := fun j => by fin_cases j <;> norm_num [yearE, scarceP, ordP]
  σ_pos := fun _ => by norm_num [yearE]
  σ_ne_one := fun _ => by norm_num [yearE]
  ℓ_nonneg := fun _ => by norm_num [yearE]
  ℓ_sum := by simp [yearE]
  lam_nonneg := fun _ => le_rfl
  lam_le := fun _ => by norm_num [yearE]
  levy := by norm_num [yearE, scarceP, ordP]

/-- Compute is scarce at the starting capital, so the owners of capital earn a rent there. -/
theorem yearE_rent : 0 < rent yearE.P yearE.P.K0 := by
  have hP := scarceP_regular
  have hK : (0 : ℝ) < 64 := by norm_num
  show 0 < rent scarceP 64
  rw [(clearing_at hP hK).2.2.2.2]
  intro hle
  have hc : ∑ j, scarceP.cap j = 1 / 4 := by simp [scarceP]
  rw [hc] at hle
  have hD := computeAt_pos hP hK
  have hf := demand_foc hP hK
  have hb : bse scarceP 64 = 16 * (64 : ℝ) ^ (33 / 100 : ℝ) := by
    unfold bse FirmOptimalComputeDemand.base
    simp [scarceP, ordP, witY]
  have hu : uc scarceP = 4 := by
    simp [uc, JointComputeFactorChoice.unitCost, scarceP, ordP, witY]
  have hg : scarceP.γ = 1 / 20 := rfl
  rw [hb, hu, hg] at hf
  have h1 : (14 / 5 : ℝ) ≤ (64 : ℝ) ^ (33 / 100 : ℝ) := by
    have h2 : (14 / 5 : ℝ) = ((14 / 5 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2]
    exact le_trans (Real.rpow_le_rpow (by norm_num) (by norm_num : ((14 / 5 : ℝ) ^ (4 : ℕ)) ≤ 64)
      (by norm_num)) (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have h3 : computeAt scarceP 64 ^ (1 - 1 / 20 : ℝ) ≤ 1 / 2 := by
    calc computeAt scarceP 64 ^ (1 - 1 / 20 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 - 1 / 20 : ℝ) :=
          Real.rpow_le_rpow hD.le hle (by norm_num)
      _ ≤ (1 / 4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  linarith

/-! ## The institution's shocks, levy and closures on the tree -/

/-- `true` cuts the institution's budget, `false` leaves it alone. -/
def shock (b : Bool) : Disturbance := if b then Disturbance.budgetCut else Disturbance.none

/-- A cut has chance `1/4` after every history. -/
noncomputable def cutP (_ : List Bool) (b : Bool) : ℝ := if b then 1 / 4 else 3 / 4

/-- A levy of 150 at every history. It covers a quiet date and not a cut. -/
def flatLevy : LevyRule Bool := fun _ _ => 150

/-- The levy at a node as a share of output: 150 units cost `0.75` per cent. -/
noncomputable def yearTx (T : ℕ) (n : Hist Bool T) (K : ℝ) : ℝ :=
  uO * nodeLevy shock canonicalInstitutionalState flatLevy n * yearE.Y K

/-- The switch: closed exactly at the nodes where the last repair failed. -/
noncomputable def yearKap (T : ℕ) : Hist Bool T → ℝ :=
  nodeKappa shock canonicalInstitutionalState flatLevy

theorem year_data (T : ℕ) :
    NodeData yearE (1 / 50) (histTree Bool T) (yearTx T) (yearKap T) (nodeProb cutP) := by
  have hw : ProbWeights (prodTree yearE (rent yearE.P) (histTree Bool T) (yearTx T) (yearKap T)
      (nodeProb cutP) (fun _ c => c)) yearE.P.β (nodeProb cutP) :=
    nodeProb_weights (fun _ b => by cases b <;> norm_num [cutP]) (fun _ => by norm_num [cutP])
      rfl yearE_plain.reg.β_pos fun _ _ => rfl
  have hY : ∀ {K}, 0 < K → 0 < yearE.Y K := fun hK => outR_pos scarceP_regular hK
  have hu : ∀ n : Hist Bool T,
      uO * nodeLevy shock canonicalInstitutionalState flatLevy n = 3 / 400 := fun n => by
    show uO * ((150 : ℕ) : ℝ) = _
    norm_num [uO]
  refine ⟨hw.p_pos, hw.p_children, fun n => ?_, fun n => ?_, fun n => ?_, fun n K hK => ?_,
    fun n K hK => ?_⟩
  · unfold yearKap nodeKappa; split_ifs <;> norm_num
  · unfold yearKap nodeKappa; split_ifs <;> norm_num
  · exact continuousOn_const.mul yearE_plain.toPrim.Y_cont
  · unfold yearTx; rw [hu]; have := hY hK; positivity
  · unfold yearTx; rw [hu]; have := hY hK; nlinarith

/-- **Witness (PROVED).** At yearly numbers one range serves the tree of shock
histories of every length. Both households work, one is less patient, a
budget cut comes with chance `1/4` and closes financing, compute is scarce at
the start and its rent goes to the owners. On every tree an equilibrium
exists with positive consumption, best plans and capital in the derived
range, where the floor falls by `0.08` for each closure in a run. -/
theorem yearly_tree_witness :
    (∀ j, yearE.ℓ j = 1 / 2) ∧ yearE.P.β 1 < yearE.P.β 0 ∧ 0 < rent yearE.P yearE.P.K0 ∧
    (∀ (T : ℕ) (n : Hist Bool T) (hn : n.1.val < T), n.1.val = 0 →
      yearKap T n = 1 ∧ yearKap T (child n hn true) = 0 ∧ yearKap T (child n hn false) = 1) ∧
    ∃ m M, 0 < m ∧ m ≤ 64 ∧ 64 ≤ M ∧ ∀ T,
      TreeSolved yearE (rent yearE.P) (histTree Bool T) (yearTx T) (yearKap T) (nodeProb cutP)
        (lowK yearE (histTree Bool T) (yearKap T) m) M := by
  have hv := canonical_institutional_viability
  refine ⟨fun _ => rfl, ?_, yearE_rent, fun T n hn h0 => ?_, ?_⟩
  · show (47 / 50 : ℝ) < 24 / 25; norm_num
  · obtain ⟨⟨t, ht⟩, v⟩ := n
    obtain rfl : t = 0 := h0
    have hl : nodeList (⟨⟨0, ht⟩, v⟩ : Hist Bool T) = [] :=
      List.length_eq_zero_iff.1 (nodeList_length _)
    refine ⟨ite_eq_left ?_, (nodeKappa_child hv _ hn true).trans ?_,
      (nodeKappa_child hv _ hn false).trans ?_⟩
    · unfold NodeOpen; rw [hl]; exact viable_open hv
    · rw [hl]
      exact ite_eq_right (show ¬ repairCost (stateAt shock canonicalInstitutionalState flatLevy [])
        (shock true) ≤ 150 by decide)
    · rw [hl]
      exact ite_eq_left (show repairCost (stateAt shock canonicalInstitutionalState flatLevy [])
        (shock false) ≤ 150 by decide)
  · obtain ⟨m, M, h1, h2, h3, h⟩ := tree_from_plain yearE_plain
      (by norm_num [yearE, scarceP, ordP]) (fun _ => by norm_num [yearE])
      (fun _ => by norm_num [yearE])
    exact ⟨m, M, h1, h2, h3, fun T => h _ _ _ _ _ (year_data T)⟩

/-! ## NEGATIVEs -/

/-- **NEGATIVE for the assumed conditions.** On the yearly economy no choice of
constants meets `CompleteLoopTree.THyp`, whatever the utility: income is zero
at zero capital, and `THyp` asks for income above zero on all of `[0, M]`. -/
theorem old_conditions_NEGATIVE (T : ℕ) (ut : Fin 2 → ℝ → ℝ) (M δ Λ ybar Rb Yb : ℝ) :
    ¬ THyp (prodTree yearE (rent yearE.P) (histTree Bool T) (yearTx T) (yearKap T)
      (nodeProb cutP) ut) M δ Λ ybar Rb Yb := by
  intro H
  have hY : yearE.Y 0 = 0 := by
    show min (outY scarceP 0) (capY scarceP 0) = 0
    have hb : FirmOptimalComputeDemand.base scarceP.A scarceP.α scarceP.γ 0 scarceP.Lbar = 0 := by
      unfold FirmOptimalComputeDemand.base
      rw [Real.zero_rpow (by norm_num [scarceP, ordP])]; ring
    unfold outY capY bse
    rw [hb]; simp
  let n : Hist Bool T := ⟨⟨0, Nat.succ_pos T⟩, Fin.elim0⟩
  have h1 := H.y_ge 0 n 0 le_rfl (le_trans H.K0_nonneg H.K0_le)
  have h2 : (prodTree yearE (rent yearE.P) (histTree Bool T) (yearTx T) (yearKap T)
      (nodeProb cutP) ut).y 0 n 0 = 0 := by
    show yearE.ℓ 0 * ((1 - yearE.P.α - yearE.P.γ) * yearE.Y 0
      - uO * _ * yearE.Y 0) = 0
    rw [hY]; ring
  rw [h2] at h1
  linarith [H.ybar_pos]

section Closed

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- With financing closed at every node, capital only wears out. -/
theorem closed_decay {E : Econ I κ J} {rn : ℝ → ℝ} {T : ℕ} {tx : Hist Bool T → ℝ → ℝ}
    {pr : Hist Bool T → ℝ} {ut : I → ℝ → ℝ} (hx : ∑ j, E.P.x0 j = 1) (hδ : E.P.δ ≤ 1)
    {S : Hist Bool T → ℝ} {a : I → Hist Bool T → ℝ}
    (h : TreeEq (prodTree E rn (histTree Bool T) tx (fun _ => 0) pr ut) S a) (n : Hist Bool T) :
    Kof (prodTree E rn (histTree Bool T) tx (fun _ => 0) pr ut) S n
      ≤ (1 - E.P.δ) ^ n.1.val * E.P.K0 := by
  refine Tree.induction (histTree Bool T)
    (fun n => Kof (prodTree E rn (histTree Bool T) tx (fun _ => 0) pr ut) S n
      ≤ (1 - E.P.δ) ^ n.1.val * E.P.K0) (fun n hn => ?_) (fun n i hni ih => ?_) n
  · have h0 : n.1.val = 0 := (histTree Bool T).rank_root n hn
    have e : Kof (prodTree E rn (histTree Bool T) tx (fun _ => 0) pr ut) S n = E.P.K0 := by
      unfold Kof
      rw [show (prodTree E rn (histTree Bool T) tx (fun _ => 0) pr ut).tr.par n = none from hn]
      rfl
    rw [e, h0, pow_zero, one_mul]
  · have hr : n.1.val = i.1.val + 1 := (histTree Bool T).rank_par n i hni
    have e : Kof (prodTree E rn (histTree Bool T) tx (fun _ => 0) pr ut) S n = S i := by
      unfold Kof
      rw [show (prodTree E rn (histTree Bool T) tx (fun _ => 0) pr ut).tr.par n = some i from hni]
    rw [e, hr, pow_succ]
    have h1 := closed_capital hx h (n := i) rfl
    have h2 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - E.P.δ)
    linarith

/-- **NEGATIVE: one floor for every node.** With financing closed at every
node, no positive floor holds on trees of every length, in any equilibrium of
any such economy with some depreciation. So a floor has to fall with the run
of closures, as `lowK` does. -/
theorem uniform_floor_NEGATIVE (E : Econ I κ J) (rn : ℝ → ℝ) (hx : ∑ j, E.P.x0 j = 1)
    (hδ0 : 0 < E.P.δ) (hδ : E.P.δ ≤ 1) {c : ℝ} (hc : 0 < c) :
    ∃ T, ∀ (tx : Hist Bool T → ℝ → ℝ) (pr : Hist Bool T → ℝ) (ut : I → ℝ → ℝ)
      (S : Hist Bool T → ℝ) (a : I → Hist Bool T → ℝ),
      TreeEq (prodTree E rn (histTree Bool T) tx (fun _ => 0) pr ut) S a →
      ∃ n, Kof (prodTree E rn (histTree Bool T) tx (fun _ => 0) pr ut) S n < c := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - E.P.δ)
    (by linarith)).mul_const E.P.K0
  rw [zero_mul] at ht
  obtain ⟨T, hT⟩ := (ht.eventually_lt_const hc).exists
  refine ⟨T, fun tx pr ut S a h => ⟨⟨⟨T, Nat.lt_succ_self T⟩, fun _ => true⟩, ?_⟩⟩
  exact lt_of_le_of_lt (closed_decay hx hδ h _) hT

/-- **NEGATIVE: full depreciation.** With `δ = 1` a closed root leaves nothing
to its children, so no positive floor holds there. -/
theorem full_depreciation_floor_NEGATIVE (E : Econ I κ J) (rn : ℝ → ℝ) (hx : ∑ j, E.P.x0 j = 1)
    (hδ : E.P.δ = 1) (tx : Hist Bool 1 → ℝ → ℝ) (pr : Hist Bool 1 → ℝ) (ut : I → ℝ → ℝ)
    (S : Hist Bool 1 → ℝ) (a : I → Hist Bool 1 → ℝ)
    (h : TreeEq (prodTree E rn (histTree Bool 1) tx (fun _ => 0) pr ut) S a) :
    ∃ n, Kof (prodTree E rn (histTree Bool 1) tx (fun _ => 0) pr ut) S n ≤ 0 := by
  refine ⟨⟨⟨1, by norm_num⟩, fun _ => true⟩, le_trans (closed_decay hx hδ.le h _) ?_⟩
  simp [hδ]

end Closed

end CompleteLoopTreeRangeWitness

#print axioms CompleteLoopTreeRangeWitness.scarceP_regular
#print axioms CompleteLoopTreeRangeWitness.yearE_plain
#print axioms CompleteLoopTreeRangeWitness.yearE_rent
#print axioms CompleteLoopTreeRangeWitness.year_data
#print axioms CompleteLoopTreeRangeWitness.yearly_tree_witness
#print axioms CompleteLoopTreeRangeWitness.old_conditions_NEGATIVE
#print axioms CompleteLoopTreeRangeWitness.closed_decay
#print axioms CompleteLoopTreeRangeWitness.uniform_floor_NEGATIVE
#print axioms CompleteLoopTreeRangeWitness.full_depreciation_floor_NEGATIVE
