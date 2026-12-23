/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopTreeInfinite

/-!
# The limit on the infinite tree for a family of economies

Work in progress.
-/

namespace CompleteLoopTreeFamily

open CompleteLoopTree CompleteLoopTreeInf Filter Topology
open Finset (range Ico)

variable {S I V : Type*}

/-- **An economy whose return and income at a node depend on that node's
votes** `w n ∈ V` (capacity, levy split, investment share), besides capital.
Everything else is fixed. -/
structure VEcon (S I V : Type*) where
  base : TreeEcon (IHist S) I
  Rv : IHist S → V → ℝ → ℝ
  yv : I → IHist S → V → ℝ → ℝ

/-- The economy at votes `w`. -/
def VEcon.at (F : VEcon S I V) (w : IHist S → V) : TreeEcon (IHist S) I :=
  { F.base with R := fun n => F.Rv n (w n), y := fun j n => F.yv j n (w n) }

/-- **The conditions for the family.** As `IHyp`, with the votes at node `n`
in a compact box `B n` that may differ by node, and the return and income
jointly continuous in the votes and capital, with their bounds holding over
the whole box. -/
structure FHyp [Fintype S] [Fintype I] [TopologicalSpace V] (F : VEcon S I V)
    (B : IHist S → Set V) (m Mb : IHist S → ℝ) (ybar : I → IHist S → ℝ) (Λ : ℝ) : Prop where
  tree : F.base.tr = itree S
  B_compact : ∀ n, IsCompact (B n)
  π_pos : ∀ j n, 0 < F.base.π j n
  m_pos : ∀ n, 0 < m n
  R_cont : ∀ n, ContinuousOn (fun p : V × ℝ => F.Rv n p.1 p.2) (B n ×ˢ Set.Icc (m n) (Mb n))
  y_cont : ∀ j n, ContinuousOn (fun p : V × ℝ => F.yv j n p.1 p.2) (B n ×ˢ Set.Icc (m n) (Mb n))
  R_nonneg : ∀ n w K, w ∈ B n → K ∈ Set.Icc (m n) (Mb n) → 0 ≤ F.Rv n w K
  y_ge : ∀ j n w K, w ∈ B n → K ∈ Set.Icc (m n) (Mb n) → ybar j n ≤ F.yv j n w K
  ybar_pos : ∀ j n, 0 < ybar j n
  F0_nonneg : ∀ j, 0 ≤ F.base.F0 j
  F0_sum : ∑ j, F.base.F0 j = F.base.K0
  κ_nonneg : ∀ n, 0 ≤ F.base.κ n
  κ_le : ∀ n, F.base.κ n ≤ 1
  dep_nonneg : 0 ≤ F.base.dep
  dep_le : F.base.dep ≤ 1
  Λ_nonneg : 0 ≤ Λ
  u_le : ∀ j c, F.base.u j c ≤ Λ
  u_cont : ∀ j, ContinuousOn (F.base.u j) (Set.Ioi 0)
  u_mono : ∀ j, MonotoneOn (F.base.u j) (Set.Ioi 0)
  low : ∀ j (L : ℝ), ∃ ε > 0, ∀ c, 0 < c → L ≤ F.base.u j c → ε ≤ c
  π_sum : ∀ j, ∃ P, Tendsto (fun N => dsum N (F.base.π j)) atTop (𝓝 P)
  u_sum : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n => F.base.π j n * |F.base.u j (ybar j n)|)
    atTop (𝓝 Q)

section Hyp

variable [Fintype S] [Fintype I] [TopologicalSpace V] {F : VEcon S I V} {B : IHist S → Set V}
  {m Mb : IHist S → ℝ} {ybar : I → IHist S → ℝ} {Λ : ℝ}

/-- **At votes in the box, the economy meets `IHyp`.** -/
theorem FHyp.ihyp (H : FHyp F B m Mb ybar Λ) {w : IHist S → V} (hw : ∀ n, w n ∈ B n) :
    IHyp (F.at w) m Mb ybar Λ where
  tree := H.tree
  π_pos := H.π_pos
  m_pos := H.m_pos
  R_cont := fun n => (H.R_cont n).comp (f := fun K : ℝ => (w n, K))
    (Continuous.continuousOn (by fun_prop)) fun K hK => ⟨hw n, hK⟩
  y_cont := fun j n => (H.y_cont j n).comp (f := fun K : ℝ => (w n, K))
    (Continuous.continuousOn (by fun_prop)) fun K hK => ⟨hw n, hK⟩
  R_nonneg := fun n K hK => H.R_nonneg n (w n) K (hw n) hK
  y_ge := fun j n K hK => H.y_ge j n (w n) K (hw n) hK
  ybar_pos := H.ybar_pos
  F0_nonneg := H.F0_nonneg
  F0_sum := H.F0_sum
  κ_nonneg := H.κ_nonneg
  κ_le := H.κ_le
  dep_nonneg := H.dep_nonneg
  dep_le := H.dep_le
  Λ_nonneg := H.Λ_nonneg
  u_le := H.u_le
  u_cont := H.u_cont
  u_mono := H.u_mono
  low := H.low
  π_sum := H.π_sum
  u_sum := H.u_sum

theorem FHyp.tr (H : FHyp F B m Mb ybar Λ) (w : IHist S → V) : (F.at w).tr = itree S := H.tree

end Hyp

/-! ## The limit exists, plans and votes together -/

section Limit

variable [Fintype S] [Fintype I] [TopologicalSpace V] {F : VEcon S I V} {B : IHist S → Set V}
  {m Mb : IHist S → ℝ} {ybar : I → IHist S → ℝ} {Λ : ℝ} (H : FHyp F B m Mb ybar Λ)
  {δ : ℕ → ℝ} {Sp : ∀ T, Hist S T → ℝ} {a : ∀ T, I → Hist S T → ℝ} {v : ℕ → IHist S → V}
  (hv : ∀ T n, v T n ∈ B n)
  (hEq : ∀ T, FinEq (F.at (v T)) T (δ T) (Sp T) (a T))
  (hK : ∀ T n, Kof (trunc (F.at (v T)) T (δ T)) (Sp T) n ∈ Set.Icc (m (emb T n)) (Mb (emb T n)))

omit [TopologicalSpace V] in
include hEq in
theorem X_eqF (T : ℕ) : ext T (Sp T) = fun n => ∑ j, ext T (a T j) n := by
  funext n
  rw [← ext_sum]
  congr 1
  funext ν
  exact (hEq T).clear ν

include H hK in
theorem Kof_memF (T : ℕ) (n : IHist S) (h : n.1 ≤ T) :
    Kof F.base (ext T (Sp T)) n ∈ Set.Icc (m n) (Mb n) := by
  have := hK T (nodeT T n h)
  rwa [Kof_trunc (F.at (v T)) (H.tr _), emb_nodeT] at this

omit [TopologicalSpace V] in
include hEq in
theorem A_nonnegF (T : ℕ) (j : I) (n : IHist S) : 0 ≤ ext T (a T j) n := by
  unfold ext; split_ifs
  · exact ((hEq T).feas j _).1
  · exact le_rfl

include H hEq hK in
theorem A_leF [Nonempty S] (T : ℕ) (j : I) (n : IHist S) (h : n.1 < T) :
    ext T (a T j) n ≤ Mb (chd n) := by
  have hm := (Kof_memF H hK T (chd n) (by unfold chd; simp only; omega)).2
  have e : Kof F.base (ext T (Sp T)) (chd n) = ext T (Sp T) n := by
    unfold Kof
    rw [show F.base.tr.par (chd n) = some n by rw [H.tree]; exact ipar_chd n]
  rw [e, X_eqF hEq] at hm
  refine le_trans ?_ hm
  show _ ≤ ∑ i, ext T (a T i) n
  exact Finset.single_le_sum (fun i _ => A_nonnegF hEq T i n) (Finset.mem_univ j)

include H hv hEq hK in
/-- **Plans and votes converge at every node** along one subsequence of dates. -/
theorem limit_existsF [Nonempty S] [FirstCountableTopology V] :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (astar : I → IHist S → ℝ) (vstar : IHist S → V),
      (∀ n, vstar n ∈ B n) ∧
      (∀ j n, Tendsto (fun k => ext (φ k) (a (φ k) j) n) atTop (𝓝 (astar j n))) ∧
      (∀ n, Tendsto (fun k => v (φ k) n) atTop (𝓝 (vstar n))) := by
  set Z : ℕ → (I × IHist S → ℝ) × (IHist S → V) :=
    fun T => (fun c => if c.2.1 < T then ext T (a T c.1) c.2 else 0, v T)
  set Kset : Set ((I × IHist S → ℝ) × (IHist S → V)) :=
    (Set.pi Set.univ fun c => Set.Icc 0 (Mb (chd c.2))) ×ˢ Set.pi Set.univ B
  have hKc : IsCompact Kset :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi H.B_compact)
  have hZ : ∀ T, Z T ∈ Kset := fun T => ⟨fun c _ => by
    simp only [Z]
    split_ifs with h
    · exact ⟨A_nonnegF hEq T c.1 c.2, A_leF H hEq hK T c.1 c.2 h⟩
    · exact ⟨le_rfl, le_trans (A_nonnegF hEq (c.2.1 + 1) c.1 c.2)
        (A_leF H hEq hK _ c.1 c.2 (by omega))⟩, fun n _ => hv T n⟩
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hKc.tendsto_subseq hZ
  refine ⟨φ, hφ, fun j n => z.1 (j, n), z.2, fun n => hz.2 n (Set.mem_univ n),
    fun j n => ?_, fun n => ?_⟩
  · have hc := (((continuous_apply (j, n)).comp continuous_fst).tendsto z).comp hlim
    refine hc.congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop n.1] with k hk
    simp only [Function.comp, Z, hk, ↓reduceIte]
  · exact (((continuous_apply n).comp continuous_snd).tendsto z).comp hlim

end Limit

end CompleteLoopTreeFamily
