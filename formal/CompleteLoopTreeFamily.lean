/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopTreeInfinite

/-!
# The limit on the infinite tree for a family of economies

`CompleteLoopTreeInf.infinite_tree_equilibrium` cuts one economy at growing
dates. With votes, the return and income at a node depend on that node's
votes (capacity, levy split, investment share), which are part of each
finite equilibrium and differ with the date. This file takes a family: at
date `T` the economy `F.at (v T)` at votes `v T`, the votes at node `n` in a
compact box `B n` that may differ by node but not with `T`, and node bounds
on capital that do not depend on `T`. It reads the conditions the way the
uncertainty worker's `flat_ihyp` does: one floor per node, free of `T`.

## Results

- PROVED `FHyp.ihyp`: at votes in the box, each economy meets `IHyp`, so
  the consumption floor of `CompleteLoopTreeInf.cns_floor` applies to every
  member of the family with one floor.
- PROVED `limit_existsF`: plans and votes converge at every node along one
  subsequence of dates; the limit votes are in the box.
- PROVED `family_tree_equilibrium`: in the economy at the limit votes, the
  limit plans keep capital in the node bounds with capital equal to total
  claims; are feasible with no borrowing; keep consumption positive; catch
  up with every feasible plan with positive consumption; and have
  convergent values. The subsequence and the limits of plans and votes are
  returned, for the votes' limit.
- PROVED `family_witness`: votes that move income and differ with the date
  (`1/(T+1)` at date `T`). Thin: it is the line economy of
  `CompleteLoopTreeInf`, with satiated utility.
- NEGATIVE `unbounded_votes_NEGATIVE`: votes in `[0, ∞)` running off with
  the date have no convergent subsequence at any node.

## Gaps, named

- The finite equilibria at every date, with the votes in the box and
  capital in the node bounds, are inputs (`hEq`, `hK`, `hv`). For votes,
  `vote_equilibrium_on_tree` supplies them; the join is not done here.
- What the votes satisfy in the limit is not stated here. The plan is the
  slope form (`Slopes`, `slopes_limit` in the votes files), with each
  node's slope summed over its children only.
- Curvature above one; catching up among rival plans with positive
  consumption; no borrowing.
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
abbrev VEcon.at (F : VEcon S I V) (w : IHist S → V) : TreeEcon (IHist S) I :=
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


/-! ## The limit plan -/

section LimitPlan

set_option linter.unusedSectionVars false

variable [Fintype S] [Fintype I] [TopologicalSpace V] {F : VEcon S I V} {B : IHist S → Set V}
  {m Mb : IHist S → ℝ} {ybar : I → IHist S → ℝ} {Λ : ℝ} (H : FHyp F B m Mb ybar Λ)
  {δ : ℕ → ℝ} {Sp : ∀ T, Hist S T → ℝ} {a : ∀ T, I → Hist S T → ℝ} {v : ℕ → IHist S → V}
  (hv : ∀ T n, v T n ∈ B n) (hδ : ∀ T, 0 < δ T) (hδ0 : Tendsto δ atTop (𝓝 0))
  (hEq : ∀ T, FinEq (F.at (v T)) T (δ T) (Sp T) (a T))
  (hK : ∀ T n, Kof (trunc (F.at (v T)) T (δ T)) (Sp T) n ∈ Set.Icc (m (emb T n)) (Mb (emb T n)))
  {φ : ℕ → ℕ} (hφ : StrictMono φ) {astar : I → IHist S → ℝ} {vstar : IHist S → V}
  (hvs : ∀ n, vstar n ∈ B n)
  (hlim : ∀ j n, Tendsto (fun k => ext (φ k) (a (φ k) j) n) atTop (𝓝 (astar j n)))
  (hvlim : ∀ n, Tendsto (fun k => v (φ k) n) atTop (𝓝 (vstar n)))
include H hv hδ hδ0 hEq hK hφ hvs hlim hvlim

theorem Kof_tendF (n : IHist S) :
    Tendsto (fun k => Kof F.base (ext (φ k) (Sp (φ k))) n) atTop
      (𝓝 (Kof F.base (Xstar astar) n)) := by
  unfold Kof Xstar
  rcases F.base.tr.par n with _ | p
  · exact tendsto_const_nhds
  · have e : ∀ k, ext (φ k) (Sp (φ k)) p = ∑ j, ext (φ k) (a (φ k) j) p := fun k => by
      rw [X_eqF hEq]
    simp only [e]
    exact tendsto_finsetSum _ fun j _ => hlim j p

theorem Kof_evF (n : IHist S) :
    ∀ᶠ k in atTop, Kof F.base (ext (φ k) (Sp (φ k))) n ∈ Set.Icc (m n) (Mb n) :=
  (hφ.tendsto_atTop.eventually_ge_atTop n.1).mono fun k hk => Kof_memF H hK (φ k) n hk

theorem Kof_starF (n : IHist S) : Kof F.base (Xstar astar) n ∈ Set.Icc (m n) (Mb n) :=
  isClosed_Icc.mem_of_tendsto (Kof_tendF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim n)
    (Kof_evF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim n)

theorem Vof_tendF (j : I) (n : IHist S) {x : ℕ → ℝ} {x0 : ℝ} (hx : Tendsto x atTop (𝓝 x0)) :
    Tendsto (fun k => Vof (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j n (x k)) atTop
      (𝓝 (Vof (F.at vstar) (Xstar astar) j n x0)) := by
  have hKw : Tendsto (fun k => (v (φ k) n, Kof F.base (ext (φ k) (Sp (φ k))) n)) atTop
      (𝓝[B n ×ˢ Set.Icc (m n) (Mb n)] (vstar n, Kof F.base (Xstar astar) n)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hvlim n).prodMk_nhds (Kof_tendF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim n),
      (Kof_evF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim n).mono fun k hk => ⟨hv _ n, hk⟩⟩
  have hs : (vstar n, Kof F.base (Xstar astar) n) ∈ B n ×ˢ Set.Icc (m n) (Mb n) :=
    ⟨hvs n, Kof_starF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim n⟩
  have hR := ((H.R_cont n) _ hs).tendsto.comp hKw
  have hy := ((H.y_cont j n) _ hs).tendsto.comp hKw
  exact (hR.mul hx).add hy

theorem capOf_tendF (j : I) (n : IHist S) {x : ℕ → ℝ} {x0 : ℝ} (hx : Tendsto x atTop (𝓝 x0)) :
    Tendsto (fun k => capOf (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j n (x k)) atTop
      (𝓝 (capOf (F.at vstar) (Xstar astar) j n x0)) := by
  have hV := Vof_tendF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n hx
  exact ((tendsto_const_nhds.mul hV).add (tendsto_const_nhds.mul hx)).min hV

theorem cnsA_tendF (j : I) {pk : ℕ → IHist S → ℝ} {p : IHist S → ℝ}
    (hp : ∀ q, Tendsto (fun k => pk k q) atTop (𝓝 (p q))) (n : IHist S) :
    Tendsto (fun k => cnsA (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j (pk k) n) atTop
      (𝓝 (cnsA (F.at vstar) (Xstar astar) j p n)) :=
  (Vof_tendF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n
    (ain_tend F.base j n fun q _ => hp q)).sub (hp n)

theorem capA_tendF (j : I) {pk : ℕ → IHist S → ℝ} {p : IHist S → ℝ}
    (hp : ∀ q, Tendsto (fun k => pk k q) atTop (𝓝 (p q))) (n : IHist S) :
    Tendsto (fun k => capA (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j (pk k) n) atTop
      (𝓝 (capA (F.at vstar) (Xstar astar) j p n)) :=
  capOf_tendF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n (ain_tend F.base j n fun q _ => hp q)

theorem acl_tendF (j : I) (s : IHist S → ℝ) (n : IHist S) :
    Tendsto (fun k => acl (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j s n) atTop
      (𝓝 (acl (F.at vstar) (Xstar astar) j s n)) := by
  have e : ∀ w X n, acl (F.at w) X j s n
      = s n * capOf (F.at w) X j n (ain F.base j (acl (F.at w) X j s) n) :=
    fun w X n => acl_eq (F.at w) X j s n
  refine Tree.induction F.base.tr (fun n => Tendsto (fun k => acl (F.at (v (φ k)))
    (ext (φ k) (Sp (φ k))) j s n) atTop (𝓝 (acl (F.at vstar) (Xstar astar) j s n)))
    (fun n hn => ?_) (fun n q hnq ih => ?_) n
  · simp only [e]
    refine tendsto_const_nhds.mul (capOf_tendF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n
      (ain_tend F.base j n fun q hq => ?_))
    rw [hn] at hq; cases hq
  · simp only [e]
    refine tendsto_const_nhds.mul (capOf_tendF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n
      (ain_tend F.base j n fun q' hq => ?_))
    rw [hnq] at hq; cases hq; simpa only [e] using ih

theorem uflat_tendF (j : I) {c : ℕ → ℝ} {c0 : ℝ} (hc : Tendsto c atTop (𝓝 c0)) (hpos : 0 < c0) :
    Tendsto (fun k => F.base.u j (max (c k) (δ (φ k)))) atTop (𝓝 (F.base.u j c0)) := by
  have hm : Tendsto (fun k => max (c k) (δ (φ k))) atTop (𝓝 (max c0 0)) :=
    hc.max (hδ0.comp hφ.tendsto_atTop)
  rw [max_eq_left hpos.le] at hm
  exact ((H.u_cont j).continuousAt (Ioi_mem_nhds hpos)).tendsto.comp hm

theorem astar_nonnegF (j : I) (n : IHist S) : 0 ≤ astar j n :=
  ge_of_tendsto (hlim j n) (Eventually.of_forall fun _ => A_nonnegF hEq _ j n)

/-- **The consumption floor holds in the limit.** -/
theorem astar_floorF (j : I) (n : IHist S) :
    εf (H.ihyp hvs) j n ≤ cnsA (F.at vstar) (Xstar astar) j (astar j) n := by
  have hc := cnsA_tendF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j
    (pk := fun k => ext (φ k) (a (φ k) j)) (fun q => hlim j q) n
  refine ge_of_tendsto hc ?_
  have hδev : ∀ᶠ k in atTop, δ (φ k) < εf (H.ihyp hvs) j n :=
    (hδ0.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (εf_pos (H.ihyp hvs) j n))
  filter_upwards [hδev, hφ.tendsto_atTop.eventually_ge_atTop n.1] with k h1 h2
  have := cns_floor (H.ihyp (hv (φ k))) (hK (φ k)) (hδ (φ k)) (hEq (φ k)).opt j
    (nodeT (φ k) n h2) h1
  rw [cnsA_trunc (F.at (v (φ k))) (H.tr _)] at this
  exact this

theorem astar_posF (j : I) (n : IHist S) : 0 < cnsA (F.at vstar) (Xstar astar) j (astar j) n :=
  lt_of_lt_of_le (εf_pos (H.ihyp hvs) j n) (astar_floorF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n)

/-- **The limit plans are feasible** in the economy at the limit votes. -/
theorem astar_feasibleF (j : I) : Feasible (F.at vstar) (Xstar astar) j (astar j) := fun n => by
  refine ⟨astar_nonnegF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n, ?_⟩
  refine le_of_tendsto_of_tendsto (hlim j n)
    (capA_tendF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j (pk := fun k => ext (φ k) (a (φ k) j))
      (fun q => hlim j q) n) ?_
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop n.1] with k hk
  have := ((hEq (φ k)).feas j (nodeT (φ k) n hk)).2
  rw [capA_trunc (F.at (v (φ k))) (H.tr _)] at this
  rw [show ext (φ k) (a (φ k) j) n = a (φ k) j (nodeT (φ k) n hk) from
    ext_emb (φ k) (a (φ k) j) (nodeT (φ k) n hk)]
  exact this

theorem catch_boundF (j : I) (b : IHist S → ℝ) (hb : Feasible (F.at vstar) (Xstar astar) j b)
    (hbpos : ∀ n, 0 < cnsA (F.at vstar) (Xstar astar) j b n) (N : ℕ) :
    valN (F.at vstar) (Xstar astar) j b N ≤ valN (F.at vstar) (Xstar astar) j (astar j) N
      + (Λ * (Pw (H.ihyp hvs) j - dsum N (F.base.π j))
        + (Qw (H.ihyp hvs) j - dsum N fun n => F.base.π j n * |F.base.u j (ybar j n)|)) := by
  classical
  set s := sOf (F.at vstar) (Xstar astar) j b with hs_def
  set s' : IHist S → ℝ := fun n => if n.1 < N then s n else 0 with hs'_def
  have hs : s ∈ Frac := sOf_mem (E := F.at vstar) j hb
  have hs' : s' ∈ Frac := fun n _ => by
    simp only [hs'_def]
    split_ifs
    · exact hs n (Set.mem_univ n)
    · exact ⟨le_rfl, zero_le_one⟩
  have hb_eq : ∀ n : IHist S, n.1 < N → acl (F.at vstar) (Xstar astar) j s' n = b n := fun n hn => by
    have := acl_agree (F.at vstar) (Xstar astar) j (s := s) (s' := s') N (fun q hq => by
      rw [H.tr vstar] at hq
      simp only [hs'_def]
      simp only [show q.1 < N from hq, ↓reduceIte]) n (by rw [H.tr vstar]; exact hn)
    rw [← this]
    exact congrFun (acl_sOf (E := F.at vstar) j hb) n
  -- the heads converge
  have hGb : ∀ n : IHist S, n.1 < N → Tendsto (fun k => F.base.π j n * F.base.u j
      (max (cnsA (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j (acl (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j s') n) (δ (φ k))))
      atTop (𝓝 (F.base.π j n * F.base.u j (cnsA (F.at vstar) (Xstar astar) j b n))) := fun n hn => by
    have hc := cnsA_tendF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j
      (pk := fun k => acl (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j s') (p := acl (F.at vstar) (Xstar astar) j s')
      (fun q => acl_tendF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j s' q) n
    rw [cnsA_congr _ (H.tr _) _ j n (fun q hq => hb_eq q (by omega))] at hc
    exact tendsto_const_nhds.mul (uflat_tendF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j hc (hbpos n))
  have hGa : ∀ n : IHist S, n.1 < N → Tendsto (fun k => F.base.π j n * F.base.u j
      (max (cnsA (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j (ext (φ k) (a (φ k) j)) n) (δ (φ k))))
      atTop (𝓝 (F.base.π j n * F.base.u j (cnsA (F.at vstar) (Xstar astar) j (astar j) n))) := fun n _ => by
    have hc := cnsA_tendF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j (pk := fun k => ext (φ k) (a (φ k) j))
      (fun q => hlim j q) n
    exact tendsto_const_nhds.mul
      (uflat_tendF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j hc (astar_posF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n))
  -- the bound at each large date
  have hev : ∀ᶠ k in atTop,
      dsum N (fun n => F.base.π j n * F.base.u j (max (cnsA (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j
        (acl (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j s') n) (δ (φ k))))
        - (Qw (H.ihyp hvs) j - dsum N fun n => F.base.π j n * |F.base.u j (ybar j n)|)
      ≤ dsum N (fun n => F.base.π j n * F.base.u j (max (cnsA (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j
          (ext (φ k) (a (φ k) j)) n) (δ (φ k))))
        + Λ * (Pw (H.ihyp hvs) j - dsum N (F.base.π j)) := by
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop N] with k hk
    set T := φ k with hT
    set sT : Hist S T → ℝ := fun ν => s' (emb T ν) with hsT_def
    have hsT : sT ∈ Frac := fun ν _ => hs' _ (Set.mem_univ _)
    have hext : ext T sT = s' := funext fun n => by
      unfold ext
      split_ifs with h
      · rfl
      · simp only [hs'_def, show ¬ n.1 < N by omega, ↓reduceIte]
    set pT := acl (trunc (F.at (v T)) T (δ T)) (Sp T) j sT with hpT_def
    have hpF : Feasible (trunc (F.at (v T)) T (δ T)) (Sp T) j pT :=
      feasible_acl_gen _ _ j hsT (H.F0_nonneg j) fun ν x hx => trunc_capOf_nonneg (H.ihyp (hv T)) (hK T) j ν hx
    have hopt := (hEq T).opt j pT hpF
    rw [valA_trunc_eq (F.at (v T)) (H.tr _), valA_trunc_eq (F.at (v T)) (H.tr _), dsum_split (show N ≤ T + 1 by omega),
      dsum_split (show N ≤ T + 1 by omega)] at hopt
    have hpe : ∀ q : IHist S, q.1 ≤ T → ext T pT q = acl (F.at (v T)) (ext T (Sp T)) j s' q := fun q hq => by
      have := acl_trunc (F.at (v T)) (H.tr _) T (δ T) (Sp T) j sT (nodeT T q hq)
      rw [hext] at this
      exact (ext_emb T pT (nodeT T q hq)).trans this
    have hhead : dsum N (fun n => F.base.π j n * F.base.u j (max (cnsA (F.at (v T)) (ext T (Sp T)) j (ext T pT) n) (δ T)))
        = dsum N (fun n => F.base.π j n * F.base.u j (max (cnsA (F.at (v T)) (ext T (Sp T)) j
          (acl (F.at (v T)) (ext T (Sp T)) j s') n) (δ T))) :=
      dsum_congr fun n hn => by
        rw [cnsA_congr _ (H.tr _) _ j n (fun q hq => hpe q (by omega))]
    -- the tail of the rival plan
    have hpnn : ∀ q, 0 ≤ ext T pT q := fun q => by
      unfold ext; split_ifs
      · exact (hpF _).1
      · exact le_rfl
    have h1 : dIco N (T + 1) (fun n => -(F.base.π j n * |F.base.u j (ybar j n)|))
        ≤ dIco N (T + 1) (fun n => F.base.π j n * F.base.u j
          (max (cnsA (F.at (v T)) (ext T (Sp T)) j (ext T pT) n) (δ T))) := dIco_mono_on fun n hn1 hn2 => by
      have hz : ext T pT n = 0 := by
        rw [hpe n (by omega), acl_eq]
        simp only [hs'_def, show ¬ n.1 < N by omega, ↓reduceIte]
        ring
      have hc : ybar j n ≤ cnsA (F.at (v T)) (ext T (Sp T)) j (ext T pT) n := by
        unfold cnsA VA Vof
        rw [hz]
        have hKm : Kof (F.at (v T)) (ext T (Sp T)) n ∈ Set.Icc (m n) (Mb n) :=
          Kof_memF H hK T n (by omega)
        have hx : 0 ≤ ain (F.at (v T)) j (ext T pT) n :=
          ain_nonneg_gen _ j (H.F0_nonneg j) hpnn n
        have := mul_nonneg (H.R_nonneg n (v T n) _ (hv T n) hKm) hx
        have := H.y_ge j n (v T n) _ (hv T n) hKm
        linarith
      have hu := uflat_ge (H.ihyp (hv T)) j (hδ T) (H.ybar_pos j n) hc
      have hp := H.π_pos j n
      nlinarith [neg_abs_le (F.base.u j (ybar j n))]
    rw [dIco_neg] at h1
    have h2 := dIco_le (fun n => mul_nonneg (H.π_pos j n).le (abs_nonneg (F.base.u j (ybar j n))))
      (Qw_spec (H.ihyp hvs) j) (show N ≤ T + 1 by omega)
    -- the tail of the equilibrium plan
    have h3 : dIco N (T + 1) (fun n => F.base.π j n * F.base.u j
          (max (cnsA (F.at (v T)) (ext T (Sp T)) j (ext T (a T j)) n) (δ T)))
        ≤ dIco N (T + 1) (fun n => Λ * F.base.π j n) := dIco_mono_on fun n _ _ => by
      have := H.u_le j (max (cnsA (F.at (v T)) (ext T (Sp T)) j (ext T (a T j)) n) (δ T))
      have := H.π_pos j n
      nlinarith
    rw [dIco_cmul] at h3
    have h4 := mul_le_mul_of_nonneg_left
      (dIco_le (fun n => (H.π_pos j n).le) (Pw_spec (H.ihyp hvs) j) (show N ≤ T + 1 by omega)) H.Λ_nonneg
    linarith
  have hlimb := le_of_tendsto_of_tendsto ((dsum_tend hGb).sub_const _)
    ((dsum_tend hGa).add_const _) hev
  unfold valN
  linarith

/-- The zero plan is feasible in the limit economy. -/
theorem zero_feasible_starF (j : I) : Feasible (F.at vstar) (Xstar astar) j 0 := fun n => by
  refine ⟨le_rfl, ?_⟩
  have hs := Kof_starF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim n
  unfold capA
  exact capOf_nonneg_gen (F.at vstar) _ j n (ain_nonneg_gen F.base j (H.F0_nonneg j) (fun _ => le_rfl) n)
    (H.R_nonneg _ (vstar n) _ (hvs n) hs) (le_trans (H.ybar_pos j n).le (H.y_ge j n (vstar n) _ (hvs n) hs)) (H.κ_nonneg _)
    (H.κ_le _) H.dep_le

theorem zero_cns_starF (j : I) (n : IHist S) : ybar j n ≤ cnsA (F.at vstar) (Xstar astar) j 0 n := by
  have hs : Kof (F.at vstar) (Xstar astar) n ∈ Set.Icc (m n) (Mb n) :=
    Kof_starF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim n
  unfold cnsA VA Vof
  have hx : 0 ≤ ain (F.at vstar) j 0 n := ain_nonneg_gen F.base j (H.F0_nonneg j) (fun _ => le_rfl) n
  have := mul_nonneg (H.R_nonneg _ (vstar n) _ (hvs n) hs) hx
  have := H.y_ge j n (vstar n) _ (hvs n) hs
  simp only [Pi.zero_apply, sub_zero]
  linarith

/-- **The limit plan's value is a convergent sum.** -/
theorem value_convergesF (j : I) :
    ∃ v, Tendsto (fun N => valN (F.at vstar) (Xstar astar) j (astar j) N) atTop (𝓝 v) := by
  set q : ℕ → ℝ := fun N => dsum N fun n => F.base.π j n * |F.base.u j (ybar j n)| with hq
  set p : ℕ → ℝ := fun N => dsum N (F.base.π j) with hp
  -- the zero plan's value is at least `-q N`
  have hz : ∀ N, -q N ≤ valN (F.at vstar) (Xstar astar) j 0 N := fun N => by
    simp only [hq]
    rw [← dsum_neg]
    unfold valN
    refine dsum_mono' (fun n => ?_) N
    have hc := zero_cns_starF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n
    have hu := H.u_mono j (H.ybar_pos j n) (lt_of_lt_of_le (H.ybar_pos j n) hc) hc
    have := H.π_pos j n
    nlinarith [neg_abs_le (F.base.u j (ybar j n))]
  have hzpos : ∀ n, 0 < cnsA (F.at vstar) (Xstar astar) j 0 n := fun n =>
    lt_of_lt_of_le (H.ybar_pos j n) (zero_cns_starF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n)
  set D : ℕ → ℝ := fun N => dsum N fun n => F.base.π j n * (Λ - F.base.u j (cnsA (F.at vstar) (Xstar astar) j (astar j) n))
    with hD
  have hDeq : ∀ N, D N = Λ * p N - valN (F.at vstar) (Xstar astar) j (astar j) N := fun N => by
    simp only [hD, hp]
    unfold valN
    rw [← dsum_cmul, ← dsum_sub]
    exact dsum_congr fun n _ => by ring
  have hDmono : Monotone D := dsum_mono fun n =>
    mul_nonneg (H.π_pos j n).le (by linarith [H.u_le j (cnsA (F.at vstar) (Xstar astar) j (astar j) n)])
  have hDbdd : ∀ N, D N ≤ Qw (H.ihyp hvs) j + Λ * Pw (H.ihyp hvs) j := fun N => by
    have hcb := catch_boundF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j 0 (zero_feasible_starF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j)
      hzpos N
    have := hz N
    rw [hDeq]
    simp only [hq, hp] at this ⊢
    linarith
  have hDt := tendsto_atTop_ciSup hDmono ⟨_, Set.forall_mem_range.2 hDbdd⟩
  refine ⟨Λ * Pw (H.ihyp hvs) j - ⨆ N, D N, ?_⟩
  have := ((Pw_spec (H.ihyp hvs) j).const_mul Λ).sub hDt
  refine this.congr fun N => ?_
  rw [hDeq]
  simp only [hp]
  ring

/-- **Catching up.** For every feasible plan with positive consumption and
every `ε > 0`, from some depth on it is worth at most the limit plan plus `ε`. -/
theorem catching_upF (j : I) (b : IHist S → ℝ) (hb : Feasible (F.at vstar) (Xstar astar) j b)
    (hbpos : ∀ n, 0 < cnsA (F.at vstar) (Xstar astar) j b n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, valN (F.at vstar) (Xstar astar) j b N ≤ valN (F.at vstar) (Xstar astar) j (astar j) N + ε := by
  have hr : Tendsto (fun N => Λ * (Pw (H.ihyp hvs) j - dsum N (F.base.π j))
      + (Qw (H.ihyp hvs) j - dsum N fun n => F.base.π j n * |F.base.u j (ybar j n)|)) atTop (𝓝 0) := by
    have := (((Pw_spec (H.ihyp hvs) j).const_sub (Pw (H.ihyp hvs) j)).const_mul Λ).add
      ((Qw_spec (H.ihyp hvs) j).const_sub (Qw (H.ihyp hvs) j))
    simpa using this
  filter_upwards [hr.eventually (gt_mem_nhds hε)] with N hN
  have := catch_boundF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j b hb hbpos N
  linarith

end LimitPlan


/-! ## The main theorem for families -/

/-- **The limit for a family of economies (PROVED).** For each date `T`,
take a finite-date equilibrium of the economy at votes `v T`, the votes at
each node in a compact box `B n` that does not depend on `T`, with utility
flattened below `δ T → 0` and capital in node bounds that do not depend on
`T`. Along one subsequence of dates, plans and votes converge at every node.
In the economy at the limit votes, the limit plans keep capital in the node
bounds with capital equal to total claims; are feasible with no borrowing;
keep consumption above the floor; catch up with every feasible plan with
positive consumption; and have convergent values. -/
theorem family_tree_equilibrium [Fintype S] [Fintype I] [Nonempty S] [TopologicalSpace V]
    [FirstCountableTopology V] {F : VEcon S I V} {B : IHist S → Set V}
    {m Mb : IHist S → ℝ} {ybar : I → IHist S → ℝ} {Λ : ℝ} (H : FHyp F B m Mb ybar Λ)
    {δ : ℕ → ℝ} {Sp : ∀ T, Hist S T → ℝ} {a : ∀ T, I → Hist S T → ℝ} {v : ℕ → IHist S → V}
    (hv : ∀ T n, v T n ∈ B n) (hδ : ∀ T, 0 < δ T) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hEq : ∀ T, FinEq (F.at (v T)) T (δ T) (Sp T) (a T))
    (hK : ∀ T n, Kof (trunc (F.at (v T)) T (δ T)) (Sp T) n ∈ Set.Icc (m (emb T n)) (Mb (emb T n))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (astar : I → IHist S → ℝ) (vstar : IHist S → V),
      (∀ n, vstar n ∈ B n) ∧
      (∀ j n, Tendsto (fun k => ext (φ k) (a (φ k) j) n) atTop (𝓝 (astar j n))) ∧
      (∀ n, Tendsto (fun k => v (φ k) n) atTop (𝓝 (vstar n))) ∧
      (∀ n, Kof (F.at vstar) (Xstar astar) n ∈ Set.Icc (m n) (Mb n)) ∧
      (∀ j, Feasible (F.at vstar) (Xstar astar) j (astar j)) ∧
      (∀ j n, 0 < cnsA (F.at vstar) (Xstar astar) j (astar j) n) ∧
      (∀ j b, Feasible (F.at vstar) (Xstar astar) j b →
        (∀ n, 0 < cnsA (F.at vstar) (Xstar astar) j b n) →
        ∀ ε > 0, ∀ᶠ N in atTop,
          valN (F.at vstar) (Xstar astar) j b N ≤ valN (F.at vstar) (Xstar astar) j (astar j) N + ε) ∧
      (∀ j, ∃ w, Tendsto (fun N => valN (F.at vstar) (Xstar astar) j (astar j) N) atTop (𝓝 w)) := by
  obtain ⟨φ, hφ, astar, vstar, hvs, hlim, hvlim⟩ := limit_existsF H hv hEq hK
  exact ⟨φ, hφ, astar, vstar, hvs, hlim, hvlim,
    Kof_starF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim,
    astar_feasibleF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim,
    astar_posF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim,
    fun j b hb hbpos ε hε => catching_upF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j b hb hbpos ε hε,
    value_convergesF H hv hδ hδ0 hEq hK hφ hvs hlim hvlim⟩


/-! ## Witness: votes that move income and differ with the date -/

section Witness

/-- The witness family: the line economy `wI` of `CompleteLoopTreeInfinite`,
with income `2 + w` at votes `w ∈ [0, 1]`. -/
noncomputable def wF : VEcon Unit Unit ℝ where
  base := wI
  Rv := fun _ _ _ => 1
  yv := fun _ _ w _ => 2 + w

theorem wF_hyp : FHyp wF (fun _ => Set.Icc 0 1) (fun _ => 1 / 2) (fun _ => 1) (fun _ _ => 2) 0 where
  tree := rfl
  B_compact := fun _ => isCompact_Icc
  π_pos := w_hyp.π_pos
  m_pos := w_hyp.m_pos
  R_cont := fun _ => continuousOn_const
  y_cont := fun _ _ => (continuous_const.add continuous_fst).continuousOn
  R_nonneg := fun _ _ _ _ _ => by show (0 : ℝ) ≤ 1; norm_num
  y_ge := fun _ _ w _ hw _ => by show (2 : ℝ) ≤ 2 + w; linarith [hw.1]
  ybar_pos := w_hyp.ybar_pos
  F0_nonneg := w_hyp.F0_nonneg
  F0_sum := w_hyp.F0_sum
  κ_nonneg := w_hyp.κ_nonneg
  κ_le := w_hyp.κ_le
  dep_nonneg := w_hyp.dep_nonneg
  dep_le := w_hyp.dep_le
  Λ_nonneg := w_hyp.Λ_nonneg
  u_le := w_hyp.u_le
  u_cont := w_hyp.u_cont
  u_mono := w_hyp.u_mono
  low := w_hyp.low
  π_sum := w_hyp.π_sum
  u_sum := w_hyp.u_sum

/-- Votes at date `T`: `1/(T+1)` at every node. -/
noncomputable def wv (T : ℕ) (_n : IHist Unit) : ℝ := 1 / ((T : ℝ) + 1)

theorem wv_mem (T : ℕ) (n : IHist Unit) : wv T n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold wv
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  linarith

theorem wF_cap (T : ℕ) (δ : ℝ) (Sp b : Hist Unit T → ℝ) (hb : ∀ ν, 0 ≤ b ν) (ν : Hist Unit T) :
    1 ≤ capA (trunc (wF.at (wv T)) T δ) Sp () b ν := by
  have hx : 0 ≤ ain (trunc (wF.at (wv T)) T δ) () b ν := by
    unfold ain
    rcases (trunc (wF.at (wv T)) T δ).tr.par ν with _ | p
    · exact zero_le_one
    · exact hb p
  have hw := (wv_mem T (emb T ν)).1
  unfold capA capOf Vof
  show 1 ≤ min (1 / 2 * (1 * _ + (2 + wv T (emb T ν))) + (1 - 1 / 2) * (1 - 1) * _)
    (1 * _ + (2 + wv T (emb T ν)))
  rw [le_min_iff]
  constructor <;> nlinarith

theorem wF_feq (T : ℕ) (δ : ℝ) :
    FinEq (wF.at (wv T)) T δ (fun _ => 1 / 2) (fun _ _ => 1 / 2) where
  feas := fun _ ν => ⟨by norm_num, le_trans (by norm_num)
    (wF_cap T δ _ _ (fun _ => by norm_num) ν)⟩
  opt := fun _ b hb => by
    unfold valA
    refine Finset.sum_le_sum fun ν _ => ?_
    have hp : (0 : ℝ) < (1 / 2) ^ (emb T ν).1 := by positivity
    show (1 / 2 : ℝ) ^ (emb T ν).1 * (-max (max _ δ)⁻¹ 1)
      ≤ (1 / 2 : ℝ) ^ (emb T ν).1 * (-max (max _ δ)⁻¹ 1)
    have hc : 1 ≤ cnsA (trunc (wF.at (wv T)) T δ) (fun _ => 1 / 2) () (fun _ => 1 / 2) ν := by
      have hx : 0 ≤ ain (trunc (wF.at (wv T)) T δ) () (fun _ => (1 / 2 : ℝ)) ν := by
        unfold ain
        rcases (trunc (wF.at (wv T)) T δ).tr.par ν with _ | p
        · exact zero_le_one
        · norm_num
      have hw := (wv_mem T (emb T ν)).1
      unfold cnsA VA Vof
      show 1 ≤ 1 * _ + (2 + wv T (emb T ν)) - 1 / 2
      linarith
    have hm : 1 ≤ max (cnsA (trunc (wF.at (wv T)) T δ) (fun _ => 1 / 2) () (fun _ => 1 / 2) ν) δ :=
      le_trans hc (le_max_left _ _)
    rw [max_eq_right (inv_le_one_of_one_le₀ hm)]
    have := w_u_le (max (cnsA (trunc (wF.at (wv T)) T δ) (fun _ => 1 / 2) () b ν) δ)
    nlinarith
  clear := fun _ => by simp

/-- **The family theorem applies (PROVED, witness).** Votes move income and
differ with the date, `1/(T+1)` at date `T`; the conditions hold, and the
limit votes are in the box. -/
theorem family_witness :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (astar : Unit → IHist Unit → ℝ) (vstar : IHist Unit → ℝ),
      (∀ n, vstar n ∈ Set.Icc 0 1) ∧
      (∀ j, Feasible (wF.at vstar) (Xstar astar) j (astar j)) ∧
      (∀ j b, Feasible (wF.at vstar) (Xstar astar) j b →
        (∀ n, 0 < cnsA (wF.at vstar) (Xstar astar) j b n) →
        ∀ ε > 0, ∀ᶠ N in atTop,
          valN (wF.at vstar) (Xstar astar) j b N
            ≤ valN (wF.at vstar) (Xstar astar) j (astar j) N + ε) ∧
      (∀ j, ∃ w, Tendsto (fun N => valN (wF.at vstar) (Xstar astar) j (astar j) N)
        atTop (𝓝 w)) := by
  obtain ⟨φ, hφ, astar, vstar, hvs, -, -, -, hF, -, hC, hV⟩ := family_tree_equilibrium wF_hyp
    (δ := fun T => 1 / ((T : ℝ) + 1)) (Sp := fun _ _ => 1 / 2) (a := fun _ _ _ => 1 / 2)
    wv_mem (fun T => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
    (fun T => wF_feq T _) (fun T ν => w_band T (1 / ((T : ℝ) + 1)) ν)
  exact ⟨φ, hφ, astar, vstar, hvs, hF, hC, hV⟩

/-! ## NEGATIVE: the box must be compact -/

/-- **NEGATIVE: drop compactness of the box.** With votes in `[0, ∞)` and the
vote `T` at date `T`, no subsequence of dates has votes that converge at any
node, so there is no limit economy. -/
theorem unbounded_votes_NEGATIVE (n : IHist Unit) :
    ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℝ,
      Tendsto (fun k => ((fun (T : ℕ) (_ : IHist Unit) => (T : ℝ)) (φ k) n)) atTop (𝓝 w) := by
  rintro ⟨φ, hφ, w, hw⟩
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop) w hw

end Witness

end CompleteLoopTreeFamily

#print axioms CompleteLoopTreeFamily.FHyp.ihyp
#print axioms CompleteLoopTreeFamily.FHyp.tr
#print axioms CompleteLoopTreeFamily.X_eqF
#print axioms CompleteLoopTreeFamily.Kof_memF
#print axioms CompleteLoopTreeFamily.A_nonnegF
#print axioms CompleteLoopTreeFamily.A_leF
#print axioms CompleteLoopTreeFamily.limit_existsF
#print axioms CompleteLoopTreeFamily.Kof_tendF
#print axioms CompleteLoopTreeFamily.Kof_evF
#print axioms CompleteLoopTreeFamily.Kof_starF
#print axioms CompleteLoopTreeFamily.Vof_tendF
#print axioms CompleteLoopTreeFamily.capOf_tendF
#print axioms CompleteLoopTreeFamily.cnsA_tendF
#print axioms CompleteLoopTreeFamily.capA_tendF
#print axioms CompleteLoopTreeFamily.acl_tendF
#print axioms CompleteLoopTreeFamily.uflat_tendF
#print axioms CompleteLoopTreeFamily.astar_nonnegF
#print axioms CompleteLoopTreeFamily.astar_floorF
#print axioms CompleteLoopTreeFamily.astar_posF
#print axioms CompleteLoopTreeFamily.astar_feasibleF
#print axioms CompleteLoopTreeFamily.catch_boundF
#print axioms CompleteLoopTreeFamily.zero_feasible_starF
#print axioms CompleteLoopTreeFamily.zero_cns_starF
#print axioms CompleteLoopTreeFamily.value_convergesF
#print axioms CompleteLoopTreeFamily.catching_upF
#print axioms CompleteLoopTreeFamily.family_tree_equilibrium
#print axioms CompleteLoopTreeFamily.wF_hyp
#print axioms CompleteLoopTreeFamily.wv_mem
#print axioms CompleteLoopTreeFamily.wF_cap
#print axioms CompleteLoopTreeFamily.wF_feq
#print axioms CompleteLoopTreeFamily.family_witness
#print axioms CompleteLoopTreeFamily.unbounded_votes_NEGATIVE
