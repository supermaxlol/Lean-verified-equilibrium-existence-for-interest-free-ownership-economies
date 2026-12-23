/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopTreeFamily

/-!
# The family limit with a reference consumption floor (PARTIAL)

`CompleteLoopTreeFamily.family_tree_equilibrium` needs an income floor
`ybar j n > 0` at every node. A household that never works has income floor
exactly zero (`CompleteLoopVoteTreeOwnersInf.yLow_zero_of_no_labour`), so
that route cannot take an owner who never works, however many claims they
start with.

This file replaces the income floor by a **reference plan**: a plan in
claims `ref j`, feasible at every votes profile in the box and every
capital level in the band, whose consumption is at least a reference floor
`cbar j n > 0` with summable weighted utility
`∑ π j n * |u j (cbar j n)|`. For an owner the reference plan is carrying
out a fixed part `q` of the claims at each date and consuming a fixed part
`s`, with floor `s * q ^ rank * F0 j`; summability is exactly the patience
condition `β * q ^ (1 - σ) < 1` of `CompleteLoopVoteTreeOwners.owners_floor`.
Income itself is only asked to be nonnegative.

## Results

- `FHypRef`: the family conditions with `y_ge`/`ybar_pos` replaced by
  `y_nonneg`, `cbar_pos`, `ref_nonneg`, `ref_cap`, `ref_cns` and `u_sum`
  at `cbar`. `fhyp_toRef` (**PROVED**): the old conditions give the new
  ones with the zero reference plan, so this is a strict generalisation
  (`ownF_no_income_floor` below).
- `cns_floor_ref` (**PROVED**, subject to CI): the consumption floor
  `εfRef` at each node, the same at every date, by comparing the best plan
  with the reference plan instead of the zero plan.
- `limit_existsRef`, `astar_floorRef`, `astar_feasibleRef`, `astar_posRef`
  (**PROVED**): plans and votes converge along a subsequence; the limit
  plan is feasible, keeps consumption above `εfRef`, and the reference
  plan is feasible in the limit economy with consumption at least `cbar`.
- `valN_lowerRef`, `value_convergesRef` (**PROVED**): the limit plan's
  value is bounded below uniformly in depth and converges. This uses the
  reference plan, not a rival tail floor.
- `catch_boundRef`, `catching_upRef` (**PROVED under `SpliceableRef`**):
  catching up against a rival plan that can be spliced: after any depth
  `N` its saved fractions can be replaced by fractions whose consumption
  in every finite economy is at least `cbar`. With an income floor the
  zero fractions splice, which is the old proof. With only a reference
  plan this is **not automatic** (`ownF_zero_tail_NEGATIVE`): a rival who
  has run their claims down cannot jump to the reference claims.
- `family_tree_equilibrium_ref` (**PARTIAL**): the family limit theorem
  with the reference floor, catching up stated for spliceable rivals.
- `ownF_hypRef` (**PROVED**): a one-household family with zero income at
  every node, claims carried at half each date, meets `FHypRef`.
  `ownF_no_income_floor` (**NEGATIVE**): it meets no `FHyp` with a
  positive income floor. `ownF_zero_tail_NEGATIVE` (**NEGATIVE**): the
  zero plan consumes nothing at depth one, so the old tail argument does
  not carry over.

## Exact remaining gap

No-last-date existence with never-working owners is **not claimed**.
Still owed, in order:

1. Splicing for general rivals, or a catching-up proof that does not need
   it (for instance through the rival value's own tail dichotomy).
2. `FHypRef` for the voting family of `CompleteLoopVoteTreeCut.fam_hyp`:
   the reference plan from claims, with the vote box shrunk so the return
   in the box is at least `1 - δ`, and summability of `π * |u (cbar)|`
   from `β * q ^ (1 - σ) < 1` at CRRA utility.
3. The join: `complete_no_last_date` with `hℓ` weakened to labour or
   claims with the owner's patience condition, using `unified_floor`.
-/

namespace CompleteLoopTreeFamilyRef

open CompleteLoopTree CompleteLoopTreeInf CompleteLoopTreeFamily Filter Topology
open Finset (range Ico)

variable {S I V : Type*}

/-- **The conditions for the family, with a reference consumption floor.**
As `FHyp`, except income is only nonnegative and each household has a
reference plan in claims `ref j` whose consumption is at least
`cbar j n > 0` at every votes profile in the box and every capital level
in the band, with summable weighted utility at the floor. -/
structure FHypRef [Fintype S] [Fintype I] [TopologicalSpace V] (F : VEcon S I V)
    (B : IHist S → Set V) (m Mb : IHist S → ℝ) (cbar : I → IHist S → ℝ)
    (ref : I → IHist S → ℝ) (Λ : ℝ) : Prop where
  tree : F.base.tr = itree S
  B_compact : ∀ n, IsCompact (B n)
  π_pos : ∀ j n, 0 < F.base.π j n
  m_pos : ∀ n, 0 < m n
  R_cont : ∀ n, ContinuousOn (fun p : V × ℝ => F.Rv n p.1 p.2) (B n ×ˢ Set.Icc (m n) (Mb n))
  y_cont : ∀ j n, ContinuousOn (fun p : V × ℝ => F.yv j n p.1 p.2) (B n ×ˢ Set.Icc (m n) (Mb n))
  R_nonneg : ∀ n w K, w ∈ B n → K ∈ Set.Icc (m n) (Mb n) → 0 ≤ F.Rv n w K
  y_nonneg : ∀ j n w K, w ∈ B n → K ∈ Set.Icc (m n) (Mb n) → 0 ≤ F.yv j n w K
  cbar_pos : ∀ j n, 0 < cbar j n
  ref_nonneg : ∀ j n, 0 ≤ ref j n
  ref_cap : ∀ j w, (∀ n, w n ∈ B n) → ∀ (X : IHist S → ℝ) n,
    Kof F.base X n ∈ Set.Icc (m n) (Mb n) → ref j n ≤ capA (F.at w) X j (ref j) n
  ref_cns : ∀ j w, (∀ n, w n ∈ B n) → ∀ (X : IHist S → ℝ) n,
    Kof F.base X n ∈ Set.Icc (m n) (Mb n) → cbar j n ≤ cnsA (F.at w) X j (ref j) n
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
  u_sum : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n => F.base.π j n * |F.base.u j (cbar j n)|)
    atTop (𝓝 Q)

section HypRef

variable [Fintype S] [Fintype I] [TopologicalSpace V] {F : VEcon S I V} {B : IHist S → Set V}
  {m Mb : IHist S → ℝ} {cbar : I → IHist S → ℝ} {ref : I → IHist S → ℝ} {Λ : ℝ}

theorem FHypRef.tr (H : FHypRef F B m Mb cbar ref Λ) (w : IHist S → V) :
    (F.at w).tr = itree S := H.tree

/-- **The old income floor is a reference floor (PROVED)**, with the zero
reference plan: consuming all income each date. -/
theorem fhyp_toRef {ybar : I → IHist S → ℝ} (H : FHyp F B m Mb ybar Λ) :
    FHypRef F B m Mb ybar (fun _ _ => 0) Λ where
  tree := H.tree
  B_compact := H.B_compact
  π_pos := H.π_pos
  m_pos := H.m_pos
  R_cont := H.R_cont
  y_cont := H.y_cont
  R_nonneg := H.R_nonneg
  y_nonneg := fun j n w K hw hK =>
    le_trans (H.ybar_pos j n).le (H.y_ge j n w K hw hK)
  cbar_pos := H.ybar_pos
  ref_nonneg := fun _ _ => le_rfl
  ref_cap := by
    intro j w hw X n hK
    refine capOf_nonneg_gen _ _ j n ?_ ?_ ?_ (H.κ_nonneg n) (H.κ_le n) H.dep_le
    · unfold ain
      rcases (F.at w).tr.par n with _ | p
      · exact H.F0_nonneg j
      · exact le_rfl
    · exact H.R_nonneg n (w n) _ (hw n) hK
    · exact le_trans (H.ybar_pos j n).le (H.y_ge j n (w n) _ (hw n) hK)
  ref_cns := by
    intro j w hw X n hK
    have hx : 0 ≤ ain (F.at w) j (fun _ => 0) n := by
      unfold ain
      rcases (F.at w).tr.par n with _ | p
      · exact H.F0_nonneg j
      · exact le_rfl
    have hK' : Kof (F.at w) X n ∈ Set.Icc (m n) (Mb n) := hK
    have hR := mul_nonneg (H.R_nonneg n (w n) _ (hw n) hK') hx
    have hy := H.y_ge j n (w n) _ (hw n) hK'
    unfold cnsA VA Vof
    show ybar j n ≤ F.Rv n (w n) _ * _ + F.yv j n (w n) _ - 0
    linarith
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

end HypRef

/-! ## The consumption floor from the reference plan -/

section FloorRef

variable [Fintype S] [Fintype I] [TopologicalSpace V] {F : VEcon S I V} {B : IHist S → Set V}
  {m Mb : IHist S → ℝ} {cbar : I → IHist S → ℝ} {ref : I → IHist S → ℝ} {Λ : ℝ}
  (H : FHypRef F B m Mb cbar ref Λ)
include H

/-- The limit of the summed weights. -/
noncomputable def PwRef (j : I) : ℝ := Classical.choose (H.π_sum j)

/-- The limit of the summed weighted utility of the reference floor. -/
noncomputable def QwRef (j : I) : ℝ := Classical.choose (H.u_sum j)

theorem PwRef_spec (j : I) : Tendsto (fun N => dsum N (F.base.π j)) atTop (𝓝 (PwRef H j)) :=
  Classical.choose_spec (H.π_sum j)

theorem QwRef_spec (j : I) :
    Tendsto (fun N => dsum N fun n => F.base.π j n * |F.base.u j (cbar j n)|)
      atTop (𝓝 (QwRef H j)) :=
  Classical.choose_spec (H.u_sum j)

/-- The floor on consumption at a node, the same at every date. -/
noncomputable def εfRef (j : I) (n : IHist S) : ℝ :=
  Classical.choose (H.low j ((-QwRef H j - Λ * PwRef H j) / F.base.π j n))

theorem εfRef_pos (j : I) (n : IHist S) : 0 < εfRef H j n :=
  (Classical.choose_spec (H.low j ((-QwRef H j - Λ * PwRef H j) / F.base.π j n))).1

theorem εfRef_spec (j : I) (n : IHist S) {c : ℝ} (hc : 0 < c)
    (hL : (-QwRef H j - Λ * PwRef H j) / F.base.π j n ≤ F.base.u j c) : εfRef H j n ≤ c :=
  (Classical.choose_spec (H.low j ((-QwRef H j - Λ * PwRef H j) / F.base.π j n))).2 c hc hL

variable {w : IHist S → V} (hw : ∀ n, w n ∈ B n) {T : ℕ} {δ : ℝ} {Sp : Hist S T → ℝ}
  (hK : ∀ n, Kof (trunc (F.at w) T δ) Sp n ∈ Set.Icc (m (emb T n)) (Mb (emb T n)))
include hw hK

theorem trunc_capOf_nonneg_ref (j : I) (n : Hist S T) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ capOf (trunc (F.at w) T δ) Sp j n x :=
  capOf_nonneg_gen _ _ j n hx (H.R_nonneg _ _ _ (hw _) (hK n))
    (H.y_nonneg j _ _ _ (hw _) (hK n)) (H.κ_nonneg _) (H.κ_le _) H.dep_le

omit hw hK in
/-- Claims brought into a cut node under the restricted reference plan are
the claims brought in under the reference plan itself. -/
theorem ain_ref_ext (j : I) (ν : Hist S T) :
    ain (F.at w) j (ext T (fun ν => ref j (emb T ν))) (emb T ν)
      = ain (F.at w) j (ref j) (emb T ν) := by
  unfold ain
  rw [Epar (F.at w) (H.tr w)]
  rcases histPar ν with _ | p
  · rfl
  · simp only [Option.map_some, ext_emb]

theorem ref_trunc_feasible (j : I) :
    Feasible (trunc (F.at w) T δ) Sp j (fun ν => ref j (emb T ν)) := by
  intro ν
  refine ⟨H.ref_nonneg j _, ?_⟩
  rw [capA_trunc (F.at w) (H.tr w)]
  have hcap := H.ref_cap j w hw (ext T Sp) (emb T ν) (by
    have h := hK ν
    rwa [Kof_trunc (F.at w) (H.tr w)] at h)
  unfold capA at hcap ⊢
  rwa [ain_ref_ext H j ν]

theorem ref_trunc_cns (j : I) (ν : Hist S T) :
    cbar j (emb T ν)
      ≤ cnsA (trunc (F.at w) T δ) Sp j (fun ν => ref j (emb T ν)) ν := by
  rw [cnsA_trunc (F.at w) (H.tr w)]
  have hc := H.ref_cns j w hw (ext T Sp) (emb T ν) (by
    have h := hK ν
    rwa [Kof_trunc (F.at w) (H.tr w)] at h)
  unfold cnsA VA at hc ⊢
  rw [ain_ref_ext H j ν, ext_emb]
  exact hc

omit hw hK in
/-- The flattened utility is at least the utility of a lower positive level. -/
theorem uflat_ref (j : I) (hδ : 0 < δ) {c z : ℝ} (hz : 0 < z) (hzc : z ≤ c) :
    F.base.u j z ≤ F.base.u j (max c δ) :=
  H.u_mono j hz (lt_of_lt_of_le hδ (le_max_right _ _)) (le_trans hzc (le_max_left _ _))

/-- **The reference plan is worth at least `-QwRef` at every date.** -/
theorem ref_value_ge (hδ : 0 < δ) (j : I) :
    -QwRef H j ≤ valA (trunc (F.at w) T δ) Sp j (fun ν => ref j (emb T ν)) := by
  have hq := dsum_le_lim (fun n => mul_nonneg (H.π_pos j n).le (abs_nonneg _))
    (QwRef_spec H j) (T + 1)
  rw [← sum_trunc] at hq
  unfold valA
  rw [← neg_le_neg_iff, neg_neg, ← Finset.sum_neg_distrib]
  refine le_trans (Finset.sum_le_sum fun ν _ => ?_) hq
  have hu := uflat_ref H j hδ (H.cbar_pos j _) (ref_trunc_cns H hw hK j ν)
  have hp := H.π_pos j (emb T ν)
  show -(F.base.π j (emb T ν) * F.base.u j (max _ δ))
    ≤ F.base.π j (emb T ν) * |F.base.u j (cbar j (emb T ν))|
  nlinarith [neg_abs_le (F.base.u j (cbar j (emb T ν)))]

/-- **A best plan is worth at least `-QwRef` at every date.** -/
theorem opt_value_ge_ref (hδ : 0 < δ) {a : I → Hist S T → ℝ}
    (hopt : ∀ j b, Feasible (trunc (F.at w) T δ) Sp j b →
      valA (trunc (F.at w) T δ) Sp j b ≤ valA (trunc (F.at w) T δ) Sp j (a j)) (j : I) :
    -QwRef H j ≤ valA (trunc (F.at w) T δ) Sp j (a j) :=
  le_trans (ref_value_ge H hw hK hδ j) (hopt j _ (ref_trunc_feasible H hw hK j))

/-- **The floor on flattened utility at every node, the same at every date.** -/
theorem uflat_floor_ref (hδ : 0 < δ) {a : I → Hist S T → ℝ}
    (hopt : ∀ j b, Feasible (trunc (F.at w) T δ) Sp j b →
      valA (trunc (F.at w) T δ) Sp j b ≤ valA (trunc (F.at w) T δ) Sp j (a j)) (j : I)
    (n : Hist S T) :
    -QwRef H j - Λ * PwRef H j
      ≤ F.base.π j (emb T n) * F.base.u j (max (cnsA (trunc (F.at w) T δ) Sp j (a j) n) δ) := by
  classical
  have hv0 := opt_value_ge_ref H hw hK hδ hopt j
  have hvA : valA (trunc (F.at w) T δ) Sp j (a j)
      ≤ F.base.π j (emb T n) * F.base.u j (max (cnsA (trunc (F.at w) T δ) Sp j (a j) n) δ)
        + Λ * PwRef H j := by
    unfold valA
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
    have hp := dsum_le_lim (fun n => (H.π_pos j n).le) (PwRef_spec H j) (T + 1)
    rw [← sum_trunc] at hp
    have hrest : ∑ x ∈ Finset.univ.erase n, (trunc (F.at w) T δ).π j x
        * (trunc (F.at w) T δ).u j (cnsA (trunc (F.at w) T δ) Sp j (a j) x)
        ≤ Λ * ∑ x : Hist S T, F.base.π j (emb T x) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ x ∈ Finset.univ.erase n, Λ * F.base.π j (emb T x) :=
            Finset.sum_le_sum fun x _ => by
              have := H.u_le j (max (cnsA (trunc (F.at w) T δ) Sp j (a j) x) δ)
              have hp := H.π_pos j (emb T x)
              show F.base.π j (emb T x) * F.base.u j _ ≤ _
              nlinarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun x _ _ => mul_nonneg H.Λ_nonneg (H.π_pos j _).le
    have := mul_le_mul_of_nonneg_left hp H.Λ_nonneg
    show F.base.π j (emb T n) * F.base.u j _ + _ ≤ _
    linarith
  linarith

/-- **The consumption floor.** Once the utility floor `δ` is below
`εfRef`, consumption at node `n` is at least `εfRef j n`, whatever the
date `T` and the votes. -/
theorem cns_floor_ref (hδ : 0 < δ) {a : I → Hist S T → ℝ}
    (hopt : ∀ j b, Feasible (trunc (F.at w) T δ) Sp j b →
      valA (trunc (F.at w) T δ) Sp j b ≤ valA (trunc (F.at w) T δ) Sp j (a j)) (j : I)
    (n : Hist S T) (hsmall : δ < εfRef H j (emb T n)) :
    εfRef H j (emb T n) ≤ cnsA (trunc (F.at w) T δ) Sp j (a j) n := by
  have hfl := uflat_floor_ref H hw hK hδ hopt j n
  have hp := H.π_pos j (emb T n)
  have hL : (-QwRef H j - Λ * PwRef H j) / F.base.π j (emb T n)
      ≤ F.base.u j (max (cnsA (trunc (F.at w) T δ) Sp j (a j) n) δ) := by
    rw [div_le_iff₀ hp]; linarith
  have := εfRef_spec H j (emb T n) (lt_of_lt_of_le hδ (le_max_right _ _)) hL
  rcases le_total (cnsA (trunc (F.at w) T δ) Sp j (a j) n) δ with h | h
  · rw [max_eq_right h] at this; linarith
  · rwa [max_eq_left h] at this

end FloorRef

/-- **A rival plan can be spliced to the reference floor.** After any depth
`N`, its saved fractions can be replaced by fractions that agree with the
rival before `N` and whose consumption in every finite economy, at every
node of depth at least `N`, is at least `cbar`. With an income floor the
zero fractions do this; with only a reference plan it is a real condition
on the rival, stated here rather than assumed away. -/
def SpliceableRef {S I V : Type*} [Fintype I] (F : VEcon S I V) (cbar : I → IHist S → ℝ)
    (v : ℕ → IHist S → V) (δ : ℕ → ℝ) (Sp : ∀ T, Hist S T → ℝ)
    (vstar : IHist S → V) (astar : I → IHist S → ℝ) (j : I) (b : IHist S → ℝ) : Prop :=
  ∀ N, ∃ s' ∈ Frac,
    (∀ n, n.1 < N → s' n = sOf (F.at vstar) (Xstar astar) j b n) ∧
    ∀ T, N ≤ T → ∀ n, N ≤ n.1 → n.1 ≤ T →
      cbar j n ≤ cnsA (F.at (v T)) (ext T (Sp T)) j
        (acl (F.at (v T)) (ext T (Sp T)) j s') n


section Limit

variable [Fintype S] [Fintype I] [TopologicalSpace V] {F : VEcon S I V} {B : IHist S → Set V}
  {m Mb : IHist S → ℝ} {cbar : I → IHist S → ℝ} {ref : I → IHist S → ℝ} {Λ : ℝ}
  (H : FHypRef F B m Mb cbar ref Λ)
  {δ : ℕ → ℝ} {Sp : ∀ T, Hist S T → ℝ} {a : ∀ T, I → Hist S T → ℝ} {v : ℕ → IHist S → V}
  (hv : ∀ T n, v T n ∈ B n)
  (hEq : ∀ T, FinEq (F.at (v T)) T (δ T) (Sp T) (a T))
  (hK : ∀ T n, Kof (trunc (F.at (v T)) T (δ T)) (Sp T) n ∈ Set.Icc (m (emb T n)) (Mb (emb T n)))

omit [TopologicalSpace V] in
include hEq in
theorem X_eqRef (T : ℕ) : ext T (Sp T) = fun n => ∑ j, ext T (a T j) n := by
  funext n
  rw [← ext_sum]
  congr 1
  funext ν
  exact (hEq T).clear ν

include H hK in
theorem Kof_memRef (T : ℕ) (n : IHist S) (h : n.1 ≤ T) :
    Kof F.base (ext T (Sp T)) n ∈ Set.Icc (m n) (Mb n) := by
  have := hK T (nodeT T n h)
  rwa [Kof_trunc (F.at (v T)) (H.tr _), emb_nodeT] at this

omit [TopologicalSpace V] in
include hEq in
theorem A_nonnegRef (T : ℕ) (j : I) (n : IHist S) : 0 ≤ ext T (a T j) n := by
  unfold ext; split_ifs
  · exact ((hEq T).feas j _).1
  · exact le_rfl

include H hEq hK in
theorem A_leRef [Nonempty S] (T : ℕ) (j : I) (n : IHist S) (h : n.1 < T) :
    ext T (a T j) n ≤ Mb (chd n) := by
  have hm := (Kof_memRef H hK T (chd n) (by unfold chd; simp only; omega)).2
  have e : Kof F.base (ext T (Sp T)) (chd n) = ext T (Sp T) n := by
    unfold Kof
    rw [show F.base.tr.par (chd n) = some n by rw [H.tree]; exact ipar_chd n]
  rw [e, X_eqRef hEq] at hm
  refine le_trans ?_ hm
  show _ ≤ ∑ i, ext T (a T i) n
  exact Finset.single_le_sum (fun i _ => A_nonnegRef hEq T i n) (Finset.mem_univ j)

include H hv hEq hK in
/-- **Plans and votes converge at every node** along one subsequence of dates. -/
theorem limit_existsRef [Nonempty S] [FirstCountableTopology V] :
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
    · exact ⟨A_nonnegRef hEq T c.1 c.2, A_leRef H hEq hK T c.1 c.2 h⟩
    · exact ⟨le_rfl, le_trans (A_nonnegRef hEq (c.2.1 + 1) c.1 c.2)
        (A_leRef H hEq hK _ c.1 c.2 (by omega))⟩, fun n _ => hv T n⟩
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hKc.tendsto_subseq hZ
  refine ⟨φ, hφ, fun j n => z.1 (j, n), z.2, fun n => hz.2 n (Set.mem_univ n),
    fun j n => ?_, fun n => ?_⟩
  · have hc := (((continuous_apply (j, n)).comp continuous_fst).tendsto z).comp hlim
    refine hc.congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop n.1] with k hk
    simp only [Function.comp, Z, hk, ↓reduceIte]
  · exact (((continuous_apply n).comp continuous_snd).tendsto z).comp hlim

end Limit

section LimitPlan

set_option linter.unusedSectionVars false

variable [Fintype S] [Fintype I] [TopologicalSpace V] {F : VEcon S I V} {B : IHist S → Set V}
  {m Mb : IHist S → ℝ} {cbar : I → IHist S → ℝ} {ref : I → IHist S → ℝ} {Λ : ℝ}
  (H : FHypRef F B m Mb cbar ref Λ)
  {δ : ℕ → ℝ} {Sp : ∀ T, Hist S T → ℝ} {a : ∀ T, I → Hist S T → ℝ} {v : ℕ → IHist S → V}
  (hv : ∀ T n, v T n ∈ B n) (hδ : ∀ T, 0 < δ T) (hδ0 : Tendsto δ atTop (𝓝 0))
  (hEq : ∀ T, FinEq (F.at (v T)) T (δ T) (Sp T) (a T))
  (hK : ∀ T n, Kof (trunc (F.at (v T)) T (δ T)) (Sp T) n ∈ Set.Icc (m (emb T n)) (Mb (emb T n)))
  {φ : ℕ → ℕ} (hφ : StrictMono φ) {astar : I → IHist S → ℝ} {vstar : IHist S → V}
  (hvs : ∀ n, vstar n ∈ B n)
  (hlim : ∀ j n, Tendsto (fun k => ext (φ k) (a (φ k) j) n) atTop (𝓝 (astar j n)))
  (hvlim : ∀ n, Tendsto (fun k => v (φ k) n) atTop (𝓝 (vstar n)))
include H hv hδ hδ0 hEq hK hφ hvs hlim hvlim

theorem Kof_tendRef (n : IHist S) :
    Tendsto (fun k => Kof F.base (ext (φ k) (Sp (φ k))) n) atTop
      (𝓝 (Kof F.base (Xstar astar) n)) := by
  unfold Kof Xstar
  rcases F.base.tr.par n with _ | p
  · exact tendsto_const_nhds
  · have e : ∀ k, ext (φ k) (Sp (φ k)) p = ∑ j, ext (φ k) (a (φ k) j) p := fun k => by
      rw [X_eqRef hEq]
    simp only [e]
    exact tendsto_finsetSum _ fun j _ => hlim j p

theorem Kof_evRef (n : IHist S) :
    ∀ᶠ k in atTop, Kof F.base (ext (φ k) (Sp (φ k))) n ∈ Set.Icc (m n) (Mb n) :=
  (hφ.tendsto_atTop.eventually_ge_atTop n.1).mono fun k hk => Kof_memRef H hK (φ k) n hk

theorem Kof_starRef (n : IHist S) : Kof F.base (Xstar astar) n ∈ Set.Icc (m n) (Mb n) :=
  isClosed_Icc.mem_of_tendsto (Kof_tendRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim n)
    (Kof_evRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim n)

theorem Vof_tendRef (j : I) (n : IHist S) {x : ℕ → ℝ} {x0 : ℝ} (hx : Tendsto x atTop (𝓝 x0)) :
    Tendsto (fun k => Vof (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j n (x k)) atTop
      (𝓝 (Vof (F.at vstar) (Xstar astar) j n x0)) := by
  have hKw : Tendsto (fun k => (v (φ k) n, Kof F.base (ext (φ k) (Sp (φ k))) n)) atTop
      (𝓝[B n ×ˢ Set.Icc (m n) (Mb n)] (vstar n, Kof F.base (Xstar astar) n)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hvlim n).prodMk_nhds (Kof_tendRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim n),
      (Kof_evRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim n).mono fun k hk => ⟨hv _ n, hk⟩⟩
  have hs : (vstar n, Kof F.base (Xstar astar) n) ∈ B n ×ˢ Set.Icc (m n) (Mb n) :=
    ⟨hvs n, Kof_starRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim n⟩
  have hR := ((H.R_cont n) _ hs).tendsto.comp hKw
  have hy := ((H.y_cont j n) _ hs).tendsto.comp hKw
  exact (hR.mul hx).add hy

theorem capOf_tendRef (j : I) (n : IHist S) {x : ℕ → ℝ} {x0 : ℝ} (hx : Tendsto x atTop (𝓝 x0)) :
    Tendsto (fun k => capOf (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j n (x k)) atTop
      (𝓝 (capOf (F.at vstar) (Xstar astar) j n x0)) := by
  have hV := Vof_tendRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n hx
  exact ((tendsto_const_nhds.mul hV).add (tendsto_const_nhds.mul hx)).min hV

theorem cnsA_tendRef (j : I) {pk : ℕ → IHist S → ℝ} {p : IHist S → ℝ}
    (hp : ∀ q, Tendsto (fun k => pk k q) atTop (𝓝 (p q))) (n : IHist S) :
    Tendsto (fun k => cnsA (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j (pk k) n) atTop
      (𝓝 (cnsA (F.at vstar) (Xstar astar) j p n)) :=
  (Vof_tendRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n
    (ain_tend F.base j n fun q _ => hp q)).sub (hp n)

theorem capA_tendRef (j : I) {pk : ℕ → IHist S → ℝ} {p : IHist S → ℝ}
    (hp : ∀ q, Tendsto (fun k => pk k q) atTop (𝓝 (p q))) (n : IHist S) :
    Tendsto (fun k => capA (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j (pk k) n) atTop
      (𝓝 (capA (F.at vstar) (Xstar astar) j p n)) :=
  capOf_tendRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n (ain_tend F.base j n fun q _ => hp q)

theorem acl_tendRef (j : I) (s : IHist S → ℝ) (n : IHist S) :
    Tendsto (fun k => acl (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j s n) atTop
      (𝓝 (acl (F.at vstar) (Xstar astar) j s n)) := by
  have e : ∀ w X n, acl (F.at w) X j s n
      = s n * capOf (F.at w) X j n (ain F.base j (acl (F.at w) X j s) n) :=
    fun w X n => acl_eq (F.at w) X j s n
  refine Tree.induction F.base.tr (fun n => Tendsto (fun k => acl (F.at (v (φ k)))
    (ext (φ k) (Sp (φ k))) j s n) atTop (𝓝 (acl (F.at vstar) (Xstar astar) j s n)))
    (fun n hn => ?_) (fun n q hnq ih => ?_) n
  · simp only [e]
    refine tendsto_const_nhds.mul (capOf_tendRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n
      (ain_tend F.base j n fun q hq => ?_))
    rw [hn] at hq; cases hq
  · simp only [e]
    refine tendsto_const_nhds.mul (capOf_tendRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n
      (ain_tend F.base j n fun q' hq => ?_))
    rw [hnq] at hq; cases hq; simpa only [e] using ih

theorem uflat_tendRef (j : I) {c : ℕ → ℝ} {c0 : ℝ} (hc : Tendsto c atTop (𝓝 c0)) (hpos : 0 < c0) :
    Tendsto (fun k => F.base.u j (max (c k) (δ (φ k)))) atTop (𝓝 (F.base.u j c0)) := by
  have hm : Tendsto (fun k => max (c k) (δ (φ k))) atTop (𝓝 (max c0 0)) :=
    hc.max (hδ0.comp hφ.tendsto_atTop)
  rw [max_eq_left hpos.le] at hm
  exact ((H.u_cont j).continuousAt (Ioi_mem_nhds hpos)).tendsto.comp hm

theorem astar_nonnegRef (j : I) (n : IHist S) : 0 ≤ astar j n :=
  ge_of_tendsto (hlim j n) (Eventually.of_forall fun _ => A_nonnegRef hEq _ j n)

/-- **The consumption floor holds in the limit.** -/
theorem astar_floorRef (j : I) (n : IHist S) :
    εfRef H j n ≤ cnsA (F.at vstar) (Xstar astar) j (astar j) n := by
  have hc := cnsA_tendRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j
    (pk := fun k => ext (φ k) (a (φ k) j)) (fun q => hlim j q) n
  refine ge_of_tendsto hc ?_
  have hδev : ∀ᶠ k in atTop, δ (φ k) < εfRef H j n :=
    (hδ0.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (εfRef_pos H j n))
  filter_upwards [hδev, hφ.tendsto_atTop.eventually_ge_atTop n.1] with k h1 h2
  have := cns_floor_ref H (hv (φ k)) (hK (φ k)) (hδ (φ k)) (hEq (φ k)).opt j
    (nodeT (φ k) n h2) h1
  rw [cnsA_trunc (F.at (v (φ k))) (H.tr _)] at this
  exact this

theorem astar_posRef (j : I) (n : IHist S) : 0 < cnsA (F.at vstar) (Xstar astar) j (astar j) n :=
  lt_of_lt_of_le (εfRef_pos H j n) (astar_floorRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n)

/-- **The limit plans are feasible** in the economy at the limit votes. -/
theorem astar_feasibleRef (j : I) : Feasible (F.at vstar) (Xstar astar) j (astar j) := fun n => by
  refine ⟨astar_nonnegRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n, ?_⟩
  refine le_of_tendsto_of_tendsto (hlim j n)
    (capA_tendRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j (pk := fun k => ext (φ k) (a (φ k) j))
      (fun q => hlim j q) n) ?_
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop n.1] with k hk
  have := ((hEq (φ k)).feas j (nodeT (φ k) n hk)).2
  rw [capA_trunc (F.at (v (φ k))) (H.tr _)] at this
  rw [show ext (φ k) (a (φ k) j) n = a (φ k) j (nodeT (φ k) n hk) from
    ext_emb (φ k) (a (φ k) j) (nodeT (φ k) n hk)]
  exact this

theorem catch_boundRef (j : I) (b : IHist S → ℝ) (hb : Feasible (F.at vstar) (Xstar astar) j b)
    (hbpos : ∀ n, 0 < cnsA (F.at vstar) (Xstar astar) j b n)
    (hsplice : SpliceableRef F cbar v δ Sp vstar astar j b) (N : ℕ) :
    valN (F.at vstar) (Xstar astar) j b N ≤ valN (F.at vstar) (Xstar astar) j (astar j) N
      + (Λ * (PwRef H j - dsum N (F.base.π j))
        + (QwRef H j - dsum N fun n => F.base.π j n * |F.base.u j (cbar j n)|)) := by
  classical
  set s := sOf (F.at vstar) (Xstar astar) j b with hs_def
  obtain ⟨s', hs', hs'head, hs'tail⟩ := hsplice N
  have hb_eq : ∀ n : IHist S, n.1 < N → acl (F.at vstar) (Xstar astar) j s' n = b n := fun n hn => by
    have := acl_agree (F.at vstar) (Xstar astar) j (s := s) (s' := s') N (fun q hq => by
      rw [H.tr vstar] at hq
      exact (hs'head q hq).symm) n (by rw [H.tr vstar]; exact hn)
    rw [← this]
    exact congrFun (acl_sOf (E := F.at vstar) j hb) n
  -- the heads converge
  have hGb : ∀ n : IHist S, n.1 < N → Tendsto (fun k => F.base.π j n * F.base.u j
      (max (cnsA (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j (acl (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j s') n) (δ (φ k))))
      atTop (𝓝 (F.base.π j n * F.base.u j (cnsA (F.at vstar) (Xstar astar) j b n))) := fun n hn => by
    have hc := cnsA_tendRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j
      (pk := fun k => acl (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j s') (p := acl (F.at vstar) (Xstar astar) j s')
      (fun q => acl_tendRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j s' q) n
    rw [cnsA_congr _ (H.tr _) _ j n (fun q hq => hb_eq q (by omega))] at hc
    exact tendsto_const_nhds.mul (uflat_tendRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j hc (hbpos n))
  have hGa : ∀ n : IHist S, n.1 < N → Tendsto (fun k => F.base.π j n * F.base.u j
      (max (cnsA (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j (ext (φ k) (a (φ k) j)) n) (δ (φ k))))
      atTop (𝓝 (F.base.π j n * F.base.u j (cnsA (F.at vstar) (Xstar astar) j (astar j) n))) := fun n _ => by
    have hc := cnsA_tendRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j (pk := fun k => ext (φ k) (a (φ k) j))
      (fun q => hlim j q) n
    exact tendsto_const_nhds.mul
      (uflat_tendRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j hc (astar_posRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n))
  -- the bound at each large date
  have hev : ∀ᶠ k in atTop,
      dsum N (fun n => F.base.π j n * F.base.u j (max (cnsA (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j
        (acl (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j s') n) (δ (φ k))))
        - (QwRef H j - dsum N fun n => F.base.π j n * |F.base.u j (cbar j n)|)
      ≤ dsum N (fun n => F.base.π j n * F.base.u j (max (cnsA (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j
          (ext (φ k) (a (φ k) j)) n) (δ (φ k))))
        + Λ * (PwRef H j - dsum N (F.base.π j)) := by
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop N] with k hk
    set T := φ k with hT
    set sT : Hist S T → ℝ := fun ν => s' (emb T ν) with hsT_def
    have hsT : sT ∈ Frac := fun ν _ => hs' _ (Set.mem_univ _)
    have hext : ∀ q : IHist S, q.1 ≤ T → ext T sT q = s' q := fun q hq => by
      unfold ext
      rw [dif_pos hq]
      rfl
    set pT := acl (trunc (F.at (v T)) T (δ T)) (Sp T) j sT with hpT_def
    have hpF : Feasible (trunc (F.at (v T)) T (δ T)) (Sp T) j pT :=
      feasible_acl_gen _ _ j hsT (H.F0_nonneg j) fun ν x hx => trunc_capOf_nonneg_ref H (hv T) (hK T) j ν hx
    have hopt := (hEq T).opt j pT hpF
    rw [valA_trunc_eq (F.at (v T)) (H.tr _), valA_trunc_eq (F.at (v T)) (H.tr _), dsum_split (show N ≤ T + 1 by omega),
      dsum_split (show N ≤ T + 1 by omega)] at hopt
    have hpe : ∀ q : IHist S, q.1 ≤ T → ext T pT q = acl (F.at (v T)) (ext T (Sp T)) j s' q := fun q hq => by
      have h1 := acl_trunc (F.at (v T)) (H.tr _) T (δ T) (Sp T) j sT (nodeT T q hq)
      rw [emb_nodeT] at h1
      have h2 : acl (F.at (v T)) (ext T (Sp T)) j (ext T sT) q
          = acl (F.at (v T)) (ext T (Sp T)) j s' q :=
        acl_agree _ _ j (T + 1) (fun m hm => hext m (by
          rw [H.tr (v T)] at hm
          exact Nat.le_of_lt_succ hm)) q (by
          rw [H.tr (v T)]
          exact Nat.lt_succ_of_le hq)
      exact (ext_emb T pT (nodeT T q hq)).trans (h1.trans h2)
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
    have h1 : dIco N (T + 1) (fun n => -(F.base.π j n * |F.base.u j (cbar j n)|))
        ≤ dIco N (T + 1) (fun n => F.base.π j n * F.base.u j
          (max (cnsA (F.at (v T)) (ext T (Sp T)) j (ext T pT) n) (δ T))) := dIco_mono_on fun n hn1 hn2 => by
      have hc : cbar j n ≤ cnsA (F.at (v T)) (ext T (Sp T)) j (ext T pT) n := by
        rw [cnsA_congr _ (H.tr _) _ j n (fun m hm => hpe m (by omega))]
        exact hs'tail T hk n hn1 (by omega)
      have hu := uflat_ref H j (hδ T) (H.cbar_pos j n) hc
      have hp := H.π_pos j n
      nlinarith [neg_abs_le (F.base.u j (cbar j n))]
    rw [dIco_neg] at h1
    have h2 := dIco_le (fun n => mul_nonneg (H.π_pos j n).le (abs_nonneg (F.base.u j (cbar j n))))
      (QwRef_spec H j) (show N ≤ T + 1 by omega)
    -- the tail of the equilibrium plan
    have h3 : dIco N (T + 1) (fun n => F.base.π j n * F.base.u j
          (max (cnsA (F.at (v T)) (ext T (Sp T)) j (ext T (a T j)) n) (δ T)))
        ≤ dIco N (T + 1) (fun n => Λ * F.base.π j n) := dIco_mono_on fun n _ _ => by
      have := H.u_le j (max (cnsA (F.at (v T)) (ext T (Sp T)) j (ext T (a T j)) n) (δ T))
      have := H.π_pos j n
      nlinarith
    rw [dIco_cmul] at h3
    have h4 := mul_le_mul_of_nonneg_left
      (dIco_le (fun n => (H.π_pos j n).le) (PwRef_spec H j) (show N ≤ T + 1 by omega)) H.Λ_nonneg
    linarith
  have hlimb := le_of_tendsto_of_tendsto ((dsum_tend hGb).sub_const _)
    ((dsum_tend hGa).add_const _) hev
  unfold valN
  linarith

/-- The reference plan is feasible in the limit economy. -/
theorem ref_feasible_starRef (j : I) : Feasible (F.at vstar) (Xstar astar) j (ref j) :=
  fun n => ⟨H.ref_nonneg j n,
    H.ref_cap j vstar hvs (Xstar astar) n
      (Kof_starRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim n)⟩

theorem ref_cns_starRef (j : I) (n : IHist S) :
    cbar j n ≤ cnsA (F.at vstar) (Xstar astar) j (ref j) n :=
  H.ref_cns j vstar hvs (Xstar astar) n
    (Kof_starRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim n)

/-- **The limit plan's value is bounded below, uniformly in depth.** The
finite best plans are worth at least the reference plan, hence at least
`-QwRef`; their tails are worth at most `Λ` times the remaining weights. -/
theorem valN_lowerRef (j : I) (N : ℕ) :
    -QwRef H j - Λ * PwRef H j ≤ valN (F.at vstar) (Xstar astar) j (astar j) N := by
  have hGa : ∀ n : IHist S, n.1 < N → Tendsto (fun k => F.base.π j n * F.base.u j
      (max (cnsA (F.at (v (φ k))) (ext (φ k) (Sp (φ k))) j (ext (φ k) (a (φ k) j)) n) (δ (φ k))))
      atTop (𝓝 (F.base.π j n * F.base.u j (cnsA (F.at vstar) (Xstar astar) j (astar j) n))) :=
    fun n _ => by
      have hc := cnsA_tendRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j
        (pk := fun k => ext (φ k) (a (φ k) j)) (fun q => hlim j q) n
      exact tendsto_const_nhds.mul
        (uflat_tendRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j hc
          (astar_posRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j n))
  refine ge_of_tendsto (dsum_tend hGa) ?_
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop N] with k hk
  set T := φ k with hT
  have htot : -QwRef H j ≤ dsum (T + 1) (fun n => F.base.π j n * F.base.u j
      (max (cnsA (F.at (v T)) (ext T (Sp T)) j (ext T (a T j)) n) (δ T))) := by
    have h := opt_value_ge_ref H (hv T) (hK T) (hδ T) (hEq T).opt j
    rwa [valA_trunc_eq (F.at (v T)) (H.tr _)] at h
  have htail : dIco N (T + 1) (fun n => F.base.π j n * F.base.u j
        (max (cnsA (F.at (v T)) (ext T (Sp T)) j (ext T (a T j)) n) (δ T)))
      ≤ Λ * PwRef H j := by
    have h3 : dIco N (T + 1) (fun n => F.base.π j n * F.base.u j
          (max (cnsA (F.at (v T)) (ext T (Sp T)) j (ext T (a T j)) n) (δ T)))
        ≤ dIco N (T + 1) (fun n => Λ * F.base.π j n) := dIco_mono_on fun n _ _ => by
      have := H.u_le j (max (cnsA (F.at (v T)) (ext T (Sp T)) j (ext T (a T j)) n) (δ T))
      have := H.π_pos j n
      nlinarith
    rw [dIco_cmul] at h3
    have h4 := mul_le_mul_of_nonneg_left
      (dIco_le (fun n => (H.π_pos j n).le) (PwRef_spec H j) (show N ≤ T + 1 by omega)) H.Λ_nonneg
    have h5 : 0 ≤ dsum N (F.base.π j) := by
      unfold dsum
      exact Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun h _ => (H.π_pos j _).le
    linarith [h3, h4, mul_nonneg H.Λ_nonneg h5]
  have hsplit := dsum_split (f := fun n => F.base.π j n * F.base.u j
    (max (cnsA (F.at (v T)) (ext T (Sp T)) j (ext T (a T j)) n) (δ T))) (show N ≤ T + 1 by omega)
  linarith

/-- **The limit plan's value is a convergent sum.** -/
theorem value_convergesRef (j : I) :
    ∃ v, Tendsto (fun N => valN (F.at vstar) (Xstar astar) j (astar j) N) atTop (𝓝 v) := by
  set p : ℕ → ℝ := fun N => dsum N (F.base.π j) with hp
  set D : ℕ → ℝ := fun N => dsum N fun n => F.base.π j n * (Λ - F.base.u j (cnsA (F.at vstar) (Xstar astar) j (astar j) n))
    with hD
  have hDeq : ∀ N, D N = Λ * p N - valN (F.at vstar) (Xstar astar) j (astar j) N := fun N => by
    simp only [hD, hp]
    unfold valN
    rw [← dsum_cmul, ← dsum_sub]
    exact dsum_congr fun n _ => by ring
  have hDmono : Monotone D := dsum_mono fun n =>
    mul_nonneg (H.π_pos j n).le (by linarith [H.u_le j (cnsA (F.at vstar) (Xstar astar) j (astar j) n)])
  have hDbdd : ∀ N, D N ≤ QwRef H j + 2 * Λ * PwRef H j := by
    intro N
    have hlow := valN_lowerRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j N
    have hpN : p N ≤ PwRef H j :=
      dsum_le_lim (fun n => (H.π_pos j n).le) (PwRef_spec H j) N
    rw [hDeq]
    have := mul_le_mul_of_nonneg_left hpN H.Λ_nonneg
    linarith
  have hDt := tendsto_atTop_ciSup hDmono ⟨_, Set.forall_mem_range.2 hDbdd⟩
  refine ⟨Λ * PwRef H j - ⨆ N, D N, ?_⟩
  have := ((PwRef_spec H j).const_mul Λ).sub hDt
  refine this.congr fun N => ?_
  rw [hDeq]
  simp only [hp]
  ring

/-- **Catching up.** For every feasible plan with positive consumption and
every `ε > 0`, from some depth on it is worth at most the limit plan plus `ε`. -/
theorem catching_upRef (j : I) (b : IHist S → ℝ) (hb : Feasible (F.at vstar) (Xstar astar) j b)
    (hbpos : ∀ n, 0 < cnsA (F.at vstar) (Xstar astar) j b n)
    (hsplice : SpliceableRef F cbar v δ Sp vstar astar j b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, valN (F.at vstar) (Xstar astar) j b N ≤ valN (F.at vstar) (Xstar astar) j (astar j) N + ε := by
  have hr : Tendsto (fun N => Λ * (PwRef H j - dsum N (F.base.π j))
      + (QwRef H j - dsum N fun n => F.base.π j n * |F.base.u j (cbar j n)|)) atTop (𝓝 0) := by
    have := (((PwRef_spec H j).const_sub (PwRef H j)).const_mul Λ).add
      ((QwRef_spec H j).const_sub (QwRef H j))
    simpa using this
  filter_upwards [hr.eventually (gt_mem_nhds hε)] with N hN
  have := catch_boundRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j b hb hbpos hsplice N
  linarith

end LimitPlan
/-! ## The main theorem for families with a reference floor -/

/-- **The limit for a family of economies with a reference consumption
floor (PARTIAL).** As `family_tree_equilibrium`, with the income floor
replaced by the reference plan of `FHypRef`. Catching up is stated for
spliceable rivals only; that restriction is the exact remaining gap. -/
theorem family_tree_equilibrium_ref [Fintype S] [Fintype I] [Nonempty S] [TopologicalSpace V]
    [FirstCountableTopology V] {F : VEcon S I V} {B : IHist S → Set V}
    {m Mb : IHist S → ℝ} {cbar : I → IHist S → ℝ} {ref : I → IHist S → ℝ} {Λ : ℝ}
    (H : FHypRef F B m Mb cbar ref Λ)
    {δ : ℕ → ℝ} {Sp : ∀ T, Hist S T → ℝ} {a : ∀ T, I → Hist S T → ℝ} {v : ℕ → IHist S → V}
    (hv : ∀ T n, v T n ∈ B n) (hδ : ∀ T, 0 < δ T) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hEq : ∀ T, FinEq (F.at (v T)) T (δ T) (Sp T) (a T))
    (hK : ∀ T n, Kof (trunc (F.at (v T)) T (δ T)) (Sp T) n ∈ Set.Icc (m (emb T n)) (Mb (emb T n))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (astar : I → IHist S → ℝ) (vstar : IHist S → V),
      (∀ n, vstar n ∈ B n) ∧
      (∀ j n, Tendsto (fun k => ext (φ k) (a (φ k) j) n) atTop (𝓝 (astar j n))) ∧
      (∀ n, Tendsto (fun k => v (φ k) n) atTop (𝓝 (vstar n))) ∧
      (∀ n, Kof F.base (Xstar astar) n ∈ Set.Icc (m n) (Mb n)) ∧
      (∀ j, Feasible (F.at vstar) (Xstar astar) j (astar j)) ∧
      (∀ j n, εfRef H j n ≤ cnsA (F.at vstar) (Xstar astar) j (astar j) n) ∧
      (∀ j n, 0 < cnsA (F.at vstar) (Xstar astar) j (astar j) n) ∧
      (∀ j, Feasible (F.at vstar) (Xstar astar) j (ref j)) ∧
      (∀ j n, cbar j n ≤ cnsA (F.at vstar) (Xstar astar) j (ref j) n) ∧
      (∀ j b, Feasible (F.at vstar) (Xstar astar) j b →
        (∀ n, 0 < cnsA (F.at vstar) (Xstar astar) j b n) →
        SpliceableRef F cbar v δ Sp vstar astar j b →
        ∀ ε > 0, ∀ᶠ N in atTop,
          valN (F.at vstar) (Xstar astar) j b N ≤ valN (F.at vstar) (Xstar astar) j (astar j) N + ε) ∧
      (∀ j, ∃ w, Tendsto (fun N => valN (F.at vstar) (Xstar astar) j (astar j) N) atTop (𝓝 w)) := by
  obtain ⟨φ, hφ, astar, vstar, hvs, hlim, hvlim⟩ := limit_existsRef H hv hEq hK
  exact ⟨φ, hφ, astar, vstar, hvs, hlim, hvlim,
    Kof_starRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim,
    astar_feasibleRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim,
    astar_floorRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim,
    astar_posRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim,
    ref_feasible_starRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim,
    ref_cns_starRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim,
    fun j b hb hbpos hsplice ε hε =>
      catching_upRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim j b hb hbpos hsplice ε hε,
    value_convergesRef H hv hδ hδ0 hEq hK hφ hvs hlim hvlim⟩

/-! ## Witness: an owner with no income at any node -/

section WitnessRef

/-- The owner economy: one household, no income, return one, claims
carried at half each date under the reference plan. -/
noncomputable def ownE : TreeEcon (IHist Unit) Unit where
  tr := itree Unit
  K0 := 1
  R := fun _ _ => 1
  y := fun _ _ _ => 0
  F0 := fun _ => 1
  π := fun _ n => (1 / 4 : ℝ) ^ n.1
  u := fun _ c => -max c⁻¹ 1
  κ := fun _ => 1
  dep := 0

/-- The owner family: votes in `[0, 1]` move nothing. -/
noncomputable def ownF : VEcon Unit Unit ℝ where
  base := ownE
  Rv := fun _ _ _ => 1
  yv := fun _ _ _ _ => 0

theorem own_ain_ref (n : IHist Unit) :
    ain ownE () (fun n => (1 / 2 : ℝ) ^ (n.1 + 1)) n = (1 / 2 : ℝ) ^ n.1 := by
  refine Tree.induction ownE.tr
    (fun n => ain ownE () (fun n => (1 / 2 : ℝ) ^ (n.1 + 1)) n = (1 / 2 : ℝ) ^ n.1)
    (fun n hn => ?_) (fun n m hnm _ => ?_) n
  · have hr : n.1 = 0 := by
      have h := ownE.tr.rank_root n hn
      exact h
    unfold ain
    rw [hn, hr]
    norm_num [ownE]
  · have hr : n.1 = m.1 + 1 := ownE.tr.rank_par n m hnm
    unfold ain
    rw [hnm, hr]

theorem own_dsum (c : ℝ) (N : ℕ) :
    dsum N (fun n : IHist Unit => c ^ n.1) = ∑ t ∈ range N, c ^ t := by
  unfold dsum; simp

theorem own_geom (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Tendsto (fun N => dsum N (fun n : IHist Unit => c ^ n.1)) atTop (𝓝 (1 - c)⁻¹) := by
  simp only [own_dsum]
  exact (hasSum_geometric_of_lt_one hc0 hc1).tendsto_sum_nat

/-- **The owner family meets the reference conditions (PROVED).** Income
is zero at every node; the reference plan carries half the claims each
date and consumes the other half. -/
theorem ownF_hypRef :
    FHypRef ownF (fun _ => Set.Icc 0 1) (fun _ => 1 / 2) (fun _ => 1)
      (fun _ n => (1 / 2 : ℝ) ^ (n.1 + 1)) (fun _ n => (1 / 2 : ℝ) ^ (n.1 + 1)) 0 where
  tree := rfl
  B_compact := fun _ => isCompact_Icc
  π_pos := fun _ n => by show (0 : ℝ) < (1 / 4) ^ n.1; positivity
  m_pos := fun _ => by norm_num
  R_cont := fun _ => continuousOn_const
  y_cont := fun _ _ => continuousOn_const
  R_nonneg := fun _ _ _ _ _ => zero_le_one
  y_nonneg := fun _ _ _ _ _ _ => le_rfl
  cbar_pos := fun _ n => by positivity
  ref_nonneg := fun _ n => by positivity
  ref_cap := by
    intro j w _ X n _
    unfold capA capOf Vof
    show (1 / 2 : ℝ) ^ (n.1 + 1)
      ≤ min (1 * (1 * ain ownE () (fun n => (1 / 2 : ℝ) ^ (n.1 + 1)) n + 0)
          + (1 - 1) * (1 - 0) * ain ownE () (fun n => (1 / 2 : ℝ) ^ (n.1 + 1)) n)
        (1 * ain ownE () (fun n => (1 / 2 : ℝ) ^ (n.1 + 1)) n + 0)
    rw [own_ain_ref]
    have h : (0 : ℝ) ≤ (1 / 2) ^ n.1 := by positivity
    rw [pow_succ, le_min_iff]
    constructor <;> linarith
  ref_cns := by
    intro j w _ X n _
    unfold cnsA VA Vof
    show (1 / 2 : ℝ) ^ (n.1 + 1)
      ≤ 1 * ain ownE () (fun n => (1 / 2 : ℝ) ^ (n.1 + 1)) n + 0
        - (1 / 2 : ℝ) ^ (n.1 + 1)
    rw [own_ain_ref, pow_succ]
    linarith [show (0 : ℝ) ≤ (1 / 2) ^ n.1 by positivity]
  F0_nonneg := fun _ => zero_le_one
  F0_sum := by simp [ownF, ownE]
  κ_nonneg := fun _ => zero_le_one
  κ_le := fun _ => le_rfl
  dep_nonneg := le_rfl
  dep_le := zero_le_one
  Λ_nonneg := le_rfl
  u_le := fun _ c => le_trans (w_u_le c) (by norm_num)
  u_cont := fun _ => by
    have h : ContinuousOn (fun c : ℝ => c⁻¹) (Set.Ioi 0) :=
      continuousOn_inv₀.mono fun c (hc : (0 : ℝ) < c) => hc.ne'
    exact (ContinuousOn.sup h continuousOn_const).neg
  u_mono := fun _ c (hc : 0 < c) d (hd : 0 < d) hcd => by
    show -max c⁻¹ 1 ≤ -max d⁻¹ 1
    have := inv_anti₀ hc hcd
    have := max_le_max this (le_refl (1 : ℝ))
    linarith
  low := fun _ L => ⟨1 / (|L| + 1), by positivity, fun c hc hL => by
    show 1 / (|L| + 1) ≤ c
    have h1 : c⁻¹ ≤ |L| := by
      have := le_max_left c⁻¹ 1
      have : -L ≤ |L| := neg_le_abs L
      change L ≤ -max c⁻¹ 1 at hL
      linarith
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 hc.le
    rw [mul_inv_cancel₀ hc.ne'] at this
    nlinarith⟩
  π_sum := fun _ => ⟨(1 - 1 / 4 : ℝ)⁻¹, own_geom (1 / 4) (by norm_num) (by norm_num)⟩
  u_sum := fun _ => ⟨4, by
    have e : (fun n : IHist Unit => ownF.base.π () n
          * |ownF.base.u () ((fun _ n => (1 / 2 : ℝ) ^ (n.1 + 1)) () n)|)
        = fun n => 2 * (1 / 2 : ℝ) ^ n.1 := by
      funext n
      show (1 / 4 : ℝ) ^ n.1 * |-max ((1 / 2 : ℝ) ^ (n.1 + 1))⁻¹ 1| = 2 * (1 / 2) ^ n.1
      have h1 : ((1 / 2 : ℝ) ^ (n.1 + 1))⁻¹ = 2 ^ (n.1 + 1) := by
        rw [← inv_pow]; norm_num
      rw [h1, max_eq_left (by
        have : (1 : ℝ) ≤ 2 ^ n.1 := one_le_pow₀ (by norm_num)
        rw [pow_succ]; linarith)]
      rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (n.1 + 1))]
      rw [show (1 / 4 : ℝ) ^ n.1 = (1 / 2) ^ n.1 * (1 / 2) ^ n.1 by
        rw [← mul_pow]; norm_num]
      rw [pow_succ]
      have h2 : (1 / 2 : ℝ) ^ n.1 * 2 ^ n.1 = 1 := by
        rw [← mul_pow]; norm_num
      linear_combination (2 * (1 / 2 : ℝ) ^ n.1) * h2
    simp only [e]
    have h := own_geom (1 / 2) (by norm_num) (by norm_num)
    have h2 := h.const_mul 2
    rw [show (2 : ℝ) * (1 - 1 / 2)⁻¹ = 4 by norm_num] at h2
    exact h2.congr fun N =>
      (dsum_cmul N 2 (fun n : IHist Unit => (1 / 2 : ℝ) ^ n.1)).symm⟩

/-- **NEGATIVE: no positive income floor.** The owner family meets no
`FHyp` on this box and band, for any income floor: income is zero. -/
theorem ownF_no_income_floor (ybar : Unit → IHist Unit → ℝ) (Λ : ℝ) :
    ¬ FHyp ownF (fun _ => Set.Icc 0 1) (fun _ => 1 / 2) (fun _ => 1) ybar Λ := by
  intro H
  have h1 := H.y_ge () ⟨0, Fin.elim0⟩ 0 (1 / 2) ⟨le_rfl, by norm_num⟩
    ⟨le_rfl, by norm_num⟩
  have h2 := H.ybar_pos () ⟨0, Fin.elim0⟩
  change ybar () ⟨0, Fin.elim0⟩ ≤ 0 at h1
  linarith

/-- **NEGATIVE: the zero plan has no tail floor.** At depth one the zero
plan consumes nothing, below the reference floor. The old splicing
argument therefore does not carry over from the reference plan alone. -/
theorem ownF_zero_tail_NEGATIVE (X : IHist Unit → ℝ) :
    cnsA ownE X () 0 ⟨1, fun _ => ()⟩ = 0
      ∧ ¬ (1 / 2 : ℝ) ^ (1 + 1) ≤ cnsA ownE X () 0 ⟨1, fun _ => ()⟩ := by
  have h : cnsA ownE X () 0 ⟨1, fun _ => ()⟩ = 0 := by
    unfold cnsA VA Vof ain
    simp [ownE, itree, ipar]
  refine ⟨h, by rw [h]; norm_num⟩

end WitnessRef

end CompleteLoopTreeFamilyRef

#print axioms CompleteLoopTreeFamilyRef.fhyp_toRef
#print axioms CompleteLoopTreeFamilyRef.cns_floor_ref
#print axioms CompleteLoopTreeFamilyRef.limit_existsRef
#print axioms CompleteLoopTreeFamilyRef.family_tree_equilibrium_ref
#print axioms CompleteLoopTreeFamilyRef.ownF_hypRef
#print axioms CompleteLoopTreeFamilyRef.ownF_no_income_floor
#print axioms CompleteLoopTreeFamilyRef.ownF_zero_tail_NEGATIVE
