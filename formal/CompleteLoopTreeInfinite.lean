/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopTree

/-!
# No borrowing on the infinite tree of shock histories

Work in progress. This part fixes the objects.

## Objects

- `IHist S`: all finite histories of shocks, the infinite event tree
  `itree S`. The economy on it is a `TreeEcon (IHist S) I` from
  `CompleteLoopTree`, with the true period utility.
- `trunc E T δ`: the economy cut at date `T`, on `Hist S T`, with utility
  flattened below `δ`, as `CompleteLoopTree` needs.
- `emb`, `ext`: a finite history as an infinite one, and a finite profile
  extended by zero.
- `dsum N f`: the sum of `f` over all histories of length below `N`;
  `valN` is a plan's value to depth `N`.
-/

namespace CompleteLoopTreeInf

open CompleteLoopTree Finset Filter Topology

variable {S I : Type*}

/-- All finite histories of shocks. -/
abbrev IHist (S : Type*) := Σ t : ℕ, Fin t → S

/-- Drop the last shock. -/
def ipar (n : IHist S) : Option (IHist S) :=
  if n.1 = 0 then none else some ⟨n.1 - 1, fun i => n.2 (Fin.castLE (Nat.sub_le _ _) i)⟩

/-- **The infinite tree of shock histories.** -/
def itree (S : Type*) : CompleteLoopTree.Tree (IHist S) where
  par := ipar
  rank := fun n => n.1
  rank_par := fun n m h => by
    unfold ipar at h
    split_ifs at h with h0
    cases h
    simp only
    omega
  rank_root := fun n h => by
    unfold ipar at h
    split_ifs at h with h0
    exact h0

/-- A finite history as an infinite one. -/
def emb (T : ℕ) (n : Hist S T) : IHist S := ⟨n.1.val, n.2⟩

/-- A finite profile extended by zero. -/
def ext (T : ℕ) (f : Hist S T → ℝ) (n : IHist S) : ℝ :=
  if h : n.1 ≤ T then f ⟨⟨n.1, by omega⟩, n.2⟩ else 0

theorem ext_emb (T : ℕ) (f : Hist S T → ℝ) (n : Hist S T) : ext T f (emb T n) = f n := by
  unfold ext emb
  exact dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_iff.mp n.1.isLt))

theorem emb_par (T : ℕ) (n : Hist S T) :
    ipar (emb T n) = (histPar n).map (emb T) := by
  unfold ipar histPar emb
  by_cases h : n.1.val = 0
  · simp [h]
  · simp [h]

/-- **The economy cut at date `T`**, with utility flattened below `δ`. -/
def trunc (E : TreeEcon (IHist S) I) (T : ℕ) (δ : ℝ) : TreeEcon (Hist S T) I where
  tr := histTree S T
  K0 := E.K0
  R := fun n => E.R (emb T n)
  y := fun j n => E.y j (emb T n)
  F0 := E.F0
  π := fun j n => E.π j (emb T n)
  u := fun j c => E.u j (max c δ)
  κ := fun n => E.κ (emb T n)
  dep := E.dep

section Bridge

variable (E : TreeEcon (IHist S) I) (hE : E.tr = itree S) (T : ℕ) (δ : ℝ)
include hE

omit hE in
theorem trunc_par (n : Hist S T) : (trunc E T δ).tr.par n = histPar n := rfl

theorem Epar (n : Hist S T) : E.tr.par (emb T n) = (histPar n).map (emb T) := by
  rw [hE]; exact emb_par T n

theorem Kof_trunc (Sp : Hist S T → ℝ) (n : Hist S T) :
    Kof (trunc E T δ) Sp n = Kof E (ext T Sp) (emb T n) := by
  unfold Kof
  rw [trunc_par E, Epar E hE]
  rcases histPar n with _ | m
  · rfl
  · simp only [Option.map_some]; rw [ext_emb]

theorem ain_trunc (j : I) (a : Hist S T → ℝ) (n : Hist S T) :
    ain (trunc E T δ) j a n = ain E j (ext T a) (emb T n) := by
  unfold ain
  rw [trunc_par E, Epar E hE]
  rcases histPar n with _ | m
  · rfl
  · simp only [Option.map_some]; rw [ext_emb]

theorem Vof_trunc (Sp : Hist S T → ℝ) (j : I) (n : Hist S T) (x : ℝ) :
    Vof (trunc E T δ) Sp j n x = Vof E (ext T Sp) j (emb T n) x := by
  unfold Vof; rw [Kof_trunc E hE]; rfl

theorem capOf_trunc (Sp : Hist S T → ℝ) (j : I) (n : Hist S T) (x : ℝ) :
    capOf (trunc E T δ) Sp j n x = capOf E (ext T Sp) j (emb T n) x := by
  unfold capOf; rw [Vof_trunc E hE]; rfl

theorem cnsA_trunc (Sp : Hist S T → ℝ) (j : I) (a : Hist S T → ℝ) (n : Hist S T) :
    cnsA (trunc E T δ) Sp j a n = cnsA E (ext T Sp) j (ext T a) (emb T n) := by
  unfold cnsA VA; rw [ain_trunc E hE, Vof_trunc E hE, ext_emb]

theorem capA_trunc (Sp : Hist S T → ℝ) (j : I) (a : Hist S T → ℝ) (n : Hist S T) :
    capA (trunc E T δ) Sp j a n = capA E (ext T Sp) j (ext T a) (emb T n) := by
  unfold capA; rw [ain_trunc E hE, capOf_trunc E hE]

/-- Claims under fractions on the cut economy are claims under the extended
fractions on the infinite one. -/
theorem acl_trunc (Sp : Hist S T → ℝ) (j : I) (s : Hist S T → ℝ) (n : Hist S T) :
    acl (trunc E T δ) Sp j s n = acl E (ext T Sp) j (ext T s) (emb T n) := by
  refine Tree.induction (trunc E T δ).tr
    (fun n => acl (trunc E T δ) Sp j s n = acl E (ext T Sp) j (ext T s) (emb T n))
    (fun n hn => ?_) (fun n m hnm ih => ?_) n
  · rw [acl_eq, acl_eq, capA, capA, ext_emb, capOf_trunc E hE]
    congr 2
    unfold ain
    rw [Epar E hE, ← trunc_par E T δ, hn]
    rfl
  · rw [acl_eq, acl_eq, capA, capA, ext_emb, capOf_trunc E hE]
    congr 2
    unfold ain
    rw [Epar E hE, ← trunc_par E T δ, hnm]
    exact ih

end Bridge

/-- The sum of `f` over all histories of length below `N`. -/
noncomputable def dsum [Fintype S] (N : ℕ) (f : IHist S → ℝ) : ℝ :=
  ∑ t ∈ range N, ∑ h : Fin t → S, f ⟨t, h⟩

/-- A plan's value to depth `N`. -/
noncomputable def valN [Fintype S] (E : TreeEcon (IHist S) I) (Sp : IHist S → ℝ) (j : I)
    (a : IHist S → ℝ) (N : ℕ) : ℝ :=
  dsum N fun n => E.π j n * E.u j (cnsA E Sp j a n)

/-- The cut economy's sums are sums to depth `T + 1`. -/
theorem sum_trunc [Fintype S] (T : ℕ) (f : IHist S → ℝ) :
    ∑ n : Hist S T, f (emb T n) = dsum (T + 1) f := by
  unfold dsum
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun t => ∑ h : Fin t → S, f ⟨t, h⟩)]
  rfl



/-! ## Sums to a depth -/

section DSum

variable [Fintype S]

/-- The sum over histories with length in `[N, M)`. -/
noncomputable def dIco (N M : ℕ) (f : IHist S → ℝ) : ℝ :=
  ∑ t ∈ Ico N M, ∑ h : Fin t → S, f ⟨t, h⟩

theorem dsum_split {N M : ℕ} (h : N ≤ M) (f : IHist S → ℝ) :
    dsum M f = dsum N f + dIco N M f := by
  unfold dsum dIco
  exact (Finset.sum_range_add_sum_Ico _ h).symm

theorem dsum_mono {f : IHist S → ℝ} (hf : ∀ n, 0 ≤ f n) : Monotone fun N => dsum N f := by
  intro N M h
  simp only
  rw [dsum_split h]
  have : 0 ≤ dIco N M f := Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun h _ => hf _
  linarith

theorem dsum_le_lim {f : IHist S → ℝ} (hf : ∀ n, 0 ≤ f n) {P : ℝ}
    (hP : Tendsto (fun N => dsum N f) atTop (𝓝 P)) (N : ℕ) : dsum N f ≤ P :=
  (dsum_mono hf).ge_of_tendsto hP N

theorem dIco_le {f : IHist S → ℝ} (hf : ∀ n, 0 ≤ f n) {P : ℝ}
    (hP : Tendsto (fun N => dsum N f) atTop (𝓝 P)) {N M : ℕ} (h : N ≤ M) :
    dIco N M f ≤ P - dsum N f := by
  have := dsum_le_lim hf hP M
  rw [dsum_split h] at this
  linarith

theorem dIco_mono {f g : IHist S → ℝ} (hfg : ∀ n, f n ≤ g n) (N M : ℕ) :
    dIco N M f ≤ dIco N M g :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hfg _

theorem dsum_mono' {f g : IHist S → ℝ} (hfg : ∀ n, f n ≤ g n) (N : ℕ) : dsum N f ≤ dsum N g :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hfg _

end DSum

/-! ## The conditions -/

/-- **A finite-date equilibrium** of the economy cut at `T`: plans that are
feasible and best among feasible plans, with capital at every node equal to
the claims carried into it. -/
structure FinEq [Fintype S] [Fintype I] (E : TreeEcon (IHist S) I) (T : ℕ) (δ : ℝ)
    (Sp : Hist S T → ℝ) (a : I → Hist S T → ℝ) : Prop where
  feas : ∀ j, Feasible (trunc E T δ) Sp j (a j)
  opt : ∀ j b, Feasible (trunc E T δ) Sp j b →
    valA (trunc E T δ) Sp j b ≤ valA (trunc E T δ) Sp j (a j)
  clear : ∀ n, Sp n = ∑ j, a j n

/-- **The conditions on the infinite economy.** Capital at node `n` is in
`[m n, Mb n]` with `m n > 0`; the return and income need only be
continuous there, with the return nonnegative and each household's income
at least `ybar j n > 0`. Utility is bounded above by `Λ ≥ 0`, increasing
and continuous on `(0, ∞)`, and runs to minus infinity at zero
consumption (`low`): this is CRRA with curvature above one. The weights
and the weighted utility of income are summable over histories. -/
structure IHyp [Fintype S] (E : TreeEcon (IHist S) I) (m Mb : IHist S → ℝ)
    (ybar : I → IHist S → ℝ) (Λ : ℝ) : Prop where
  tree : E.tr = itree S
  π_pos : ∀ j n, 0 < E.π j n
  m_pos : ∀ n, 0 < m n
  R_cont : ∀ n, ContinuousOn (E.R n) (Set.Icc (m n) (Mb n))
  y_cont : ∀ j n, ContinuousOn (E.y j n) (Set.Icc (m n) (Mb n))
  R_nonneg : ∀ n K, K ∈ Set.Icc (m n) (Mb n) → 0 ≤ E.R n K
  y_ge : ∀ j n K, K ∈ Set.Icc (m n) (Mb n) → ybar j n ≤ E.y j n K
  ybar_pos : ∀ j n, 0 < ybar j n
  F0_nonneg : ∀ j, 0 ≤ E.F0 j
  κ_nonneg : ∀ n, 0 ≤ E.κ n
  κ_le : ∀ n, E.κ n ≤ 1
  dep_nonneg : 0 ≤ E.dep
  dep_le : E.dep ≤ 1
  Λ_nonneg : 0 ≤ Λ
  u_le : ∀ j c, E.u j c ≤ Λ
  u_cont : ∀ j, ContinuousOn (E.u j) (Set.Ioi 0)
  u_mono : ∀ j, MonotoneOn (E.u j) (Set.Ioi 0)
  low : ∀ j (L : ℝ), ∃ ε > 0, ∀ c, 0 < c → L ≤ E.u j c → ε ≤ c
  π_sum : ∀ j, ∃ P, Tendsto (fun N => dsum N (E.π j)) atTop (𝓝 P)
  u_sum : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n => E.π j n * |E.u j (ybar j n)|) atTop (𝓝 Q)

end CompleteLoopTreeInf
