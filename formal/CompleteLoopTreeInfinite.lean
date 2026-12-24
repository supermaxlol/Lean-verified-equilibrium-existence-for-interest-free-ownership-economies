/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopTree

/-!
# No borrowing on the infinite tree of shock histories

**Status: PROVED.**

The event tree of `CompleteLoopTree` runs to a fixed last date. Here it has
no last date. Finite equilibria at growing dates `T` converge, node by node,
to an equilibrium on the infinite tree.

## Objects

- `IHist S`: all finite histories of shocks, the infinite event tree
  `itree S`. The economy on it is a `TreeEcon (IHist S) I` from
  `CompleteLoopTree`, with the true period utility. The return `R n` and the
  income `y j n` at a node stay general functions of capital there, so the
  production economy on the tree fits.
- `trunc E T δ`: the economy cut at date `T`, with utility flattened below
  `δ`, as `CompleteLoopTree` needs.
- `dsum N f`: the sum of `f` over all histories of length below `N`;
  `valN` is a plan's value to depth `N`.
- `IHyp`: the conditions. Capital at node `n` in `[m n, Mb n]` with
  `m n > 0`; `R` and `y` continuous there; an income floor `ybar j n > 0`
  at each node; claims at the root adding up to starting capital; utility
  bounded above, continuous and increasing on
  `c > 0`, and going to minus infinity at zero (`low`); summed weights and
  summed weighted utility of the income floor both finite.

## Results

- PROVED `cns_floor`: the consumption floor `εf j n > 0` at each node, the
  same at every date `T`. It is derived by comparing with the plan that
  carries no claims, not assumed.
- PROVED `limit_exists`: finite equilibria converge at every node along a
  subsequence of dates.
- PROVED `infinite_tree_equilibrium`: the limit plans keep capital in the
  node bounds, with capital equal to total claims; are feasible with no
  borrowing; keep consumption above the floor; catch up with every feasible
  plan with positive consumption (`catch_bound` gives the remainder); and
  have convergent values.
- PROVED `infinite_witness` (thin): all conditions hold together in a line
  tree with one household and satiated utility `-max (1/c) 1`.
- NEGATIVE `no_discount_NEGATIVE`: with weight one at every date, no plan
  has a convergent value, so the summed weights cannot be dropped.

## Gaps, named

- The finite equilibria at every date, with capital in the node bounds,
  are inputs (`hEq`, `hK`). `CompleteLoopTree.tree_equilibrium` gives
  finite equilibria but its conditions exclude production near zero
  capital; the production economy on finite trees, with node floors, is
  the capital range worker's (`CompleteLoopTreeRange`). Joining the two is
  next.
- Curvature below one is excluded: there utility is bounded below at zero
  and `low` fails, so the consumption floor is not derived.
- Optimality is catching up, among rival plans with positive consumption
  at every node. Rival plans cannot borrow.
- Goods balance at each node is not restated for the limit.
- The witness is thin: satiation makes the finite equilibria easy to
  write down. It is not the production economy.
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
structure IHyp [Fintype S] [Fintype I] (E : TreeEcon (IHist S) I) (m Mb : IHist S → ℝ)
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
  F0_sum : ∑ j, E.F0 j = E.K0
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


/-! ## The consumption floor -/

/-- The most a household can carry out is never negative. -/
theorem capOf_nonneg_gen {Nd : Type*} (E' : TreeEcon Nd I) (Sp : Nd → ℝ) (j : I) (n : Nd)
    {x : ℝ} (hx : 0 ≤ x) (hR : 0 ≤ E'.R n (Kof E' Sp n)) (hy : 0 ≤ E'.y j n (Kof E' Sp n))
    (hκ0 : 0 ≤ E'.κ n) (hκ1 : E'.κ n ≤ 1) (hd : E'.dep ≤ 1) : 0 ≤ capOf E' Sp j n x := by
  have hV : 0 ≤ Vof E' Sp j n x := by unfold Vof; positivity
  unfold capOf
  refine le_min ?_ hV
  have h1 := mul_nonneg hκ0 hV
  have h2 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - E'.κ n) (by linarith : 0 ≤ 1 - E'.dep)) hx
  linarith

section Floor

variable [Fintype S] [Fintype I] {E : TreeEcon (IHist S) I} {m Mb : IHist S → ℝ}
  {ybar : I → IHist S → ℝ} {Λ : ℝ} (H : IHyp E m Mb ybar Λ)
include H

/-- The limit of the summed weights. -/
noncomputable def Pw (j : I) : ℝ := Classical.choose (H.π_sum j)

/-- The limit of the summed weighted utility of income. -/
noncomputable def Qw (j : I) : ℝ := Classical.choose (H.u_sum j)

theorem Pw_spec (j : I) : Tendsto (fun N => dsum N (E.π j)) atTop (𝓝 (Pw H j)) :=
  Classical.choose_spec (H.π_sum j)

theorem Qw_spec (j : I) :
    Tendsto (fun N => dsum N fun n => E.π j n * |E.u j (ybar j n)|) atTop (𝓝 (Qw H j)) :=
  Classical.choose_spec (H.u_sum j)

/-- The floor on consumption at a node, the same at every date. -/
noncomputable def εf (j : I) (n : IHist S) : ℝ :=
  Classical.choose (H.low j ((-Qw H j - Λ * Pw H j) / E.π j n))

theorem εf_pos (j : I) (n : IHist S) : 0 < εf H j n :=
  (Classical.choose_spec (H.low j ((-Qw H j - Λ * Pw H j) / E.π j n))).1

theorem εf_spec (j : I) (n : IHist S) {c : ℝ} (hc : 0 < c)
    (hL : (-Qw H j - Λ * Pw H j) / E.π j n ≤ E.u j c) : εf H j n ≤ c :=
  (Classical.choose_spec (H.low j ((-Qw H j - Λ * Pw H j) / E.π j n))).2 c hc hL

variable {T : ℕ} {δ : ℝ} {Sp : Hist S T → ℝ}
  (hK : ∀ n, Kof (trunc E T δ) Sp n ∈ Set.Icc (m (emb T n)) (Mb (emb T n)))
include hK

theorem trunc_capOf_nonneg (j : I) (n : Hist S T) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ capOf (trunc E T δ) Sp j n x :=
  capOf_nonneg_gen _ _ j n hx (H.R_nonneg _ _ (hK n))
    (le_trans (H.ybar_pos j _).le (H.y_ge j _ _ (hK n))) (H.κ_nonneg _) (H.κ_le _) H.dep_le

theorem zero_feasible (j : I) : Feasible (trunc E T δ) Sp j 0 := fun n => by
  refine ⟨le_rfl, ?_⟩
  unfold capA
  refine trunc_capOf_nonneg H hK j n ?_
  unfold ain
  rcases (trunc E T δ).tr.par n with _ | p
  · exact H.F0_nonneg j
  · exact le_rfl

/-- Under the zero plan a household consumes at least its income floor. -/
theorem zero_cns_ge (j : I) (n : Hist S T) : ybar j (emb T n) ≤ cnsA (trunc E T δ) Sp j 0 n := by
  unfold cnsA VA Vof
  have hx : 0 ≤ ain (trunc E T δ) j 0 n := by
    unfold ain
    rcases (trunc E T δ).tr.par n with _ | p
    · exact H.F0_nonneg j
    · exact le_rfl
  have := mul_nonneg (H.R_nonneg _ _ (hK n)) hx
  have := H.y_ge j _ _ (hK n)
  simp only [Pi.zero_apply, sub_zero]
  show ybar j (emb T n) ≤ E.R (emb T n) _ * _ + E.y j (emb T n) _
  linarith

omit hK in
/-- The flattened utility is at least the utility of a lower positive level. -/
theorem uflat_ge (j : I) (hδ : 0 < δ) {c z : ℝ} (hz : 0 < z) (hzc : z ≤ c) :
    E.u j z ≤ E.u j (max c δ) :=
  H.u_mono j hz (lt_of_lt_of_le hδ (le_max_right _ _)) (le_trans hzc (le_max_left _ _))

/-- **The floor on flattened utility at every node, the same at every date.** -/
theorem uflat_floor (hδ : 0 < δ) {a : I → Hist S T → ℝ}
    (hopt : ∀ j b, Feasible (trunc E T δ) Sp j b →
      valA (trunc E T δ) Sp j b ≤ valA (trunc E T δ) Sp j (a j)) (j : I) (n : Hist S T) :
    -Qw H j - Λ * Pw H j ≤ E.π j (emb T n) * E.u j (max (cnsA (trunc E T δ) Sp j (a j) n) δ) := by
  classical
  have h0 := hopt j 0 (zero_feasible H hK j)
  -- the zero plan is worth at least `-Q`
  have hv0 : -Qw H j ≤ valA (trunc E T δ) Sp j 0 := by
    have hq := dsum_le_lim (fun n => mul_nonneg (H.π_pos j n).le (abs_nonneg _)) (Qw_spec H j) (T + 1)
    rw [← sum_trunc] at hq
    unfold valA
    rw [← neg_le_neg_iff, neg_neg, ← Finset.sum_neg_distrib]
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) hq
    have hu := uflat_ge H j hδ (H.ybar_pos j _) (zero_cns_ge H hK j n)
    have hp := H.π_pos j (emb T n)
    show -(E.π j (emb T n) * E.u j (max _ δ)) ≤ E.π j (emb T n) * |E.u j (ybar j (emb T n))|
    nlinarith [neg_abs_le (E.u j (ybar j (emb T n)))]
  -- the best plan is worth at most its value at `n` plus `Λ` times the other weights
  have hvA : valA (trunc E T δ) Sp j (a j)
      ≤ E.π j (emb T n) * E.u j (max (cnsA (trunc E T δ) Sp j (a j) n) δ) + Λ * Pw H j := by
    unfold valA
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
    have hp := dsum_le_lim (fun n => (H.π_pos j n).le) (Pw_spec H j) (T + 1)
    rw [← sum_trunc] at hp
    have hrest : ∑ x ∈ Finset.univ.erase n, (trunc E T δ).π j x * (trunc E T δ).u j
        (cnsA (trunc E T δ) Sp j (a j) x) ≤ Λ * ∑ x : Hist S T, E.π j (emb T x) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ x ∈ Finset.univ.erase n, Λ * E.π j (emb T x) :=
            Finset.sum_le_sum fun x _ => by
              have := H.u_le j (max (cnsA (trunc E T δ) Sp j (a j) x) δ)
              have hp := H.π_pos j (emb T x)
              show E.π j (emb T x) * E.u j _ ≤ _
              nlinarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun x _ _ => mul_nonneg H.Λ_nonneg (H.π_pos j _).le
    have := mul_le_mul_of_nonneg_left hp H.Λ_nonneg
    show E.π j (emb T n) * E.u j _ + _ ≤ _
    linarith
  linarith

/-- **The consumption floor.** Once the utility floor `δ` is below `εf`,
consumption at node `n` is at least `εf j n`, whatever the date `T`. -/
theorem cns_floor (hδ : 0 < δ) {a : I → Hist S T → ℝ}
    (hopt : ∀ j b, Feasible (trunc E T δ) Sp j b →
      valA (trunc E T δ) Sp j b ≤ valA (trunc E T δ) Sp j (a j)) (j : I) (n : Hist S T)
    (hsmall : δ < εf H j (emb T n)) : εf H j (emb T n) ≤ cnsA (trunc E T δ) Sp j (a j) n := by
  have hfl := uflat_floor H hK hδ hopt j n
  have hp := H.π_pos j (emb T n)
  have hL : (-Qw H j - Λ * Pw H j) / E.π j (emb T n)
      ≤ E.u j (max (cnsA (trunc E T δ) Sp j (a j) n) δ) := by
    rw [div_le_iff₀ hp]; linarith
  have := εf_spec H j (emb T n) (lt_of_lt_of_le hδ (le_max_right _ _)) hL
  rcases le_total (cnsA (trunc E T δ) Sp j (a j) n) δ with h | h
  · rw [max_eq_right h] at this; linarith
  · rwa [max_eq_left h] at this

end Floor


/-! ## The limit, node by node -/

section Limit

/-- A child of a node: add one shock. -/
noncomputable def chd [Nonempty S] (n : IHist S) : IHist S :=
  ⟨n.1 + 1, Fin.snoc (α := fun _ => S) n.2 (Classical.arbitrary S)⟩

theorem ipar_chd [Nonempty S] (n : IHist S) : ipar (chd n) = some n := by
  unfold ipar chd
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Option.some.injEq]
  refine Sigma.ext (by simp) ?_
  rw [Fin.heq_fun_iff (by simp)]
  intro i
  have hi : (i : ℕ) < n.1 := by have := i.2; simp only [Nat.add_sub_cancel] at this; omega
  simp only [Fin.snoc, Fin.val_castLE, hi, ↓reduceDIte, cast_eq]
  exact congrArg n.snd (Fin.ext (by simp))

/-- A node of length at most `T` as a node of the cut tree. -/
def nodeT (T : ℕ) (n : IHist S) (h : n.1 ≤ T) : Hist S T := ⟨⟨n.1, by omega⟩, n.2⟩

theorem emb_nodeT (T : ℕ) (n : IHist S) (h : n.1 ≤ T) : emb T (nodeT T n h) = n := rfl

theorem ext_sum [Fintype I] (T : ℕ) (a : I → Hist S T → ℝ) (n : IHist S) :
    ext T (fun ν => ∑ j, a j ν) n = ∑ j, ext T (a j) n := by
  unfold ext; split_ifs <;> simp

variable [Fintype S] [Fintype I] {E : TreeEcon (IHist S) I} {m Mb : IHist S → ℝ}
  {ybar : I → IHist S → ℝ} {Λ : ℝ} (H : IHyp E m Mb ybar Λ)
  {δ : ℕ → ℝ} {Sp : ∀ T, Hist S T → ℝ} {a : ∀ T, I → Hist S T → ℝ}
  (hEq : ∀ T, FinEq E T (δ T) (Sp T) (a T))
  (hK : ∀ T n, Kof (trunc E T (δ T)) (Sp T) n ∈ Set.Icc (m (emb T n)) (Mb (emb T n)))
include H hEq hK

omit H hK in
theorem X_eq (T : ℕ) : ext T (Sp T) = fun n => ∑ j, ext T (a T j) n := by
  funext n
  rw [← ext_sum]
  congr 1
  funext ν
  exact (hEq T).clear ν

omit hEq in
theorem Kof_mem_inf (T : ℕ) (n : IHist S) (h : n.1 ≤ T) :
    Kof E (ext T (Sp T)) n ∈ Set.Icc (m n) (Mb n) := by
  have := hK T (nodeT T n h)
  rwa [Kof_trunc E H.tree, emb_nodeT] at this

omit hEq in
/-- Capital carried out of a node is capital at its child. -/
theorem X_le [Nonempty S] (T : ℕ) (n : IHist S) (h : n.1 < T) : ext T (Sp T) n ≤ Mb (chd n) := by
  have hm := (Kof_mem_inf H hK T (chd n) (by unfold chd; simp only; omega)).2
  have e : Kof E (ext T (Sp T)) (chd n) = ext T (Sp T) n := by
    unfold Kof
    rw [show E.tr.par (chd n) = some n by rw [H.tree]; exact ipar_chd n]
  rwa [e] at hm

omit H hK in
theorem A_nonneg (T : ℕ) (j : I) (n : IHist S) : 0 ≤ ext T (a T j) n := by
  unfold ext; split_ifs
  · exact ((hEq T).feas j _).1
  · exact le_rfl

theorem A_le [Nonempty S] (T : ℕ) (j : I) (n : IHist S) (h : n.1 < T) :
    ext T (a T j) n ≤ Mb (chd n) := by
  refine le_trans ?_ (X_le H hK T n h)
  rw [X_eq hEq]
  show _ ≤ ∑ i, ext T (a T i) n
  exact Finset.single_le_sum (fun i _ => A_nonneg hEq T i n) (Finset.mem_univ j)

/-- **The node-by-node limit exists** along a subsequence of dates. -/
theorem limit_exists [Nonempty S] :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ astar : I → IHist S → ℝ,
      ∀ j n, Tendsto (fun k => ext (φ k) (a (φ k) j) n) atTop (𝓝 (astar j n)) := by
  set Z : ℕ → I × IHist S → ℝ := fun T c => if c.2.1 < T then ext T (a T c.1) c.2 else 0
  set Kset : Set (I × IHist S → ℝ) := Set.pi Set.univ fun c => Set.Icc 0 (Mb (chd c.2))
  have hKc : IsCompact Kset := isCompact_univ_pi fun _ => isCompact_Icc
  have hZ : ∀ T, Z T ∈ Kset := fun T c _ => by
    simp only [Z]
    split_ifs with h
    · exact ⟨A_nonneg hEq T c.1 c.2, A_le H hEq hK T c.1 c.2 h⟩
    · exact ⟨le_rfl, le_trans (A_nonneg hEq (c.2.1 + 1) c.1 c.2)
        (A_le H hEq hK _ c.1 c.2 (by omega))⟩
  obtain ⟨z, -, φ, hφ, hlim⟩ := hKc.tendsto_subseq hZ
  refine ⟨φ, hφ, fun j n => z (j, n), fun j n => ?_⟩
  have hc := ((continuous_apply (j, n)).tendsto z).comp hlim
  refine hc.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop n.1] with k hk
  simp only [Function.comp, Z, hk, ↓reduceIte]

end Limit


/-! ## General tools for the limit -/

section Tools

/-- Incoming claims are not negative when the plan is not. -/
theorem ain_nonneg_gen {Nd : Type*} (E' : TreeEcon Nd I) (j : I) {p : Nd → ℝ}
    (hF : 0 ≤ E'.F0 j) (hp : ∀ n, 0 ≤ p n) (n : Nd) : 0 ≤ ain E' j p n := by
  unfold ain
  rcases E'.tr.par n with _ | m
  · exact hF
  · exact hp m

/-- **Saved fractions give a feasible plan** whenever the limit is never negative. -/
theorem feasible_acl_gen {Nd : Type*} (E' : TreeEcon Nd I) (S' : Nd → ℝ) (j : I) {s : Nd → ℝ}
    (hs : s ∈ Frac) (hF : 0 ≤ E'.F0 j) (hcap : ∀ n x, 0 ≤ x → 0 ≤ capOf E' S' j n x) :
    Feasible E' S' j (acl E' S' j s) := by
  have hnn : ∀ n, 0 ≤ acl E' S' j s n := fun n => by
    refine Tree.induction E'.tr (fun n => 0 ≤ acl E' S' j s n) (fun n hn => ?_)
      (fun n m hnm ih => ?_) n
    · rw [acl_eq]
      refine mul_nonneg (hs n (Set.mem_univ n)).1 (hcap n _ ?_)
      unfold ain; rw [hn]; exact hF
    · rw [acl_eq]
      refine mul_nonneg (hs n (Set.mem_univ n)).1 (hcap n _ ?_)
      unfold ain; rw [hnm]; exact ih
  intro n
  refine ⟨hnn n, ?_⟩
  have hc := hcap n _ (ain_nonneg_gen E' j hF hnn n)
  rw [acl_eq]
  unfold capA at hc ⊢
  have h1 := (hs n (Set.mem_univ n)).2
  nlinarith

/-- Claims under two sets of fractions agree below depth `N` when the
fractions agree there. -/
theorem acl_agree {Nd : Type*} (E' : TreeEcon Nd I) (S' : Nd → ℝ) (j : I) {s s' : Nd → ℝ}
    (N : ℕ) (hss : ∀ n, E'.tr.rank n < N → s n = s' n) (n : Nd) (hn : E'.tr.rank n < N) :
    acl E' S' j s n = acl E' S' j s' n := by
  refine Tree.induction E'.tr (fun n => E'.tr.rank n < N → acl E' S' j s n = acl E' S' j s' n)
    (fun n hr _ => ?_) (fun n m hnm ih hn => ?_) n hn
  · rw [acl_eq, acl_eq E' S' j s', hss n (by rw [E'.tr.rank_root n hr]; omega)]
    unfold capA ain; rw [hr]
  · have := E'.tr.rank_par n m hnm
    rw [acl_eq, acl_eq E' S' j s', hss n hn]
    unfold capA ain; rw [hnm]; simp only; rw [ih (by omega)]

variable [Fintype S]

theorem dsum_tend {α : Type*} {l : Filter α} {f : α → IHist S → ℝ} {g : IHist S → ℝ} {N : ℕ}
    (h : ∀ n : IHist S, n.1 < N → Tendsto (fun k => f k n) l (𝓝 (g n))) :
    Tendsto (fun k => dsum N (f k)) l (𝓝 (dsum N g)) := by
  unfold dsum
  exact tendsto_finsetSum _ fun t ht => tendsto_finsetSum _ fun h' _ =>
    h ⟨t, h'⟩ (Finset.mem_range.1 ht)

theorem dIco_mono_on {f g : IHist S → ℝ} {N M : ℕ}
    (hfg : ∀ n : IHist S, N ≤ n.1 → n.1 < M → f n ≤ g n) : dIco N M f ≤ dIco N M g :=
  Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun h' _ =>
    hfg ⟨t, h'⟩ (Finset.mem_Ico.1 ht).1 (Finset.mem_Ico.1 ht).2

theorem dIco_neg (N M : ℕ) (f : IHist S → ℝ) : dIco N M (fun n => -f n) = -dIco N M f := by
  unfold dIco; simp [Finset.sum_neg_distrib]

theorem dIco_cmul (N M : ℕ) (c : ℝ) (f : IHist S → ℝ) :
    dIco N M (fun n => c * f n) = c * dIco N M f := by
  unfold dIco; simp [Finset.mul_sum]

theorem dsum_sub (N : ℕ) (f g : IHist S → ℝ) :
    dsum N (fun n => f n - g n) = dsum N f - dsum N g := by
  unfold dsum; simp [Finset.sum_sub_distrib]

theorem dsum_cmul (N : ℕ) (c : ℝ) (f : IHist S → ℝ) :
    dsum N (fun n => c * f n) = c * dsum N f := by
  unfold dsum; simp [Finset.mul_sum]

theorem dsum_neg (N : ℕ) (f : IHist S → ℝ) : dsum N (fun n => -f n) = -dsum N f := by
  unfold dsum; simp [Finset.sum_neg_distrib]

theorem dsum_congr {f g : IHist S → ℝ} {N : ℕ} (h : ∀ n : IHist S, n.1 < N → f n = g n) :
    dsum N f = dsum N g :=
  Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun h' _ =>
    h ⟨t, h'⟩ (Finset.mem_range.1 ht)

variable (E : TreeEcon (IHist S) I) (hE : E.tr = itree S)
include hE

omit [Fintype S] in
/-- Consumption at a node depends only on the plan at the node and above it. -/
theorem cnsA_congr (X : IHist S → ℝ) (j : I) {f g : IHist S → ℝ} (n : IHist S)
    (h : ∀ m : IHist S, m.1 ≤ n.1 → f m = g m) : cnsA E X j f n = cnsA E X j g n := by
  have hn := h n le_rfl
  unfold cnsA VA ain
  rcases hp : E.tr.par n with _ | p
  · simp only [hn]
  · have hr := (itree S).rank_par n p (hE ▸ hp)
    change n.1 = p.1 + 1 at hr
    simp only [hn, h p (by omega)]

/-- The value of a plan in the cut economy, as a sum to depth `T + 1`. -/
theorem valA_trunc_eq (T : ℕ) (δ : ℝ) (Sp : Hist S T → ℝ) (j : I) (p : Hist S T → ℝ) :
    valA (trunc E T δ) Sp j p =
      dsum (T + 1) fun n => E.π j n * E.u j (max (cnsA E (ext T Sp) j (ext T p) n) δ) := by
  unfold valA
  rw [← sum_trunc]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [cnsA_trunc E hE]
  rfl

end Tools


/-! ## The limit plan -/

/-- Total claims at a node. -/
def Xstar [Fintype I] (astar : I → IHist S → ℝ) (n : IHist S) : ℝ := ∑ j, astar j n

/-- Incoming claims converge when the plans converge at the parent. -/
theorem ain_tend {Nd : Type*} (E' : TreeEcon Nd I) (j : I) {pk : ℕ → Nd → ℝ} {p : Nd → ℝ}
    (n : Nd) (h : ∀ q, E'.tr.par n = some q → Tendsto (fun k => pk k q) atTop (𝓝 (p q))) :
    Tendsto (fun k => ain E' j (pk k) n) atTop (𝓝 (ain E' j p n)) := by
  unfold ain
  rcases hp : E'.tr.par n with _ | q
  · exact tendsto_const_nhds
  · exact h q hp

section LimitPlan

variable [Fintype S] [Fintype I] {E : TreeEcon (IHist S) I} {m Mb : IHist S → ℝ}
  {ybar : I → IHist S → ℝ} {Λ : ℝ} (H : IHyp E m Mb ybar Λ)
  {δ : ℕ → ℝ} {Sp : ∀ T, Hist S T → ℝ} {a : ∀ T, I → Hist S T → ℝ}
  (hδ : ∀ T, 0 < δ T) (hδ0 : Tendsto δ atTop (𝓝 0))
  (hEq : ∀ T, FinEq E T (δ T) (Sp T) (a T))
  (hK : ∀ T n, Kof (trunc E T (δ T)) (Sp T) n ∈ Set.Icc (m (emb T n)) (Mb (emb T n)))
  {φ : ℕ → ℕ} (hφ : StrictMono φ) {astar : I → IHist S → ℝ}
  (hlim : ∀ j n, Tendsto (fun k => ext (φ k) (a (φ k) j) n) atTop (𝓝 (astar j n)))
include H hδ hδ0 hEq hK hφ hlim

set_option linter.unusedSectionVars false in
theorem Kof_tend (n : IHist S) :
    Tendsto (fun k => Kof E (ext (φ k) (Sp (φ k))) n) atTop (𝓝 (Kof E (Xstar astar) n)) := by
  unfold Kof Xstar
  rcases E.tr.par n with _ | p
  · exact tendsto_const_nhds
  · have e : ∀ k, ext (φ k) (Sp (φ k)) p = ∑ j, ext (φ k) (a (φ k) j) p := fun k => by
      rw [X_eq hEq]
    simp only [e]
    exact tendsto_finsetSum _ fun j _ => hlim j p

set_option linter.unusedSectionVars false in
theorem Kof_ev (n : IHist S) :
    ∀ᶠ k in atTop, Kof E (ext (φ k) (Sp (φ k))) n ∈ Set.Icc (m n) (Mb n) :=
  (hφ.tendsto_atTop.eventually_ge_atTop n.1).mono fun k hk => Kof_mem_inf H hK (φ k) n hk

theorem Kof_star (n : IHist S) : Kof E (Xstar astar) n ∈ Set.Icc (m n) (Mb n) :=
  isClosed_Icc.mem_of_tendsto (Kof_tend H hδ hδ0 hEq hK hφ hlim n) (Kof_ev H hδ hδ0 hEq hK hφ hlim n)

theorem Vof_tend (j : I) (n : IHist S) {x : ℕ → ℝ} {x0 : ℝ} (hx : Tendsto x atTop (𝓝 x0)) :
    Tendsto (fun k => Vof E (ext (φ k) (Sp (φ k))) j n (x k)) atTop
      (𝓝 (Vof E (Xstar astar) j n x0)) := by
  have hKw : Tendsto (fun k => Kof E (ext (φ k) (Sp (φ k))) n) atTop
      (𝓝[Set.Icc (m n) (Mb n)] (Kof E (Xstar astar) n)) :=
    tendsto_nhdsWithin_iff.2 ⟨Kof_tend H hδ hδ0 hEq hK hφ hlim n, Kof_ev H hδ hδ0 hEq hK hφ hlim n⟩
  have hs := Kof_star H hδ hδ0 hEq hK hφ hlim n
  have hR := ((H.R_cont n) _ hs).tendsto.comp hKw
  have hy := ((H.y_cont j n) _ hs).tendsto.comp hKw
  unfold Vof
  exact (hR.mul hx).add hy

theorem capOf_tend (j : I) (n : IHist S) {x : ℕ → ℝ} {x0 : ℝ} (hx : Tendsto x atTop (𝓝 x0)) :
    Tendsto (fun k => capOf E (ext (φ k) (Sp (φ k))) j n (x k)) atTop
      (𝓝 (capOf E (Xstar astar) j n x0)) := by
  have hV := Vof_tend H hδ hδ0 hEq hK hφ hlim j n hx
  unfold capOf
  exact ((tendsto_const_nhds.mul hV).add (tendsto_const_nhds.mul hx)).min hV

theorem cnsA_tend (j : I) {pk : ℕ → IHist S → ℝ} {p : IHist S → ℝ}
    (hp : ∀ q, Tendsto (fun k => pk k q) atTop (𝓝 (p q))) (n : IHist S) :
    Tendsto (fun k => cnsA E (ext (φ k) (Sp (φ k))) j (pk k) n) atTop
      (𝓝 (cnsA E (Xstar astar) j p n)) := by
  unfold cnsA VA
  exact (Vof_tend H hδ hδ0 hEq hK hφ hlim j n (ain_tend E j n fun q _ => hp q)).sub (hp n)

theorem capA_tend (j : I) {pk : ℕ → IHist S → ℝ} {p : IHist S → ℝ}
    (hp : ∀ q, Tendsto (fun k => pk k q) atTop (𝓝 (p q))) (n : IHist S) :
    Tendsto (fun k => capA E (ext (φ k) (Sp (φ k))) j (pk k) n) atTop
      (𝓝 (capA E (Xstar astar) j p n)) := by
  unfold capA
  exact capOf_tend H hδ hδ0 hEq hK hφ hlim j n (ain_tend E j n fun q _ => hp q)

/-- Claims under fixed saved fractions converge along the dates. -/
theorem acl_tend (j : I) (s : IHist S → ℝ) (n : IHist S) :
    Tendsto (fun k => acl E (ext (φ k) (Sp (φ k))) j s n) atTop
      (𝓝 (acl E (Xstar astar) j s n)) := by
  have e : ∀ X n, acl E X j s n = s n * capOf E X j n (ain E j (acl E X j s) n) :=
    fun X n => acl_eq E X j s n
  refine Tree.induction E.tr (fun n => Tendsto (fun k => acl E (ext (φ k) (Sp (φ k))) j s n)
    atTop (𝓝 (acl E (Xstar astar) j s n))) (fun n hn => ?_) (fun n q hnq ih => ?_) n
  · simp only [e]
    refine tendsto_const_nhds.mul (capOf_tend H hδ hδ0 hEq hK hφ hlim j n
      (ain_tend E j n fun q hq => ?_))
    rw [hn] at hq; cases hq
  · simp only [e]
    refine tendsto_const_nhds.mul (capOf_tend H hδ hδ0 hEq hK hφ hlim j n
      (ain_tend E j n fun q' hq => ?_))
    rw [hnq] at hq; cases hq; simpa only [e] using ih

set_option linter.unusedSectionVars false in
/-- Flattened utility converges to true utility at a positive limit. -/
theorem uflat_tend (j : I) {c : ℕ → ℝ} {c0 : ℝ} (hc : Tendsto c atTop (𝓝 c0)) (hpos : 0 < c0) :
    Tendsto (fun k => E.u j (max (c k) (δ (φ k)))) atTop (𝓝 (E.u j c0)) := by
  have hm : Tendsto (fun k => max (c k) (δ (φ k))) atTop (𝓝 (max c0 0)) :=
    hc.max (hδ0.comp hφ.tendsto_atTop)
  rw [max_eq_left hpos.le] at hm
  exact ((H.u_cont j).continuousAt (Ioi_mem_nhds hpos)).tendsto.comp hm

set_option linter.unusedSectionVars false in
theorem astar_nonneg (j : I) (n : IHist S) : 0 ≤ astar j n :=
  ge_of_tendsto (hlim j n) (Eventually.of_forall fun _ => A_nonneg hEq _ j n)

/-- **The consumption floor holds in the limit.** -/
theorem astar_floor (j : I) (n : IHist S) : εf H j n ≤ cnsA E (Xstar astar) j (astar j) n := by
  have hc := cnsA_tend H hδ hδ0 hEq hK hφ hlim j (pk := fun k => ext (φ k) (a (φ k) j))
    (fun q => hlim j q) n
  refine ge_of_tendsto hc ?_
  have hδev : ∀ᶠ k in atTop, δ (φ k) < εf H j n :=
    (hδ0.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (εf_pos H j n))
  filter_upwards [hδev, hφ.tendsto_atTop.eventually_ge_atTop n.1] with k h1 h2
  have := cns_floor H (hK (φ k)) (hδ (φ k)) (hEq (φ k)).opt j (nodeT (φ k) n h2) h1
  rw [cnsA_trunc E H.tree] at this
  exact this

theorem astar_pos (j : I) (n : IHist S) : 0 < cnsA E (Xstar astar) j (astar j) n :=
  lt_of_lt_of_le (εf_pos H j n) (astar_floor H hδ hδ0 hEq hK hφ hlim j n)

/-- **The limit plans are feasible.** -/
theorem astar_feasible (j : I) : Feasible E (Xstar astar) j (astar j) := fun n => by
  refine ⟨astar_nonneg H hδ hδ0 hEq hK hφ hlim j n, ?_⟩
  refine le_of_tendsto_of_tendsto (hlim j n)
    (capA_tend H hδ hδ0 hEq hK hφ hlim j (pk := fun k => ext (φ k) (a (φ k) j))
      (fun q => hlim j q) n) ?_
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop n.1] with k hk
  have := ((hEq (φ k)).feas j (nodeT (φ k) n hk)).2
  rw [capA_trunc E H.tree] at this
  rw [show ext (φ k) (a (φ k) j) n = a (φ k) j (nodeT (φ k) n hk) from
    ext_emb (φ k) (a (φ k) j) (nodeT (φ k) n hk)]
  exact this


/-- **The catching-up bound.** Any feasible plan with positive consumption
is worth at most the limit plan to depth `N`, plus a remainder that is the
weight and the utility of income left beyond depth `N`. -/
theorem catch_bound (j : I) (b : IHist S → ℝ) (hb : Feasible E (Xstar astar) j b)
    (hbpos : ∀ n, 0 < cnsA E (Xstar astar) j b n) (N : ℕ) :
    valN E (Xstar astar) j b N ≤ valN E (Xstar astar) j (astar j) N
      + (Λ * (Pw H j - dsum N (E.π j))
        + (Qw H j - dsum N fun n => E.π j n * |E.u j (ybar j n)|)) := by
  classical
  set s := sOf E (Xstar astar) j b with hs_def
  set s' : IHist S → ℝ := fun n => if n.1 < N then s n else 0 with hs'_def
  have hs : s ∈ Frac := sOf_mem (E := E) j hb
  have hs' : s' ∈ Frac := fun n _ => by
    simp only [hs'_def]
    split_ifs
    · exact hs n (Set.mem_univ n)
    · exact ⟨le_rfl, zero_le_one⟩
  have hb_eq : ∀ n : IHist S, n.1 < N → acl E (Xstar astar) j s' n = b n := fun n hn => by
    have := acl_agree E (Xstar astar) j (s := s) (s' := s') N (fun q hq => by
      rw [H.tree] at hq
      simp only [hs'_def]
      simp only [show q.1 < N from hq, ↓reduceIte]) n (by rw [H.tree]; exact hn)
    rw [← this]
    exact congrFun (acl_sOf (E := E) j hb) n
  -- the heads converge
  have hGb : ∀ n : IHist S, n.1 < N → Tendsto (fun k => E.π j n * E.u j
      (max (cnsA E (ext (φ k) (Sp (φ k))) j (acl E (ext (φ k) (Sp (φ k))) j s') n) (δ (φ k))))
      atTop (𝓝 (E.π j n * E.u j (cnsA E (Xstar astar) j b n))) := fun n hn => by
    have hc := cnsA_tend H hδ hδ0 hEq hK hφ hlim j
      (pk := fun k => acl E (ext (φ k) (Sp (φ k))) j s') (p := acl E (Xstar astar) j s')
      (fun q => acl_tend H hδ hδ0 hEq hK hφ hlim j s' q) n
    rw [cnsA_congr E H.tree _ j n (fun q hq => hb_eq q (by omega))] at hc
    exact tendsto_const_nhds.mul (uflat_tend H hδ hδ0 hEq hK hφ hlim j hc (hbpos n))
  have hGa : ∀ n : IHist S, n.1 < N → Tendsto (fun k => E.π j n * E.u j
      (max (cnsA E (ext (φ k) (Sp (φ k))) j (ext (φ k) (a (φ k) j)) n) (δ (φ k))))
      atTop (𝓝 (E.π j n * E.u j (cnsA E (Xstar astar) j (astar j) n))) := fun n _ => by
    have hc := cnsA_tend H hδ hδ0 hEq hK hφ hlim j (pk := fun k => ext (φ k) (a (φ k) j))
      (fun q => hlim j q) n
    exact tendsto_const_nhds.mul
      (uflat_tend H hδ hδ0 hEq hK hφ hlim j hc (astar_pos H hδ hδ0 hEq hK hφ hlim j n))
  -- the bound at each large date
  have hev : ∀ᶠ k in atTop,
      dsum N (fun n => E.π j n * E.u j (max (cnsA E (ext (φ k) (Sp (φ k))) j
        (acl E (ext (φ k) (Sp (φ k))) j s') n) (δ (φ k))))
        - (Qw H j - dsum N fun n => E.π j n * |E.u j (ybar j n)|)
      ≤ dsum N (fun n => E.π j n * E.u j (max (cnsA E (ext (φ k) (Sp (φ k))) j
          (ext (φ k) (a (φ k) j)) n) (δ (φ k))))
        + Λ * (Pw H j - dsum N (E.π j)) := by
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop N] with k hk
    set T := φ k with hT
    set sT : Hist S T → ℝ := fun ν => s' (emb T ν) with hsT_def
    have hsT : sT ∈ Frac := fun ν _ => hs' _ (Set.mem_univ _)
    have hext : ext T sT = s' := funext fun n => by
      unfold ext
      split_ifs with h
      · rfl
      · simp only [hs'_def, show ¬ n.1 < N by omega, ↓reduceIte]
    set pT := acl (trunc E T (δ T)) (Sp T) j sT with hpT_def
    have hpF : Feasible (trunc E T (δ T)) (Sp T) j pT :=
      feasible_acl_gen _ _ j hsT (H.F0_nonneg j) fun ν x hx => trunc_capOf_nonneg H (hK T) j ν hx
    have hopt := (hEq T).opt j pT hpF
    rw [valA_trunc_eq E H.tree, valA_trunc_eq E H.tree, dsum_split (show N ≤ T + 1 by omega),
      dsum_split (show N ≤ T + 1 by omega)] at hopt
    have hpe : ∀ q : IHist S, q.1 ≤ T → ext T pT q = acl E (ext T (Sp T)) j s' q := fun q hq => by
      have := acl_trunc E H.tree T (δ T) (Sp T) j sT (nodeT T q hq)
      rw [hext] at this
      exact (ext_emb T pT (nodeT T q hq)).trans this
    have hhead : dsum N (fun n => E.π j n * E.u j (max (cnsA E (ext T (Sp T)) j (ext T pT) n) (δ T)))
        = dsum N (fun n => E.π j n * E.u j (max (cnsA E (ext T (Sp T)) j
          (acl E (ext T (Sp T)) j s') n) (δ T))) :=
      dsum_congr fun n hn => by
        rw [cnsA_congr E H.tree _ j n (fun q hq => hpe q (by omega))]
    -- the tail of the rival plan
    have hpnn : ∀ q, 0 ≤ ext T pT q := fun q => by
      unfold ext; split_ifs
      · exact (hpF _).1
      · exact le_rfl
    have h1 : dIco N (T + 1) (fun n => -(E.π j n * |E.u j (ybar j n)|))
        ≤ dIco N (T + 1) (fun n => E.π j n * E.u j
          (max (cnsA E (ext T (Sp T)) j (ext T pT) n) (δ T))) := dIco_mono_on fun n hn1 hn2 => by
      have hz : ext T pT n = 0 := by
        rw [hpe n (by omega), acl_eq]
        simp only [hs'_def, show ¬ n.1 < N by omega, ↓reduceIte]
        ring
      have hc : ybar j n ≤ cnsA E (ext T (Sp T)) j (ext T pT) n := by
        unfold cnsA VA Vof
        rw [hz]
        have hKm := Kof_mem_inf H hK T n (by omega)
        have hx := ain_nonneg_gen E j (H.F0_nonneg j) hpnn n
        have := mul_nonneg (H.R_nonneg n _ hKm) hx
        have := H.y_ge j n _ hKm
        linarith
      have hu := uflat_ge H j (hδ T) (H.ybar_pos j n) hc
      have hp := H.π_pos j n
      nlinarith [neg_abs_le (E.u j (ybar j n))]
    rw [dIco_neg] at h1
    have h2 := dIco_le (fun n => mul_nonneg (H.π_pos j n).le (abs_nonneg (E.u j (ybar j n))))
      (Qw_spec H j) (show N ≤ T + 1 by omega)
    -- the tail of the equilibrium plan
    have h3 : dIco N (T + 1) (fun n => E.π j n * E.u j
          (max (cnsA E (ext T (Sp T)) j (ext T (a T j)) n) (δ T)))
        ≤ dIco N (T + 1) (fun n => Λ * E.π j n) := dIco_mono_on fun n _ _ => by
      have := H.u_le j (max (cnsA E (ext T (Sp T)) j (ext T (a T j)) n) (δ T))
      have := H.π_pos j n
      nlinarith
    rw [dIco_cmul] at h3
    have h4 := mul_le_mul_of_nonneg_left
      (dIco_le (fun n => (H.π_pos j n).le) (Pw_spec H j) (show N ≤ T + 1 by omega)) H.Λ_nonneg
    linarith
  have hlimb := le_of_tendsto_of_tendsto ((dsum_tend hGb).sub_const _)
    ((dsum_tend hGa).add_const _) hev
  unfold valN
  linarith

/-- The zero plan is feasible in the limit economy. -/
theorem zero_feasible_star (j : I) : Feasible E (Xstar astar) j 0 := fun n => by
  refine ⟨le_rfl, ?_⟩
  have hs := Kof_star H hδ hδ0 hEq hK hφ hlim n
  unfold capA
  exact capOf_nonneg_gen E _ j n (ain_nonneg_gen E j (H.F0_nonneg j) (fun _ => le_rfl) n)
    (H.R_nonneg _ _ hs) (le_trans (H.ybar_pos j n).le (H.y_ge j n _ hs)) (H.κ_nonneg _)
    (H.κ_le _) H.dep_le

theorem zero_cns_star (j : I) (n : IHist S) : ybar j n ≤ cnsA E (Xstar astar) j 0 n := by
  have hs := Kof_star H hδ hδ0 hEq hK hφ hlim n
  unfold cnsA VA Vof
  have hx : 0 ≤ ain E j 0 n := ain_nonneg_gen E j (H.F0_nonneg j) (fun _ => le_rfl) n
  have := mul_nonneg (H.R_nonneg _ _ hs) hx
  have := H.y_ge j n _ hs
  simp only [Pi.zero_apply, sub_zero]
  linarith

/-- **The limit plan's value is a convergent sum.** -/
theorem value_converges (j : I) :
    ∃ v, Tendsto (fun N => valN E (Xstar astar) j (astar j) N) atTop (𝓝 v) := by
  set q : ℕ → ℝ := fun N => dsum N fun n => E.π j n * |E.u j (ybar j n)| with hq
  set p : ℕ → ℝ := fun N => dsum N (E.π j) with hp
  -- the zero plan's value is at least `-q N`
  have hz : ∀ N, -q N ≤ valN E (Xstar astar) j 0 N := fun N => by
    simp only [hq]
    rw [← dsum_neg]
    unfold valN
    refine dsum_mono' (fun n => ?_) N
    have hc := zero_cns_star H hδ hδ0 hEq hK hφ hlim j n
    have hu := H.u_mono j (H.ybar_pos j n) (lt_of_lt_of_le (H.ybar_pos j n) hc) hc
    have := H.π_pos j n
    nlinarith [neg_abs_le (E.u j (ybar j n))]
  have hzpos : ∀ n, 0 < cnsA E (Xstar astar) j 0 n := fun n =>
    lt_of_lt_of_le (H.ybar_pos j n) (zero_cns_star H hδ hδ0 hEq hK hφ hlim j n)
  set D : ℕ → ℝ := fun N => dsum N fun n => E.π j n * (Λ - E.u j (cnsA E (Xstar astar) j (astar j) n))
    with hD
  have hDeq : ∀ N, D N = Λ * p N - valN E (Xstar astar) j (astar j) N := fun N => by
    simp only [hD, hp]
    unfold valN
    rw [← dsum_cmul, ← dsum_sub]
    exact dsum_congr fun n _ => by ring
  have hDmono : Monotone D := dsum_mono fun n =>
    mul_nonneg (H.π_pos j n).le (by linarith [H.u_le j (cnsA E (Xstar astar) j (astar j) n)])
  have hDbdd : ∀ N, D N ≤ Qw H j + Λ * Pw H j := fun N => by
    have hcb := catch_bound H hδ hδ0 hEq hK hφ hlim j 0 (zero_feasible_star H hδ hδ0 hEq hK hφ hlim j)
      hzpos N
    have := hz N
    rw [hDeq]
    simp only [hq, hp] at this ⊢
    linarith
  have hDt := tendsto_atTop_ciSup hDmono ⟨_, Set.forall_mem_range.2 hDbdd⟩
  refine ⟨Λ * Pw H j - ⨆ N, D N, ?_⟩
  have := ((Pw_spec H j).const_mul Λ).sub hDt
  refine this.congr fun N => ?_
  rw [hDeq]
  simp only [hp]
  ring

/-- **Catching up.** For every feasible plan with positive consumption and
every `ε > 0`, from some depth on it is worth at most the limit plan plus `ε`. -/
theorem catching_up (j : I) (b : IHist S → ℝ) (hb : Feasible E (Xstar astar) j b)
    (hbpos : ∀ n, 0 < cnsA E (Xstar astar) j b n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, valN E (Xstar astar) j b N ≤ valN E (Xstar astar) j (astar j) N + ε := by
  have hr : Tendsto (fun N => Λ * (Pw H j - dsum N (E.π j))
      + (Qw H j - dsum N fun n => E.π j n * |E.u j (ybar j n)|)) atTop (𝓝 0) := by
    have := (((Pw_spec H j).const_sub (Pw H j)).const_mul Λ).add
      ((Qw_spec H j).const_sub (Qw H j))
    simpa using this
  filter_upwards [hr.eventually (gt_mem_nhds hε)] with N hN
  have := catch_bound H hδ hδ0 hEq hK hφ hlim j b hb hbpos N
  linarith

end LimitPlan


/-! ## The main theorem -/

/-- **Equilibrium on the infinite tree, as the limit of finite equilibria.**
Take finite-date equilibria at every date `T`, with utility flattened below
`δ T → 0` and capital in the node bounds `[m n, Mb n]`. Along a subsequence
of dates the plans converge at every node. The limit plans:
- keep capital in the node bounds, and capital equals total claims
  (`Xstar` is the sum of the plans);
- are feasible, with no borrowing;
- keep consumption above the floor `εf`, derived, not assumed;
- catch up with every feasible plan with positive consumption;
- have values that converge. -/
theorem infinite_tree_equilibrium [Fintype S] [Fintype I] [Nonempty S]
    {E : TreeEcon (IHist S) I} {m Mb : IHist S → ℝ} {ybar : I → IHist S → ℝ} {Λ : ℝ}
    (H : IHyp E m Mb ybar Λ) {δ : ℕ → ℝ} {Sp : ∀ T, Hist S T → ℝ} {a : ∀ T, I → Hist S T → ℝ}
    (hδ : ∀ T, 0 < δ T) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hEq : ∀ T, FinEq E T (δ T) (Sp T) (a T))
    (hK : ∀ T n, Kof (trunc E T (δ T)) (Sp T) n ∈ Set.Icc (m (emb T n)) (Mb (emb T n))) :
    ∃ astar : I → IHist S → ℝ,
      (∀ n, Kof E (Xstar astar) n ∈ Set.Icc (m n) (Mb n)) ∧
      (∀ j, Feasible E (Xstar astar) j (astar j)) ∧
      (∀ j n, εf H j n ≤ cnsA E (Xstar astar) j (astar j) n) ∧
      (∀ j b, Feasible E (Xstar astar) j b → (∀ n, 0 < cnsA E (Xstar astar) j b n) →
        ∀ ε > 0, ∀ᶠ N in atTop,
          valN E (Xstar astar) j b N ≤ valN E (Xstar astar) j (astar j) N + ε) ∧
      (∀ j, ∃ v, Tendsto (fun N => valN E (Xstar astar) j (astar j) N) atTop (𝓝 v)) := by
  obtain ⟨φ, hφ, astar, hlim⟩ := limit_exists H hEq hK
  exact ⟨astar, Kof_star H hδ hδ0 hEq hK hφ hlim, astar_feasible H hδ hδ0 hEq hK hφ hlim,
    astar_floor H hδ hδ0 hEq hK hφ hlim,
    fun j b hb hbpos ε hε => catching_up H hδ hδ0 hEq hK hφ hlim j b hb hbpos ε hε,
    value_converges H hδ hδ0 hEq hK hφ hlim⟩

/-! ## A thin witness

One shock, so the tree is a line; one household. The return is one, income
is two, half of wealth can be carried, and claims close fully at failure.
Utility is `-max (1/c) 1`: the usual `-1/c` below one, satiated at and above
one. This is thin on purpose: satiation makes every plan with consumption at
least one optimal, so the finite equilibria are written down by hand. It
shows the conditions can all hold together; it is not the production
economy. -/

section Witness

/-- The witness economy. -/
noncomputable def wI : TreeEcon (IHist Unit) Unit where
  tr := itree Unit
  K0 := 1
  R := fun _ _ => 1
  y := fun _ _ _ => 2
  F0 := fun _ => 1
  π := fun _ n => (1 / 2 : ℝ) ^ n.1
  u := fun _ c => -max c⁻¹ 1
  κ := fun _ => 1 / 2
  dep := 1

theorem w_dsum (N : ℕ) : dsum N (fun n : IHist Unit => (1 / 2 : ℝ) ^ n.1) =
    ∑ t ∈ range N, (1 / 2 : ℝ) ^ t := by
  unfold dsum; simp

theorem w_geom : Tendsto (fun N => dsum N (fun n : IHist Unit => (1 / 2 : ℝ) ^ n.1)) atTop (𝓝 2) := by
  simp only [w_dsum]
  exact hasSum_geometric_two.tendsto_sum_nat

theorem w_u_le (c : ℝ) : -max c⁻¹ 1 ≤ -1 := by
  have := le_max_right c⁻¹ 1; linarith

theorem w_hyp : IHyp wI (fun _ => 1 / 2) (fun _ => 1) (fun _ _ => 2) 0 where
  tree := rfl
  π_pos := fun _ n => by show (0 : ℝ) < (1 / 2) ^ n.1; positivity
  m_pos := fun _ => by norm_num
  R_cont := fun _ => continuousOn_const
  y_cont := fun _ _ => continuousOn_const
  R_nonneg := fun _ _ _ => by show (0 : ℝ) ≤ 1; norm_num
  y_ge := fun _ _ _ _ => le_rfl
  ybar_pos := fun _ _ => by norm_num
  F0_nonneg := fun _ => zero_le_one
  F0_sum := by simp [wI]
  κ_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 2; norm_num
  κ_le := fun _ => by show (1 / 2 : ℝ) ≤ 1; norm_num
  dep_nonneg := by show (0 : ℝ) ≤ 1; norm_num
  dep_le := le_rfl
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
  π_sum := fun _ => ⟨2, w_geom⟩
  u_sum := fun _ => ⟨2, by
    have e : (fun n : IHist Unit => wI.π () n * |wI.u () ((fun _ _ => (2 : ℝ)) () n)|)
        = fun n => (1 / 2 : ℝ) ^ n.1 := funext fun n => by
      show (1 / 2 : ℝ) ^ n.1 * |-max (2 : ℝ)⁻¹ 1| = _
      rw [max_eq_right (by norm_num)]; norm_num
    simp only [e]
    exact w_geom⟩

/-- Every plan of the witness at every date has capacity at least one. -/
theorem w_cap (T : ℕ) (δ : ℝ) (Sp b : Hist Unit T → ℝ) (hb : ∀ ν, 0 ≤ b ν) (ν : Hist Unit T) :
    1 ≤ capA (trunc wI T δ) Sp () b ν := by
  have hx : 0 ≤ ain (trunc wI T δ) () b ν := by
    unfold ain
    rcases (trunc wI T δ).tr.par ν with _ | p
    · exact zero_le_one
    · exact hb p
  unfold capA capOf Vof
  show 1 ≤ min (1 / 2 * (1 * _ + 2) + (1 - 1 / 2) * (1 - 1) * _) (1 * _ + 2)
  rw [le_min_iff]
  constructor <;> nlinarith

theorem w_feq (T : ℕ) (δ : ℝ) :
    FinEq wI T δ (fun _ => 1 / 2) (fun _ _ => 1 / 2) where
  feas := fun _ ν => ⟨by norm_num, le_trans (by norm_num)
    (w_cap T δ _ _ (fun _ => by norm_num) ν)⟩
  opt := fun _ b hb => by
    unfold valA
    refine Finset.sum_le_sum fun ν _ => ?_
    have hp : (0 : ℝ) < (1 / 2) ^ (emb T ν).1 := by positivity
    show (1 / 2 : ℝ) ^ (emb T ν).1 * (-max (max _ δ)⁻¹ 1)
      ≤ (1 / 2 : ℝ) ^ (emb T ν).1 * (-max (max _ δ)⁻¹ 1)
    have hc : 1 ≤ cnsA (trunc wI T δ) (fun _ => 1 / 2) () (fun _ => 1 / 2) ν := by
      have hx : 0 ≤ ain (trunc wI T δ) () (fun _ => (1 / 2 : ℝ)) ν := by
        unfold ain
        rcases (trunc wI T δ).tr.par ν with _ | p
        · exact zero_le_one
        · norm_num
      unfold cnsA VA Vof
      show 1 ≤ 1 * _ + 2 - 1 / 2
      linarith
    have hm : 1 ≤ max (cnsA (trunc wI T δ) (fun _ => 1 / 2) () (fun _ => 1 / 2) ν) δ :=
      le_trans hc (le_max_left _ _)
    have hinv : (max (cnsA (trunc wI T δ) (fun _ => 1 / 2) () (fun _ => 1 / 2) ν) δ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hm
    rw [max_eq_right hinv]
    have := w_u_le (max (cnsA (trunc wI T δ) (fun _ => 1 / 2) () b ν) δ)
    nlinarith
  clear := fun _ => by simp

theorem w_band (T : ℕ) (δ : ℝ) (ν : Hist Unit T) :
    Kof (trunc wI T δ) (fun _ => 1 / 2) ν ∈ Set.Icc (1 / 2) 1 := by
  unfold Kof
  rcases (trunc wI T δ).tr.par ν with _ | p
  · show (1 : ℝ) ∈ Set.Icc (1 / 2) 1; norm_num
  · show (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 1; norm_num

/-- **The conditions of `infinite_tree_equilibrium` hold together** (thin witness). -/
theorem infinite_witness :
    ∃ astar : Unit → IHist Unit → ℝ,
      (∀ j, Feasible wI (Xstar astar) j (astar j)) ∧
      (∀ j b, Feasible wI (Xstar astar) j b → (∀ n, 0 < cnsA wI (Xstar astar) j b n) →
        ∀ ε > 0, ∀ᶠ N in atTop,
          valN wI (Xstar astar) j b N ≤ valN wI (Xstar astar) j (astar j) N + ε) ∧
      (∀ j, ∃ v, Tendsto (fun N => valN wI (Xstar astar) j (astar j) N) atTop (𝓝 v)) := by
  obtain ⟨astar, -, hF, -, hC, hV⟩ := infinite_tree_equilibrium w_hyp
    (δ := fun T => 1 / ((T : ℝ) + 1)) (Sp := fun _ _ => 1 / 2) (a := fun _ _ _ => 1 / 2)
    (fun T => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
    (fun T => w_feq T _) (fun T ν => w_band T _ ν)
  exact ⟨astar, hF, hC, hV⟩

/-! ## NEGATIVE: the summed weights cannot be dropped

With weight one at every date in place of `(1/2)^t`, no plan has a
convergent value: each date adds at most `-1`. That this economy keeps the
other conditions and has finite equilibria is not proved here. -/

/-- The witness with no discounting. -/
noncomputable def wU : TreeEcon (IHist Unit) Unit := { wI with π := fun _ _ => 1 }

theorem no_discount_NEGATIVE (b : IHist Unit → ℝ) (X : IHist Unit → ℝ) :
    ¬ ∃ v, Tendsto (fun N => valN wU X () b N) atTop (𝓝 v) := by
  rintro ⟨v, hv⟩
  have hle : ∀ N, valN wU X () b N ≤ -(N : ℝ) := fun N => by
    have : valN wU X () b N ≤ dsum N (fun _ => (-1 : ℝ)) := dsum_mono' (fun n => by
      show 1 * (-max _ 1) ≤ -1
      have := w_u_le (cnsA wU X () b n); linarith) N
    refine le_trans this (le_of_eq ?_)
    unfold dsum; simp
  have hbot : Tendsto (fun N => valN wU X () b N) atTop atBot :=
    tendsto_atBot_mono hle (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  exact not_tendsto_nhds_of_tendsto_atBot hbot v hv

end Witness

end CompleteLoopTreeInf

#print axioms CompleteLoopTreeInf.ext_emb
#print axioms CompleteLoopTreeInf.emb_par
#print axioms CompleteLoopTreeInf.trunc_par
#print axioms CompleteLoopTreeInf.Epar
#print axioms CompleteLoopTreeInf.Kof_trunc
#print axioms CompleteLoopTreeInf.ain_trunc
#print axioms CompleteLoopTreeInf.Vof_trunc
#print axioms CompleteLoopTreeInf.capOf_trunc
#print axioms CompleteLoopTreeInf.cnsA_trunc
#print axioms CompleteLoopTreeInf.capA_trunc
#print axioms CompleteLoopTreeInf.acl_trunc
#print axioms CompleteLoopTreeInf.sum_trunc
#print axioms CompleteLoopTreeInf.dsum_split
#print axioms CompleteLoopTreeInf.dsum_mono
#print axioms CompleteLoopTreeInf.dsum_le_lim
#print axioms CompleteLoopTreeInf.dIco_le
#print axioms CompleteLoopTreeInf.dIco_mono
#print axioms CompleteLoopTreeInf.dsum_mono'
#print axioms CompleteLoopTreeInf.capOf_nonneg_gen
#print axioms CompleteLoopTreeInf.Pw_spec
#print axioms CompleteLoopTreeInf.Qw_spec
#print axioms CompleteLoopTreeInf.εf_pos
#print axioms CompleteLoopTreeInf.εf_spec
#print axioms CompleteLoopTreeInf.trunc_capOf_nonneg
#print axioms CompleteLoopTreeInf.zero_feasible
#print axioms CompleteLoopTreeInf.zero_cns_ge
#print axioms CompleteLoopTreeInf.uflat_ge
#print axioms CompleteLoopTreeInf.uflat_floor
#print axioms CompleteLoopTreeInf.cns_floor
#print axioms CompleteLoopTreeInf.ipar_chd
#print axioms CompleteLoopTreeInf.emb_nodeT
#print axioms CompleteLoopTreeInf.ext_sum
#print axioms CompleteLoopTreeInf.X_eq
#print axioms CompleteLoopTreeInf.Kof_mem_inf
#print axioms CompleteLoopTreeInf.X_le
#print axioms CompleteLoopTreeInf.A_nonneg
#print axioms CompleteLoopTreeInf.A_le
#print axioms CompleteLoopTreeInf.limit_exists
#print axioms CompleteLoopTreeInf.ain_nonneg_gen
#print axioms CompleteLoopTreeInf.feasible_acl_gen
#print axioms CompleteLoopTreeInf.acl_agree
#print axioms CompleteLoopTreeInf.dsum_tend
#print axioms CompleteLoopTreeInf.dIco_mono_on
#print axioms CompleteLoopTreeInf.dIco_neg
#print axioms CompleteLoopTreeInf.dIco_cmul
#print axioms CompleteLoopTreeInf.dsum_sub
#print axioms CompleteLoopTreeInf.dsum_cmul
#print axioms CompleteLoopTreeInf.dsum_neg
#print axioms CompleteLoopTreeInf.dsum_congr
#print axioms CompleteLoopTreeInf.cnsA_congr
#print axioms CompleteLoopTreeInf.valA_trunc_eq
#print axioms CompleteLoopTreeInf.ain_tend
#print axioms CompleteLoopTreeInf.Kof_tend
#print axioms CompleteLoopTreeInf.Kof_ev
#print axioms CompleteLoopTreeInf.Kof_star
#print axioms CompleteLoopTreeInf.Vof_tend
#print axioms CompleteLoopTreeInf.capOf_tend
#print axioms CompleteLoopTreeInf.cnsA_tend
#print axioms CompleteLoopTreeInf.capA_tend
#print axioms CompleteLoopTreeInf.acl_tend
#print axioms CompleteLoopTreeInf.uflat_tend
#print axioms CompleteLoopTreeInf.astar_nonneg
#print axioms CompleteLoopTreeInf.astar_floor
#print axioms CompleteLoopTreeInf.astar_pos
#print axioms CompleteLoopTreeInf.astar_feasible
#print axioms CompleteLoopTreeInf.catch_bound
#print axioms CompleteLoopTreeInf.zero_feasible_star
#print axioms CompleteLoopTreeInf.zero_cns_star
#print axioms CompleteLoopTreeInf.value_converges
#print axioms CompleteLoopTreeInf.catching_up
#print axioms CompleteLoopTreeInf.infinite_tree_equilibrium
#print axioms CompleteLoopTreeInf.w_dsum
#print axioms CompleteLoopTreeInf.w_geom
#print axioms CompleteLoopTreeInf.w_u_le
#print axioms CompleteLoopTreeInf.w_hyp
#print axioms CompleteLoopTreeInf.w_cap
#print axioms CompleteLoopTreeInf.w_feq
#print axioms CompleteLoopTreeInf.w_band
#print axioms CompleteLoopTreeInf.infinite_witness
#print axioms CompleteLoopTreeInf.no_discount_NEGATIVE
