/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeRange
import CompleteLoopTreeFamily
import CompleteLoopTreeRangeInfinite

/-!
# The voting economy on the infinite tree, cut at each date

Work in progress.
-/

namespace CompleteLoopVoteTreeCut

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopTreeRange
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par IChance ILevy cut_data crraE crraE_eq
  crra_low topU)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **The voting economy on the infinite tree of shock histories.** The levy,
the switch for financing and the chance of each history. -/
structure VInf (S : Type u) (I κ J : Type*) [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
    extends VData I κ J where
  lam : IHist S → ℝ
  kap : IHist S → ℝ
  pr : IHist S → ℝ

/-- **The economy cut at date `T`**, with the least capacity `c` to carry out
of every node. -/
def VInf.cut (W : VInf S I κ J) (T : ℕ) (c : ℝ) : VTree (Hist S T) I κ J :=
  { W.toVData with
    tr := histTree S T
    lam := fun n => W.lam (emb T n)
    kap := fun n => W.kap (emb T n)
    pr := fun n => W.pr (emb T n)
    cl := fun _ => c }

/-- **The conditions on the infinite tree**: levies between zero and `lbar`,
financing open or closed with at most `k` closures in a row, positive chances
that are one at the root and add up over the next shock. -/
structure InfOK [Fintype S] (W : VInf S I κ J) (lbar : ℝ) (k : ℕ) : Prop where
  lam_nonneg : ∀ n, 0 ≤ W.lam n
  lam_le : ∀ n, W.lam n ≤ lbar
  open_or : ∀ n, W.kap n = 0 ∨ W.kap n = 1
  rows : ∀ n, row (itree S) W.kap n ≤ k
  pr_pos : ∀ n, 0 < W.pr n
  pr_root : ∀ h, W.pr ⟨0, h⟩ = 1
  pr_sum : ∀ n, ∑ s, W.pr (ich n s) = W.pr n

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
/-- Closures in a row on the cut tree are those on the infinite tree. -/
theorem row_emb (kap : IHist S → ℝ) (T : ℕ) (n : Hist S T) :
    row (histTree S T) (fun n => kap (emb T n)) n = row (itree S) kap (emb T n) := by
  classical
  refine Tree.induction (histTree S T)
    (fun n => row (histTree S T) (fun n => kap (emb T n)) n = row (itree S) kap (emb T n))
    (fun n hn => ?_) (fun n i hni ih => ?_) n
  · have h1 : (itree S).par (emb T n) = none := by
      show ipar (emb T n) = none
      rw [emb_par, show histPar n = none from hn]; rfl
    rw [row_eq, row_eq]
    unfold rowBefore
    rw [hn, h1]
  · have h1 : (itree S).par (emb T n) = some (emb T i) := by
      show ipar (emb T n) = some (emb T i)
      rw [emb_par, show histPar n = some i from hni]; rfl
    rw [row_eq, row_eq]
    unfold rowBefore
    rw [hni, h1]
    simp only [ih]

/-- **Each cut meets the conditions on a tree (PROVED).** -/
theorem cut_ok [Fintype S] [DecidableEq S] {W : VInf S I κ J} {lbar : ℝ} {k : ℕ}
    (h : InfOK W lbar k) (T : ℕ) (c : ℝ) :
    TreeOK (W.cut T c).tr (W.cut T c).lam (W.cut T c).kap (W.cut T c).pr lbar k := by
  have hch : IChance W.kap W.pr 1 :=
    { p_pos := h.pr_pos
      p_root := h.pr_root
      p_sum := h.pr_sum
      close := fun n => by
        rw [one_mul, ← h.pr_sum n]
        refine sum_le_sum fun s _ => ?_
        split_ifs
        · exact (h.pr_pos _).le
        · exact le_rfl }
  have hl : ILevy (S := S) (CompleteLoopVoteTreeRange.full W.toVData) 0 (fun _ _ => 0) W.kap :=
    { kap_nonneg := fun n => by rcases h.open_or n with e | e <;> rw [e]; exact zero_le_one
      kap_le := fun n => (h.open_or n).elim (fun e => by simp [e]) fun e => by simp [e]
      tx_cont := fun _ => continuousOn_const
      tx_nonneg := fun _ _ _ => le_rfl
      tx_le := fun _ _ _ => by simp }
  have hd := cut_data hch hl T
  exact
    { lam_nonneg := fun n => h.lam_nonneg _
      lam_le := fun n => h.lam_le _
      open_or := fun n => h.open_or _
      rows := fun n => by
        show row (histTree S T) (fun n => W.kap (emb T n)) n ≤ k
        rw [row_emb]; exact h.rows _
      pr_pos := fun n => h.pr_pos _
      pr_sum := hd.p_sum }

/-! ## Best for true utility is best for utility flattened low enough -/

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
/-- **A plan that is best for CRRA utility among plans with positive
consumption is best for utility flattened below some `δ0 > 0`, among all
plans with consumption at least zero (PROVED).** A plan that consumes less
than `δ` somewhere is worth at most `π u(δ)` there, and that is very low
when `δ` is small. The bound `δ0` may depend on the tree. -/
theorem flat_opt {Nd : Type*} [Fintype Nd] [Nonempty Nd] {π : Nd → ℝ} (hπ : ∀ n, 0 < π n)
    {σ : ℝ} (hσ : 1 < σ) {ca : Nd → ℝ} (hca : ∀ n, 0 < ca n) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ ≤ δ0 → (∀ n, δ ≤ ca n) ∧
      ∀ cb : Nd → ℝ, ((∀ n, 0 < cb n) →
          ∑ n, π n * crraUtility σ (cb n) ≤ ∑ n, π n * crraUtility σ (ca n)) →
        ∑ n, π n * crraE σ (max (cb n) δ) ≤ ∑ n, π n * crraUtility σ (ca n) := by
  classical
  set L := ∑ n, π n * crraUtility σ (ca n)
  set Λ := 1 / (σ - 1)
  set P := ∑ n, π n
  obtain ⟨n0, -, hn0⟩ := exists_min_image univ π univ_nonempty
  obtain ⟨n1, -, hn1⟩ := exists_min_image univ ca univ_nonempty
  have hp0 := hπ n0
  set L' := min ((L - Λ * P) / π n0) 0
  obtain ⟨ε, hε, hlow⟩ := crra_low hσ L'
  refine ⟨min (ε / 2) (ca n1), lt_min (half_pos hε) (hca n1), fun δ hδ hδ0 => ⟨fun n =>
    hδ0.trans ((min_le_right _ _).trans (hn1 n (mem_univ _))), fun cb hb => ?_⟩⟩
  have hu : ∀ c, crraE σ (max c δ) = crraUtility σ (max c δ) := fun c =>
    crraE_eq (lt_of_lt_of_le hδ (le_max_right _ _))
  have htop : ∀ c, crraUtility σ (max c δ) ≤ Λ := fun c => flat_le hσ hδ c
  by_cases hall : ∀ n, δ ≤ cb n
  · have h1 : ∀ n, crraE σ (max (cb n) δ) = crraUtility σ (cb n) := fun n => by
      rw [hu, max_eq_left (hall n)]
    simp only [h1]
    exact hb fun n => lt_of_lt_of_le hδ (hall n)
  · simp only [not_forall, not_le] at hall
    obtain ⟨n, hn⟩ := hall
    have hlt : crraUtility σ δ < L' := by
      by_contra hc
      have := hlow δ hδ (by rw [crraE_eq hδ]; exact not_lt.mp hc)
      linarith [min_le_left (ε / 2) (ca n1)]
    have hL' : L' ≤ 0 := min_le_right _ _
    have h2 : π n * crraUtility σ δ ≤ π n0 * L' := by
      have := mul_le_mul_of_nonneg_left hlt.le (hπ n).le
      have := mul_le_mul_of_nonpos_right (hn0 n (mem_univ _)) hL'
      linarith
    have h3 : π n0 * L' ≤ L - Λ * P := by
      have := mul_le_mul_of_nonneg_left (min_le_left ((L - Λ * P) / π n0) 0) hp0.le
      rwa [mul_div_cancel₀ _ hp0.ne'] at this
    have h4 : ∑ k, π k * crraE σ (max (cb k) δ)
        ≤ ∑ k, (if k = n then π n * crraUtility σ δ else 0) + ∑ k, π k * Λ := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      rw [hu]
      have := mul_le_mul_of_nonneg_left (htop (cb k)) (hπ k).le
      by_cases hk : k = n
      · subst hk
        have hΛ : 0 ≤ Λ := one_div_nonneg.mpr (by linarith)
        simp only [↓reduceIte, max_eq_right hn.le]
        nlinarith [mul_nonneg (hπ k).le hΛ]
      · simp only [hk, ↓reduceIte]; linarith
    simp only [sum_ite_eq', mem_univ, ↓reduceIte] at h4
    rw [← sum_mul] at h4
    have : Λ * P = P * Λ := mul_comm _ _
    linarith

/-! ## The vote equilibrium with no last date -/

section NoLastDate

variable [Fintype S] (W : VInf S I κ J) (c : ℝ)

/-- **The voting economy on the infinite tree**, with least capacity `c`
carried out of every node. Every node has a next date. -/
def VInf.full : VTree (IHist S) I κ J :=
  { W.toVData with
    tr := itree S
    lam := W.lam
    kap := W.kap
    pr := W.pr
    cl := fun _ => c }

/-- The households' side, with CRRA utility (zero where consumption is not
positive, a value no plan with positive consumption meets). -/
noncomputable def VInf.house : TreeEcon (IHist S) I :=
  frame (W.full c) fun j => crraE (W.σ j)

variable (z : Plan (IHist S)) (a : I → IHist S → ℝ)

/-- The returns on claims the households face. -/
noncomputable def VInf.r : IHist S → ℝ := (nums (W.full c) plain z).1
/-- The incomes the households face. -/
noncomputable def VInf.y : I → IHist S → ℝ := (nums (W.full c) plain z).2

/-- The economy a household faces, at incomes `y'`. -/
noncomputable def VInf.at (y' : I → IHist S → ℝ) : TreeEcon (IHist S) I :=
  atNum (W.house c) (W.r c z) y'

/-- **Household `j` gains, with no last date**, when its incomes become `y'`.
From node `n` on it has a plan that keeps the limits, consumes a positive
amount everywhere and leaves the rest of the tree as it was, and some
`η > 0` such that its value to depth `N` beats the value of its plan in force
by `η` for infinitely many `N`. This is the weak reading of a gain, so that
"no coalition gains" is the strong statement. -/
def VInf.Gains (j : I) (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ b, Limits (W.house c) j b ∧ (∀ k, ¬ Below (itree S) n k → b k = a j k) ∧
    (∀ k, 0 < cN (W.house c) (W.r c z) y' j b k) ∧
    ∃ η > 0, ∃ᶠ N in atTop, valN (W.at c z (W.y c z)) 0 j (a j) N + η
      ≤ valN (W.at c z y') 0 j b N

open Classical in
/-- Incomes when the split at node `n` becomes `τ`. -/
noncomputable def VInf.ySplit (n : IHist S) (τ : ℝ) (j : I) (k : IHist S) : ℝ :=
  W.y c z j k + if k = n then (τ - z n 2) * ((W.full c).lam n * yN (W.full c) plain z n)
    * ((W.full c).ℓ j - xN (W.full c) plain z a n j) else 0

/-- Household `j`'s income from output and rent at node `k`, if capacity
there were `C`. -/
noncomputable def VInf.incN (j : I) (k : IHist S) (C : ℝ) : ℝ :=
  xN (W.full c) plain z a k j * ((W.prod.α - z k 2 * W.lam k)
      * W.prod.Y C (kN (W.full c) plain z k) + W.prod.rn C (kN (W.full c) plain z k))
    + W.ℓ j * ((W.prod.ω - (1 - z k 2) * W.lam k) * W.prod.Y C (kN (W.full c) plain z k))

/-- Capacity carried out of `n` when the investment share there is `θ`. -/
noncomputable def VInf.capTh (n : IHist S) (θ : ℝ) : ℝ :=
  (1 - W.dc) * cap (W.full c) z n + spN (W.full c) plain z n θ / W.bc

open Classical in
/-- Incomes when the investment share at node `n` becomes `θ`: the owners of
claims pay for it there, and incomes at the next nodes move with capacity. -/
noncomputable def VInf.yInv (n : IHist S) (θ : ℝ) (j : I) (k : IHist S) : ℝ :=
  W.y c z j k
    + ((if k = n then xN (W.full c) plain z a n j
          * (iN (W.full c) plain z n - spN (W.full c) plain z n θ) else 0)
      + if ipar k = some n then
          W.incN c z a j k (W.capTh c z n θ) - W.incN c z a j k (W.capTh c z n (z n 3)) else 0)

/-- **A coalition carries a change**: it is decisive under the rule and every
member gains. -/
def VInf.Moves (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive (W.rule.weights (xN (W.full c) plain z a n)) W.rule.quota G ∧
    ∀ i ∈ G, W.Gains c z a i n y'

/-- **A vote equilibrium with no last date.** At every node: each household
keeps its limits and consumes a positive amount, the claims add up to
capital, capacity is what the floor rule and the voted investment build, and
the split and the share are in their ranges. Each plan catches up with every
plan that keeps the limits and consumes a positive amount. No decisive
coalition gains from another split or another investment share at any node. -/
structure VInf.VoteEq : Prop where
  limits : ∀ j, Limits (W.house c) j (a j)
  pos : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n
  best : ∀ j b, Limits (W.house c) j b → (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j b n) →
    ∀ ε > 0, ∀ᶠ N in atTop,
      valN (W.at c z (W.y c z)) 0 j b N ≤ valN (W.at c z (W.y c z)) 0 j (a j) N + ε
  clear : ∀ n, z n 0 = ∑ j, a j n
  build : ∀ n, z n 1 = capOut (W.full c) plain z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc W.tlo W.thi
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc W.tlo W.thi, ¬ W.Moves c z a n (W.ySplit c z a n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ W.Moves c z a n (W.yInv c z a n θ)

end NoLastDate

end CompleteLoopVoteTreeCut
