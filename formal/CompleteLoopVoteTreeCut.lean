/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeBounds
import CompleteLoopTreeFamily
import CompleteLoopTreeRangeInfinite

/-!
# The voting economy on the infinite tree, cut at each date

Work in progress.
-/

namespace CompleteLoopVoteTreeCut

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopTreeRange CompleteLoopTreeFamily
  CompleteLoopVoteTreeBounds
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par IChance ILevy cut_data crraE crraE_eq
  crra_low topU dat)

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
coalition gains from another split or another investment share at any node.
The changed incomes are those of `CompleteLoopVoteTree`, `ySplit` and `yInv`,
on this economy. -/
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
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc W.tlo W.thi, ¬ W.Moves c z a n (ySplit (W.full c) plain z a n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ W.Moves c z a n (yInv (W.full c) plain z a n θ)

end NoLastDate

/-! ## Each finite vote equilibrium is a finite-date equilibrium of one family -/

section Family

/-- What the family reads at a node: the return, the incomes and the node's
four decisions. -/
abbrev Vt (I : Type*) := ℝ × (I → ℝ) × (Fin 4 → ℝ)

/-- **The family of economies**: at votes `w` the return at a node is `w.1`
and the incomes are `w.2.1`. -/
noncomputable def VInf.fam (W : VInf S I κ J) (c : ℝ) : VEcon S I (Vt I) where
  base := W.house c
  Rv := fun _ w _ => w.1
  yv := fun j _ w _ => w.2.1 j

/-- Clamp to an interval. -/
noncomputable def clampR (lo hi x : ℝ) : ℝ := max lo (min x hi)

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem clampR_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : clampR lo hi x ∈ Set.Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem clampR_eq {lo hi x : ℝ} (h : x ∈ Set.Icc lo hi) : clampR lo hi x = x := by
  unfold clampR; rw [min_eq_left h.2, max_eq_right h.1]

/-- **The votes read from an allocation of the economy cut at `T`**, kept in
the box. Inside the bounds the clamps change nothing. -/
noncomputable def VInf.vOf (W : VInf S I κ J) (T : ℕ) (cT Rb Yb : ℝ) (yl : I → ℝ)
    (lo hi : Fin 4 → ℝ) (z : Plan (Hist S T)) (n : IHist S) : Vt I :=
  (clampR 0 Rb (ext T (nums (W.cut T cT) plain z).1 n),
    fun j => clampR (yl j) Yb (ext T ((nums (W.cut T cT) plain z).2 j) n),
    fun i => clampR (lo i) (hi i) (ext T (fun m => z m i) n))

variable [Fintype S] {W : VInf S I κ J} {T : ℕ} {cT Rb Yb δ : ℝ} {yl : I → ℝ} {lo hi : Fin 4 → ℝ}
  {z : Plan (Hist S T)}

/-- The households' side of the cut, with CRRA utility. -/
noncomputable abbrev frT (W : VInf S I κ J) (T : ℕ) (cT : ℝ) : TreeEcon (Hist S T) I :=
  frame (W.cut T cT) fun j => crraUtility (W.σ j)

section Read

variable (hR : ∀ n, (nums (W.cut T cT) plain z).1 n ∈ Set.Icc 0 Rb)
  (hy : ∀ j n, (nums (W.cut T cT) plain z).2 j n ∈ Set.Icc (yl j) Yb)
include hR hy

omit [Fintype S] in
/-- **The cut family economy's consumption is the cut voting economy's (PROVED).** -/
theorem cns_cut (Sp : Hist S T → ℝ) (j : I) (b : Hist S T → ℝ) (n : Hist S T) :
    cnsA (trunc ((W.fam cT).at (W.vOf T cT Rb Yb yl lo hi z)) T δ) Sp j b n
      = cN (frT W T cT) (nums (W.cut T cT) plain z).1 (nums (W.cut T cT) plain z).2 j b n := by
  unfold cnsA VA Vof cN
  simp only [trunc, VInf.fam, VInf.vOf, ext_emb, clampR_eq (hR n), clampR_eq (hy j n)]
  rfl

omit [Fintype S] in
/-- **Feasible in the cut family economy is keeping the limits with
consumption at least zero (PROVED).** -/
theorem feas_cut (hκ : ∀ n, W.kap n = 0 ∨ W.kap n = 1) (Sp : Hist S T → ℝ) (j : I)
    (b : Hist S T → ℝ) :
    Feasible (trunc ((W.fam cT).at (W.vOf T cT Rb Yb yl lo hi z)) T δ) Sp j b ↔
      Limits (frT W T cT) j b ∧
        ∀ n, 0 ≤ cN (frT W T cT) (nums (W.cut T cT) plain z).1 (nums (W.cut T cT) plain z).2 j b n := by
  set E' := trunc ((W.fam cT).at (W.vOf T cT Rb Yb yl lo hi z)) T δ
  have hV : ∀ n, VA E' Sp j b n
      = cN (frT W T cT) (nums (W.cut T cT) plain z).1 (nums (W.cut T cT) plain z).2 j b n + b n :=
    fun n => by
      have := cns_cut hR hy (δ := δ) (lo := lo) (hi := hi) Sp j b n
      unfold cnsA at this; linarith
  have hx : ∀ n, ain E' j b n = ain (frT W T cT) j b n := fun n => rfl
  have hk : ∀ n, E'.κ n = W.kap (emb T n) := fun n => rfl
  have hd : E'.dep = W.P.δ := rfl
  have hk' : ∀ n, (frT W T cT).κ n = W.kap (emb T n) := fun n => rfl
  have hd' : (frT W T cT).dep = W.P.δ := rfl
  constructor
  · intro hf
    refine ⟨fun n => ⟨(hf n).1, fun h0 => ?_⟩, fun n => ?_⟩
    · have h1 := (hf n).2
      unfold capA capOf at h1
      rw [hk' n] at h0
      rw [hk n, h0, hd, hx] at h1
      rw [hd']
      have := h1.trans (min_le_left _ _)
      linarith
    · have h1 := (hf n).2
      unfold capA capOf at h1
      have := h1.trans (min_le_right _ _)
      have h2 := hV n
      unfold VA at h2
      linarith
  · rintro ⟨hl, hc⟩ n
    refine ⟨(hl n).1, ?_⟩
    have h2 := hV n
    unfold VA at h2
    unfold capA capOf
    rcases hκ (emb T n) with h | h
    · have h3 := (hl n).2 (by rw [hk']; exact h)
      rw [hk n, h, hd, hx]
      rw [hx] at h2
      rw [hd'] at h3
      refine le_min (by linarith) (by linarith [hc n])
    · rw [hk n, h]
      refine le_min (by linarith [hc n]) (by linarith [hc n])

/-- **A best plan of the cut voting economy is best in the cut family economy
once utility is flattened low enough (PROVED).** -/
theorem opt_cut (hκ : ∀ n, W.kap n = 0 ∨ W.kap n = 1) {j : I} (hσ : 1 < W.σ j)
    (hπ : ∀ n, 0 < (frT W T cT).π j n) {a : Hist S T → ℝ}
    (hb : BestN (frT W T cT) (W.σ j) (nums (W.cut T cT) plain z).1 (nums (W.cut T cT) plain z).2 j a) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ ≤ δ0 → ∀ (Sp : Hist S T → ℝ) b,
      Feasible (trunc ((W.fam cT).at (W.vOf T cT Rb Yb yl lo hi z)) T δ) Sp j b →
      valA (trunc ((W.fam cT).at (W.vOf T cT Rb Yb yl lo hi z)) T δ) Sp j b
        ≤ valA (trunc ((W.fam cT).at (W.vOf T cT Rb Yb yl lo hi z)) T δ) Sp j a := by
  have : Nonempty (Hist S T) := ⟨⟨⟨0, Nat.succ_pos T⟩, Fin.elim0⟩⟩
  obtain ⟨δ0, hδ0, H⟩ := flat_opt hπ hσ hb.2.1
  refine ⟨δ0, hδ0, fun δ hδ hle Sp b hf => ?_⟩
  obtain ⟨hca, H2⟩ := H δ hδ hle
  have hval : ∀ b', valA (trunc ((W.fam cT).at (W.vOf T cT Rb Yb yl lo hi z)) T δ) Sp j b'
      = ∑ n, (frT W T cT).π j n * crraE (W.σ j) (max (cN (frT W T cT)
        (nums (W.cut T cT) plain z).1 (nums (W.cut T cT) plain z).2 j b' n) δ) := fun b' => by
    unfold valA
    refine sum_congr rfl fun n _ => ?_
    rw [cns_cut hR hy]
    rfl
  rw [hval, hval]
  have he : ∑ n, (frT W T cT).π j n * crraE (W.σ j) (max (cN (frT W T cT)
        (nums (W.cut T cT) plain z).1 (nums (W.cut T cT) plain z).2 j a n) δ)
      = uN (frT W T cT) (W.σ j) (nums (W.cut T cT) plain z).1 (nums (W.cut T cT) plain z).2 j a :=
    sum_congr rfl fun n _ => by rw [max_eq_left (hca n), crraE_eq (hb.2.1 n)]
  rw [he]
  exact H2 _ fun hpos => hb.2.2 b ((feas_cut hR hy hκ Sp j b).1 hf).1 hpos

end Read

/-! ## Every cut, with the same bounds -/

/-- The top of returns, the same on every cut. -/
noncomputable def VInf.rTop (W : VInf S I κ J) (m0 M : ℝ) : ℝ :=
  (W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1
/-- The top of incomes from work, the same on every cut. -/
noncomputable def VInf.yTop (W : VInf S I κ J) (M : ℝ) : ℝ := W.prod.ω * W.prod.top M
/-- The bottom of the box for a node's decisions. -/
def VInf.zlo (W : VInf S I κ J) (m0 c : ℝ) : Fin 4 → ℝ := ![m0, c, W.tlo, 0]
/-- The top of the box for a node's decisions. -/
def VInf.zhi (W : VInf S I κ J) (M ch : ℝ) : Fin 4 → ℝ := ![M, ch, W.thi, 1]

/-- The first node of a cut has chance one. -/
theorem root_sum [DecidableEq S] {W : VInf S I κ J} {lbar : ℝ} {k : ℕ}
    (h : InfOK W lbar k) (T : ℕ) (c : ℝ) :
    ∑ n ∈ univ.filter (fun n => (W.cut T c).tr.par n = none), (W.cut T c).pr n ≤ 1 := by
  set r0 : Hist S T := ⟨⟨0, Nat.succ_pos T⟩, Fin.elim0⟩
  have hsub : univ.filter (fun n => (W.cut T c).tr.par n = none) ⊆ {r0} := by
    intro n hn
    have h1 : histPar n = none := (mem_filter.1 hn).2
    have h0 : n.1.val = 0 := by
      unfold histPar at h1
      by_contra hc
      simp [hc] at h1
    rw [mem_singleton]
    obtain ⟨⟨t, ht⟩, v⟩ := n
    simp only at h0
    subst h0
    exact Sigma.ext rfl (heq_of_eq (funext fun i => i.elim0))
  calc _ ≤ ∑ n ∈ {r0}, (W.cut T c).pr n :=
        sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => (h.pr_pos _).le
    _ = 1 := by rw [sum_singleton]; exact h.pr_root _

/-- **Every cut has a vote equilibrium that is a finite-date equilibrium of
one family (PROVED).** The levels are those of `votes_consumption_floor`. On
the economy cut at `T` the votes read by `vOf` give an economy of the family
whose finite-date equilibrium is the vote equilibrium's plans, with utility
flattened below some `δ ≤ 1/(T+1)`. -/
theorem cuts_finEq [DecidableEq S] [Nonempty I] {W : VInf S I κ J} {lbar : ℝ}
    {k : ℕ} (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k) :
    ∃ m0 M c cT ch, 0 < m0 ∧ m0 ≤ W.P.K0 ∧ W.P.K0 ≤ M ∧ 0 < c ∧ c ≤ cT ∧
      (∀ j, 0 < yLow W.toVData lbar m0 c j) ∧
      ∀ T : ℕ, ∃ (z : Plan (Hist S T)) (a : I → Hist S T → ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 / (T + 1) ∧
        VHypT (W.cut T cT) lbar M ch (fun _ => m0) ∧ VoteEq (W.cut T cT) plain z a ∧
        Slopes (W.cut T cT) plain z a ∧ (∀ n, NodeBounds (W.cut T cT) lbar m0 M c ch z a n) ∧
        FinEq ((W.fam cT).at (W.vOf T cT (W.rTop m0 M) (W.yTop M) (yLow W.toVData lbar m0 c)
          (W.zlo m0 cT) (W.zhi M ch) z)) T δ (fun n => z n 0) a := by
  obtain ⟨m0, M, c, cT, ch, h1, h2, h3, h4, h5, h6, hV⟩ := votes_consumption_floor.{u} hb k
  refine ⟨m0, M, c, cT, ch, h1, h2, h3, h4, h5, h6, fun T => ?_⟩
  obtain ⟨hyp, ⟨z, a, hv, hs, hr⟩, hnb⟩ :=
    hV (Hist S T) (W.cut T cT) rfl rfl (cut_ok h T cT) (root_sum h T cT)
  have hn := hnb z a hv hr
  have hR : ∀ n, (nums (W.cut T cT) plain z).1 n ∈ Set.Icc 0 (W.rTop m0 M) := fun n =>
    (hn n).returns
  have hy : ∀ j n, (nums (W.cut T cT) plain z).2 j n
      ∈ Set.Icc (yLow W.toVData lbar m0 c j) (W.yTop M) := fun j n => (hn n).income j
  have hπ : ∀ j n, 0 < (frT W T cT).π j n := fun j n =>
    mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos _)
  choose d hd hD using fun j => opt_cut (lo := W.zlo m0 cT) (hi := W.zhi M ch) hR hy h.open_or
    (hb.σ_gt_one j) (hπ j) (hv.best j)
  set δ := min (1 / ((T : ℝ) + 1)) (univ.inf' univ_nonempty d)
  have hδ : 0 < δ := lt_min (by positivity) ((lt_inf'_iff _).2 fun j _ => hd j)
  refine ⟨z, a, δ, hδ, min_le_left _ _, hyp, hv, hs, hn,
    { feas := fun j => (feas_cut hR hy h.open_or _ j (a j)).2
        ⟨(hv.best j).1, fun n => ((hv.best j).2.1 n).le⟩
      opt := fun j b hfb => hD j δ hδ ((min_le_right _ _).trans (inf'_le _ (mem_univ j))) _ b hfb
      clear := hv.clear }⟩

end Family

/-! ## What a cut says at a node with a next date is what the whole tree says -/

section Local

variable {W : VInf S I κ J} {c m0 M : ℝ} {T : ℕ} {z : Plan (Hist S T)} {z' : Plan (IHist S)}
  {n : Hist S T}

theorem full_par (W : VInf S I κ J) (c : ℝ) (T : ℕ) (n : Hist S T) :
    (W.full c).tr.par (emb T n) = (histPar n).map (emb T) := emb_par T n

theorem cut_par (W : VInf S I κ J) (c : ℝ) (T : ℕ) (n : Hist S T) :
    (W.cut T c).tr.par n = histPar n := rfl

/-- At a node, the plan on the whole tree agrees with the plan on the cut, there
and at the parent, and capital there and at the parent is in the band. -/
structure Agree (z : Plan (Hist S T)) (z' : Plan (IHist S)) (m0 M : ℝ) (n : Hist S T) : Prop where
  here : ∀ i, z' (emb T n) i = z n i
  band : m0 ≤ z n 0 ∧ z n 0 ≤ M
  par : ∀ m, histPar n = some m → (∀ i, z' (emb T m) i = z m i) ∧ m0 ≤ z m 0 ∧ z m 0 ≤ M

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem hold_in {x : ℝ} (h : m0 ≤ x ∧ x ≤ M) (k : IHist S) : hold (fun _ => m0) M k x = x := by
  unfold hold; rw [min_eq_left h.2, max_eq_right h.1]

variable (hA : Agree z z' m0 M n)
include hA

theorem kN_loc : kN (W.full c) (hold (fun _ => m0) M) z' (emb T n) = kN (W.cut T c) plain z n := by
  unfold kN
  rw [full_par, cut_par]
  rcases h : histPar n with _ | m
  · rfl
  · obtain ⟨e, hm⟩ := hA.par m h
    show hold (fun _ => m0) M (emb T m) (z' (emb T m) 0) = z m 0
    rw [e, hold_in hm]

theorem cap_loc : cap (W.full c) z' (emb T n) = cap (W.cut T c) z n := by
  unfold cap
  rw [full_par, cut_par]
  rcases h : histPar n with _ | m
  · rfl
  · exact (hA.par m h).1 1

theorem yN_loc : yN (W.full c) (hold (fun _ => m0) M) z' (emb T n) = yN (W.cut T c) plain z n := by
  unfold yN; rw [kN_loc hA, cap_loc hA]; rfl

theorem rnN_loc : rnN (W.full c) (hold (fun _ => m0) M) z' (emb T n) = rnN (W.cut T c) plain z n := by
  unfold rnN; rw [kN_loc hA, cap_loc hA]; rfl

theorem baseN_loc : baseN (W.full c) z' (emb T n) = baseN (W.cut T c) z n := by
  unfold baseN; rw [cap_loc hA]; rfl

theorem topN_loc : topN (W.full c) (hold (fun _ => m0) M) z' (emb T n) = topN (W.cut T c) plain z n := by
  unfold topN; rw [rnN_loc hA, cap_loc hA, hA.here 0, hold_in hA.band]; rfl

omit hA in
theorem inner_full [Nonempty S] (k : IHist S) : Inner (W.full c) k :=
  ⟨ich k (Classical.arbitrary S), ipar_ich k _⟩

omit hA in
theorem inner_cut [Nonempty S] (hn : n.1.val < T) : Inner (W.cut T c) n :=
  ⟨CompleteLoopRepairRisk.child n hn (Classical.arbitrary S), CompleteLoopRepairRisk.par_child n hn _⟩

theorem iN_loc [Nonempty S] (hn : n.1.val < T) :
    iN (W.full c) (hold (fun _ => m0) M) z' (emb T n) = iN (W.cut T c) plain z n := by
  unfold iN spN
  rw [ite_eq_left (inner_full _), ite_eq_left (inner_cut hn), baseN_loc hA, topN_loc hA, hA.here 3]

theorem capI_loc [Nonempty S] (hn : n.1.val < T) :
    capI (W.full c) (hold (fun _ => m0) M) z' (emb T n) = capI (W.cut T c) plain z n := by
  unfold capI; rw [yN_loc hA, rnN_loc hA, iN_loc hA hn, kN_loc hA, hA.here 2]; rfl

theorem wgN_loc : wgN (W.full c) (hold (fun _ => m0) M) z' (emb T n) = wgN (W.cut T c) plain z n := by
  unfold wgN; rw [yN_loc hA, hA.here 2]; rfl

/-- **The returns and incomes agree (PROVED).** -/
theorem nums_loc [Nonempty S] (hn : n.1.val < T) :
    (nums (W.full c) (hold (fun _ => m0) M) z').1 (emb T n) = (nums (W.cut T c) plain z).1 n ∧
      ∀ j, (nums (W.full c) (hold (fun _ => m0) M) z').2 j (emb T n)
        = (nums (W.cut T c) plain z).2 j n := by
  refine ⟨?_, fun j => ?_⟩
  · show capI _ _ _ _ / kN _ _ _ _ = capI _ _ _ _ / kN _ _ _ _
    rw [capI_loc hA hn, kN_loc hA]
  · show _ * wgN _ _ _ _ = _ * wgN _ _ _ _
    rw [wgN_loc hA]; rfl

/-- **Capacity carried out agrees (PROVED).** -/
theorem capOut_loc [Nonempty S] (hn : n.1.val < T) :
    capOut (W.full c) (hold (fun _ => m0) M) z' (emb T n) = capOut (W.cut T c) plain z n := by
  unfold capOut
  rw [ite_eq_left (inner_full _), ite_eq_left (inner_cut hn), cap_loc hA, iN_loc hA hn]; rfl

end Local

/-! ## Capacity carried out is at least the floor -/

section Floor

variable {Nd : Type*} [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
  {z : Plan Nd} {a : I → Nd → ℝ}

/-- **In a vote equilibrium in the band, every node carries out at least the
least capacity (PROVED).** -/
theorem build_ge (h : VHypT V lbar M ch ψ) (hv : VoteEq V plain z a)
    (hr : ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) (hcap : ∀ n, cap V z n ≤ ch) :
    ∀ n, V.cl n ≤ z n 1 := by
  have hk : ∀ n, kFl V ψ n ≤ kN V plain z n ∧ kN V plain z n ≤ M := fun n => by
    unfold kN kFl
    rcases hp : V.tr.par n with _ | m
    · exact ⟨le_rfl, h.K0_le⟩
    · exact hr m ⟨n, hp⟩
  have key : ∀ n, cFl V n ≤ cap V z n → V.cl n ≤ z n 1 := fun n hc => by
    have hcp : 0 < cap V z n := (cFl_pos h n).trans_le hc
    have hKp : 0 < kN V plain z n := (kFl_pos h n).trans_le (hk n).1
    have hb := h.bc_pos
    rw [hv.build n]
    unfold capOut
    by_cases hi : Inner V n
    · rw [ite_eq_left hi]
      have hrent : baseN V z n ≤ rnN V plain z n := by
        unfold baseN
        rcases le_total (V.cl n - (1 - V.dc) * cap V z n) 0 with hs | hs
        · rw [max_eq_left hs, mul_zero]; exact h.mreg.rn_nonneg hcp hKp
        · rw [max_eq_right hs]
          exact h.floor_rent n _ _ hc (hcap n) (hk n).1 (hk n).2
      have hdem : baseN V z n
          ≤ V.bc * max 0 (V.prod.D (plain n (z n 0)) - (1 - V.dc) * cap V z n) :=
        mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right
          ((h.cl_demand n).trans (h.mreg.D_mono (h.ψ_pos n) (hr n hi).1)) _)) hb.le
      have htop : baseN V z n ≤ topN V plain z n := le_min hrent hdem
      have hθ := hv.share_mem n
      have hi' : iN V plain z n
          = baseN V z n + z n 3 * (topN V plain z n - baseN V z n) := by
        unfold iN spN; rw [ite_eq_left hi]
      have h1 : baseN V z n ≤ iN V plain z n := by
        rw [hi']; nlinarith [hθ.1]
      have h2 : V.cl n - (1 - V.dc) * cap V z n ≤ baseN V z n / V.bc := by
        unfold baseN; rw [mul_div_cancel_left₀ _ hb.ne']; exact le_max_right _ _
      have h3 : baseN V z n / V.bc ≤ iN V plain z n / V.bc := div_le_div_of_nonneg_right h1 hb.le
      linarith
    · rw [ite_eq_right hi]
  intro n
  refine Tree.induction V.tr (fun n => V.cl n ≤ z n 1) (fun n hn => key n ?_)
    (fun n m hnm ih => key n ?_) n
  · unfold cFl cap; rw [hn]
  · unfold cFl cap; rw [hnm]; exact ih

end Floor

/-! ## The family's conditions and the whole tree's -/

section Hyps

variable [Fintype S] {W : VInf S I κ J} {lbar : ℝ} {k : ℕ}

/-- The chances as `IChance`. -/
theorem chance_of (h : InfOK W lbar k) : IChance W.kap W.pr 1 :=
  { p_pos := h.pr_pos
    p_root := h.pr_root
    p_sum := h.pr_sum
    close := fun n => by
      rw [one_mul, ← h.pr_sum n]
      refine sum_le_sum fun s _ => ?_
      split_ifs
      · exact (h.pr_pos _).le
      · exact le_rfl }

/-- The box of votes at every node. -/
def box (rT yT : ℝ) (yl : I → ℝ) (lo hi : Fin 4 → ℝ) : Set (Vt I) :=
  Set.Icc 0 rT ×ˢ (Set.pi Set.univ fun j => Set.Icc (yl j) yT) ×ˢ
    Set.pi Set.univ fun i => Set.Icc (lo i) (hi i)

/-- **The family meets the conditions of the family theorem (PROVED).** Capital
lies in `[m0, M]` at every node, incomes from work are at least `yl j > 0`, and
utility is CRRA, bounded above by `topU`. -/
theorem fam_hyp (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k) {m0 M rT yT c : ℝ}
    {yl : I → ℝ} {lo hi : Fin 4 → ℝ} (hm : 0 < m0) (hyl : ∀ j, 0 < yl j) :
    FHyp (W.fam c) (fun _ => box (I := I) rT yT yl lo hi) (fun _ => m0) (fun _ => M) (fun j _ => yl j)
      (topU W.σ) := by
  have hσ := hb.σ_gt_one
  have htop : ∀ j, 1 / (W.σ j - 1) ≤ topU W.σ := fun j =>
    single_le_sum (f := fun j => 1 / (W.σ j - 1))
      (fun i _ => (one_div_pos.mpr (by linarith [hσ i])).le) (mem_univ j)
  have htop0 : 0 ≤ topU W.σ :=
    sum_nonneg fun i _ => (one_div_pos.mpr (by linarith [hσ i])).le
  have hπ : ∀ j n, 0 < W.P.β j ^ (itree S).rank n * W.pr n := fun j n =>
    mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n)
  have hdat : ∀ j t, dat t (fun n => W.P.β j ^ (itree S).rank n * W.pr n) = W.P.β j ^ t := by
    intro j t
    have e : dat t (fun n => W.P.β j ^ (itree S).rank n * W.pr n)
        = W.P.β j ^ t * dat t W.pr := by
      unfold dat; rw [mul_sum]; rfl
    rw [e, CompleteLoopTreeRangeInfinite.dat_p (chance_of h) t, mul_one]
  have hπs : ∀ j, ∃ P, Tendsto (fun N => dsum N (fun n => W.P.β j ^ (itree S).rank n * W.pr n))
      atTop (𝓝 P) := fun j => by
    refine CompleteLoopTreeRangeInfinite.dsum_tendsto (fun n => (hπ j n).le)
      (B := 1 / (1 - W.P.β j)) fun N => ?_
    have hb0 := hb.reg.β_pos j
    have hb1 := hb.β_lt_one j
    rw [CompleteLoopTreeRangeInfinite.dsum_eq, one_div, ← tsum_geometric_of_lt_one hb0.le hb1]
    simp only [hdat]
    exact (summable_geometric_of_lt_one hb0.le hb1).sum_le_tsum (range N)
      fun t _ => pow_nonneg hb0.le t
  have hK0 := hb.reg.K0_pos
  exact
  { tree := rfl
    B_compact := fun _ => isCompact_Icc.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc))
    π_pos := hπ
    m_pos := fun _ => hm
    R_cont := fun _ => (continuous_fst.comp continuous_fst).continuousOn
    y_cont := fun j _ => ((continuous_apply j).comp
      (continuous_fst.comp (continuous_snd.comp continuous_fst))).continuousOn
    R_nonneg := fun _ w _ hw _ => hw.1.1
    y_ge := fun j _ w _ hw _ => (hw.2.1 j (Set.mem_univ j)).1
    ybar_pos := fun j _ => hyl j
    F0_nonneg := fun j => mul_nonneg (hb.x0_nonneg j) hK0.le
    F0_sum := by
      show ∑ j, W.x0 j * W.P.K0 = W.P.K0
      rw [← sum_mul, hb.x0_sum, one_mul]
    κ_nonneg := fun n => by
      show 0 ≤ W.kap n
      rcases h.open_or n with e | e <;> simp [e]
    κ_le := fun n => by
      show W.kap n ≤ 1
      rcases h.open_or n with e | e <;> simp [e]
    dep_nonneg := hb.δ_pos.le
    dep_le := hb.reg.δ_le_one
    Λ_nonneg := htop0
    u_le := fun j c => by
      show crraE (W.σ j) c ≤ _
      by_cases hc : 0 < c
      · have := flat_le (hσ j) hc c
        rw [flat_eq le_rfl] at this
        rw [crraE_eq hc]
        exact le_trans this (htop j)
      · unfold crraE; rw [ite_eq_right hc]; exact htop0
    u_cont := fun j => crra_cont.congr fun c hc => crraE_eq hc
    u_mono := fun j a ha b hb' hab => by
      show crraE (W.σ j) a ≤ crraE (W.σ j) b
      rw [crraE_eq ha, crraE_eq hb']
      exact crra_mono (by linarith [hσ j]) (by linarith [hσ j]) ha hab
    low := fun j L => crra_low (hσ j) L
    π_sum := hπs
    u_sum := fun j => by
      obtain ⟨P, hP⟩ := hπs j
      refine ⟨|crraE (W.σ j) (yl j)| * P, ?_⟩
      have e : ∀ N, dsum N (fun n => (W.house c).π j n * |(W.house c).u j (yl j)|)
          = |crraE (W.σ j) (yl j)| * dsum N (fun n => W.P.β j ^ (itree S).rank n * W.pr n) :=
        fun N => by
          rw [← dsum_cmul]
          exact dsum_congr fun n _ => mul_comm _ _
      exact (hP.const_mul _).congr fun N => (e N).symm }

end Hyps

/-! ## The whole tree's standing conditions -/

section Full

variable {W : VInf S I κ J} {lbar : ℝ} {k : ℕ}

theorem cFl_loc (W : VInf S I κ J) (c : ℝ) (T : ℕ) (n : Hist S T) :
    cFl (W.full c) (emb T n) = cFl (W.cut T c) n := by
  unfold cFl; rw [full_par, cut_par]; rcases histPar n with _ | m <;> rfl

theorem kFl_loc (W : VInf S I κ J) (c m0 : ℝ) (T : ℕ) (n : Hist S T) :
    kFl (W.full c) (fun _ => m0) (emb T n) = kFl (W.cut T c) (fun _ => m0) n := by
  unfold kFl; rw [full_par, cut_par]; rcases histPar n with _ | m <;> rfl

/-- **The standing conditions hold on the whole tree (PROVED)**, from those on
every cut. -/
theorem full_hyp [Fintype S] (h : InfOK W lbar k) {cT M ch m0 : ℝ}
    (hyp : ∀ T, VHypT (W.cut T cT) lbar M ch (fun _ => m0)) :
    VHypT (W.full cT) lbar M ch (fun _ => m0) := by
  have h0 := hyp 0
  let r0 : Hist S 0 := ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩
  exact
  { reg := h0.reg
    mreg := h0.mreg
    x0_nonneg := h0.x0_nonneg
    x0_sum := h0.x0_sum
    work_nonneg := h0.work_nonneg
    work_sum := h0.work_sum
    σ_gt_one := h0.σ_gt_one
    ℓ_pos := h0.ℓ_pos
    ℓ_sum := h0.ℓ_sum
    δ_nonneg := h0.δ_nonneg
    lam_nonneg := h.lam_nonneg
    lam_le := h.lam_le
    kap_open := h.open_or
    pr_pos := h.pr_pos
    dc_nonneg := h0.dc_nonneg
    dc_lt_one := h0.dc_lt_one
    bc_pos := h0.bc_pos
    tlo_nonneg := h0.tlo_nonneg
    tlo_le := h0.tlo_le
    thi_le_one := h0.thi_le_one
    cap_ok := h0.cap_ok
    wage_ok := h0.wage_ok
    quota := h0.quota
    weights_cont := h0.weights_cont
    K0_le := h0.K0_le
    ψ_pos := fun _ => h0.ψ_pos r0
    ψ_le := fun _ => h0.ψ_le r0
    le_ch := h0.le_ch
    demand_ch := h0.demand_ch
    cl_pos := fun _ => h0.cl_pos r0
    cl_le := fun _ => h0.cl_le r0
    cl_demand := fun _ => h0.cl_demand r0
    floor_rent := fun n C K hC hC' hK hK' =>
      (hyp n.1).floor_rent ⟨⟨n.1, Nat.lt_succ_self _⟩, n.2⟩ C K
        (by rw [← cFl_loc]; exact hC) hC' (by rw [← kFl_loc]; exact hK) hK' }

/-- **Read in the band, the numbers are the economy's own (PROVED).** -/
theorem nums_hold_plain {V : VTree (IHist S) I κ J} {ψ : IHist S → ℝ} {M : ℝ} {z : Plan (IHist S)}
    (hr : ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) :
    nums V (hold ψ M) z = nums V plain z ∧ capOut V (hold ψ M) z = capOut V plain z := by
  have hk := kN_plain hr
  have hs := spN_plain hr
  have hi : iN V (hold ψ M) z = iN V plain z := by funext n; unfold iN; rw [hs]
  have hy : yN V (hold ψ M) z = yN V plain z := by funext n; unfold yN; rw [hk]
  have hrn : rnN V (hold ψ M) z = rnN V plain z := by funext n; unfold rnN; rw [hk]
  have hc : capI V (hold ψ M) z = capI V plain z := by
    funext n; unfold capI; rw [hk, hi, hy, hrn]
  have hw : wgN V (hold ψ M) z = wgN V plain z := by funext n; unfold wgN; rw [hy]
  refine ⟨by unfold nums; rw [hk, hc, hw], by funext n; unfold capOut; rw [hi]⟩

end Full

end CompleteLoopVoteTreeCut
