/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeRange

/-!
# A market for claims, when capital can't be turned back into goods (finite trees)

Status: PROVED, under a reading. An equilibrium exists on a finite tree when capital and the worth of all claims are read in a band. `CoreClaimsBand` proves that the
band is never left, and `CoreClaimsForever` drops the last date. `CoreClaimsForever.claims_market` is the theorem to cite.

In the core a claim is always worth one good, because capital can be eaten. Here capital wears down and is added to, and is never eaten.
Old claims are sold among households at every node, also where financing is shut. Claims are counted by what they are worth, so each household
has the core's problem with financing always open.

* `nextK`: capital out of a node. People build until capital is worth what it costs, and what is there already stays.
* `VoteEqM`: an equilibrium with a market for claims and votes on the levy's split and on compute.
* `heldM_exists`: it exists under the reading, for households with or without labour.

What a ballot takes as given: returns, and with them the prices of claims, and incomes at other nodes.
-/

namespace CoreClaimsTree

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopVoteBallot CompleteLoopRationed CrraGeneralSigma
open CompleteLoopTreeRange (flat flat_cont flat_mono flat_sconc flat_eq flat_le exists_low
  exists_pos_le Btop_nonneg)

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## The economy with a market for claims -/

section Defs

variable (V : VTree Nd I κ J) (ρ q : Nd → ℝ → ℝ) (z : Plan Nd) (v : Nd → ℝ)

/-- The households of the core, with one change: nobody is held back at a node where financing is shut, because old claims
can be bought there. Claims are counted by what they are worth. -/
noncomputable def frameM (ut : I → ℝ → ℝ) : TreeEcon Nd I :=
  { frame V ut with κ := fun _ => 1 }

/-- Capital that wear leaves at a node. It can't be turned back into goods. -/
noncomputable def restN (n : Nd) : ℝ := (1 - V.P.δ) * kN V ρ z n

open Classical in
/-- **Capital carried out of a node**, when all claims are worth `v n` there. Where financing is open people build until capital is worth
what it costs, and what is there already stays. Where it is shut nothing is built. -/
noncomputable def nextK (n : Nd) : ℝ :=
  if V.kap n = 0 then restN V ρ z n else max (q n (v n)) (restN V ρ z n)

open Classical in
/-- What the capital that wear leaves is worth at a node. It is its amount where people build, and less where they don't. Where
financing is shut it is whatever people pay for all claims. At a last date it is worth nothing. -/
noncomputable def oldN (n : Nd) : ℝ :=
  if Inner V n then if V.kap n = 0 then q n (v n) else min (q n (v n)) (restN V ρ z n) else 0

/-- What all claims that come into a node were worth when they were bought. The first claims are counted by capital. -/
noncomputable def vIn (n : Nd) : ℝ :=
  match V.tr.par n with
  | none => V.P.K0
  | some m => q m (v m)

/-- **What claims pay at a node, all together**: capital's income after its part of the levy, the rent that is paid out, and what the
old capital is worth. -/
noncomputable def payN (n : Nd) : ℝ :=
  (V.prod.α - z n 2 * V.lam n) * yN V ρ z n + (rnN V ρ z n - iN V ρ z n) + oldN V ρ q z v n

/-- **The returns and incomes** the households face. -/
noncomputable def numsM : (Nd → ℝ) × (I → Nd → ℝ) :=
  (fun n => payN V ρ q z v n / vIn V q v n, fun j n => V.lab j n * wgN V ρ z n)

end Defs

/-! ## Votes -/

section Votes

variable (V : VTree Nd I κ J) (ρ q : Nd → ℝ → ℝ) (z : Plan Nd) (v : Nd → ℝ) (a : I → Nd → ℝ)

/-- Household `j`'s part of all claims brought into a node. -/
noncomputable def xM (n : Nd) (j : I) : ℝ :=
  ain (frameM V fun j => crraUtility (V.σ j)) j (a j) n / vIn V q v n

variable [Fintype Nd]

/-- Household `j` gains when its incomes become `y'`. Returns, and with them the prices of claims, stay as they are. -/
def GainsM (j : I) (n : Nd) (r : Nd → ℝ) (y y' : I → Nd → ℝ) : Prop :=
  ∃ b, Limits (frameM V fun j => crraUtility (V.σ j)) j b ∧
    (∀ k, ¬ Below V.tr n k → b k = a j k) ∧
    (∀ k, 0 < cN (frameM V fun j => crraUtility (V.σ j)) r y' j b k) ∧
    uN (frameM V fun j => crraUtility (V.σ j)) (V.σ j) r y j (a j)
      < uN (frameM V fun j => crraUtility (V.σ j)) (V.σ j) r y' j b

omit [Fintype Nd] in
open Classical in
/-- Incomes when the split at node `n` becomes `τ`: each household's part of
the levy there changes. -/
noncomputable def ySplitM (n : Nd) (τ : ℝ) (j : I) (k : Nd) : ℝ :=
  (numsM V ρ q z v).2 j k
    + if k = n then (τ - z n 2) * (V.lam n * yN V ρ z n) * (V.lab j n - xM V q v a n j) else 0

omit [Fintype Nd] in
/-- Household `j`'s income from output and rent at node `k`, if capacity
there were `C`. -/
noncomputable def incM (j : I) (k : Nd) (C : ℝ) : ℝ :=
  xM V q v a k j * ((V.prod.α - z k 2 * V.lam k) * V.prod.Y C (kN V ρ z k)
      + V.prod.rn C (kN V ρ z k))
    + V.lab j k * ((V.prod.ω - (1 - z k 2) * V.lam k) * V.prod.Y C (kN V ρ z k))

omit [Fintype Nd] in
open Classical in
/-- Incomes when the investment share at node `n` becomes `θ`: the owners of
claims pay for it there, and incomes at the next nodes move with capacity. -/
noncomputable def yInvM (n : Nd) (θ : ℝ) (j : I) (k : Nd) : ℝ :=
  (numsM V ρ q z v).2 j k
    + ((if k = n then xM V q v a n j * (iN V ρ z n - spN V ρ z n θ) else 0)
      + if V.tr.par k = some n then
          incM V ρ q z v a j k (capTh V ρ z n θ) - incM V ρ q z v a j k (capTh V ρ z n (z n 3)) else 0)

/-- **A coalition carries a change** when it is decisive under the rule and
every member gains. -/
def MovesM (n : Nd) (y' : I → Nd → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((V.rl n).weights (xM V q v a n)) (V.rl n).quota G ∧
    ∀ i ∈ G, GainsM V a i n (numsM V ρ q z v).1 (numsM V ρ q z v).2 y'
/-- **A vote equilibrium with a market for claims.** `v n` is what all claims that leave node `n` are worth, and `z n 0` the capital that
leaves it. Their ratio is the price of a claim on one unit. -/
structure VoteEqM : Prop where
  /-- each plan is best against the risk, among plans that never owe -/
  best : ∀ j, BestN (frameM V fun j => crraUtility (V.σ j)) (V.σ j) (numsM V ρ q z v).1 (numsM V ρ q z v).2 j (a j)
  /-- the market for claims clears -/
  clear : ∀ n, v n = ∑ j, a j n
  /-- capital is never eaten, and people build where it is worth it. After a last date nothing is asked. -/
  capital : ∀ n, Inner V n → z n 0 = nextK V ρ q z v n
  build : ∀ n, z n 1 = capOut V ρ z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (V.lo n) (V.hi n)
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1
  /-- no split beats the one in force -/
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc (V.lo n) (V.hi n), ¬ MovesM V ρ q z v a n (ySplitM V ρ q z v a n τ)
  /-- no investment share beats the one in force -/
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ MovesM V ρ q z v a n (yInvM V ρ q z v a n θ)

end Votes

/-! ## Facts on the box -/

/-- **The band for what claims are worth.** `lo n` is the least and `hi n` the most that all claims leaving node `n` are read at. -/
structure VBand (lo hi : Nd → ℝ) (vb vt : ℝ) : Prop where
  vb_pos : 0 < vb
  vb_le : vb ≤ vt
  lo_ge : ∀ n, vb ≤ lo n
  le : ∀ n, lo n ≤ hi n
  hi_le : ∀ n, hi n ≤ vt

/-- The reading that holds the worth of claims in its band. -/
noncomputable def holdV (lo hi : Nd → ℝ) (n : Nd) (x : ℝ) : ℝ := max (lo n) (min x (hi n))

section Facts

variable {V : VTree Nd I κ J} {lbar M ch MM vb vt : ℝ} {ψ bl bh : Nd → ℝ}

theorem holdV_mem (B : VBand bl bh vb vt) (n : Nd) (x : ℝ) : bl n ≤ holdV bl bh n x ∧ holdV bl bh n x ≤ bh n :=
  ⟨le_max_left _ _, max_le (B.le n) (min_le_right _ _)⟩

theorem holdV_low (B : VBand bl bh vb vt) (n : Nd) (x : ℝ) : vb ≤ holdV bl bh n x ∧ holdV bl bh n x ≤ vt :=
  ⟨(B.lo_ge n).trans (holdV_mem B n x).1, (holdV_mem B n x).2.trans (B.hi_le n)⟩

theorem holdV_pos (B : VBand bl bh vb vt) (n : Nd) (x : ℝ) : 0 < holdV bl bh n x := B.vb_pos.trans_le (holdV_low B n x).1

variable (h : VHypT V lbar M ch ψ) (B : VBand bl bh vb vt)
include h B

omit h in
theorem vIn_mem (v : Nd → ℝ) (n : Nd) : min vb V.P.K0 ≤ vIn V (holdV bl bh) v n := by
  unfold vIn
  rcases V.tr.par n with _ | m
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans (holdV_low B m _).1

theorem vIn_pos (v : Nd → ℝ) (n : Nd) : 0 < vIn V (holdV bl bh) v n :=
  (lt_min B.vb_pos h.reg.K0_pos).trans_le (vIn_mem B v n)

omit B in
theorem restN_nonneg (z : Plan Nd) (n : Nd) : 0 ≤ restN V (hold ψ M) z n :=
  mul_nonneg (sub_nonneg.2 h.reg.δ_le_one) (kN_pos h z n).le

theorem oldN_mem (z : Plan Nd) (v : Nd → ℝ) (n : Nd) :
    0 ≤ oldN V (hold ψ M) (holdV bl bh) z v n ∧ oldN V (hold ψ M) (holdV bl bh) z v n ≤ vt := by
  have h1 := holdV_pos B n (v n)
  have h2 := (holdV_low B n (v n)).2
  have h3 := restN_nonneg h z n
  unfold oldN
  split_ifs
  · exact ⟨h1.le, h2⟩
  · exact ⟨le_min h1.le h3, (min_le_left _ _).trans h2⟩
  · exact ⟨le_rfl, h1.le.trans h2⟩

theorem nextK_mem (z : Plan Nd) (v : Nd → ℝ) (n : Nd) :
    0 ≤ nextK V (hold ψ M) (holdV bl bh) z v n ∧ nextK V (hold ψ M) (holdV bl bh) z v n ≤ max vt M := by
  have h1 := holdV_pos B n (v n)
  have h2 := (holdV_low B n (v n)).2
  have h3 := restN_nonneg h z n
  have h4 : restN V (hold ψ M) z n ≤ M := by
    have := kN_mem h z n
    have h5 := mul_nonneg h.δ_nonneg (kN_pos h z n).le
    unfold restN; linarith
  unfold nextK
  split_ifs
  · exact ⟨h3, h4.trans (le_max_right _ _)⟩
  · exact ⟨h3.trans (le_max_right _ _), max_le (h2.trans (le_max_left _ _)) (h4.trans (le_max_right _ _))⟩

variable {z : Plan Nd} (hz : z ∈ ZBox V MM ch)
include hz

omit B in
/-- Capital's income at a node: what claims pay beside the worth of old capital. -/
theorem flow_pos (n : Nd) : 0 < (V.prod.α - z n 2 * V.lam n) * yN V (hold ψ M) z n
    + (rnN V (hold ψ M) z n - iN V (hold ψ M) z n) := by
  have h1 := mul_pos (split_pos h hz n).2.2.1 (yN_pos h hz n)
  have h2 := (spN_bounds h hz n (hz n).2.2.2).2.1
  unfold iN; linarith

theorem payN_pos (v : Nd → ℝ) (n : Nd) : 0 < payN V (hold ψ M) (holdV bl bh) z v n :=
  add_pos_of_pos_of_nonneg (flow_pos h hz n) (oldN_mem h B z v n).1

/-- A bound on returns. -/
noncomputable def RbM (V : VTree Nd I κ J) (vb vt M : ℝ) : ℝ :=
  ((V.prod.α + V.prod.γ) * V.prod.top M + vt) / min vb V.P.K0

/-- **The numbers stay in one range (PROVED).** -/
theorem numsM_mem {mm ybar : ℝ} (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n)
    (hy : ∀ j n, ybar ≤ V.lab j n * ((V.prod.ω - (1 - V.tlo) * lbar)
      * V.prod.Y (cFl V n) (kFl V ψ n))) (v : Nd → ℝ) :
    numsM V (hold ψ M) (holdV bl bh) z v ∈ Num Nd I ybar (RbM V vb vt M) (YbV V M) := by
  have h0 := nums_mem h hmm hm hy hz
  refine ⟨fun n => ⟨(div_pos (payN_pos h B hz v n) (vIn_pos h B v n)).le, ?_⟩, h0.2.1, h0.2.2⟩
  have h1 := lt_min B.vb_pos h.reg.K0_pos
  have h2 : payN V (hold ψ M) (holdV bl bh) z v n ≤ (V.prod.α + V.prod.γ) * V.prod.top M + vt := by
    have g1 := (oldN_mem h B z v n).2
    have g2 := (rnN_bounds h hz n).2
    have g3 := (spN_bounds h hz n (hz n).2.2.2).1
    have g5 := mul_nonneg (mul_nonneg (h.tlo_nonneg.trans ((V.keep.lo_ge n).trans (hz n).2.2.1.1)) (h.lam_nonneg n))
      (yN_pos h hz n).le
    have g6 := mul_le_mul_of_nonneg_left (yN_le_top h hz n) (add_pos h.mreg.α_pos h.mreg.γ_pos).le
    unfold payN iN
    linarith
  exact div_le_div₀ ((payN_pos h B hz v n).le.trans h2) h2 h1 (vIn_mem B v n)

end Facts

section House

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ} (h : VHypT V lbar M ch ψ)
include h

/-- **The households' problem is well posed** when every household works: one
flat level of utility and one least income serve every reading on the box. -/
theorem house_hypM (hℓ : ∀ j, 0 < V.ℓ j) : ∃ δ Λ ybar : ℝ, 0 < δ ∧
    (∀ j n, ybar ≤ V.lab j n * ((V.prod.ω - (1 - V.tlo) * lbar)
      * V.prod.Y (cFl V n) (kFl V ψ n))) ∧
    NHyp (frameM V fun j => flat (V.σ j) δ) δ Λ ybar := by
  have hσ0 : ∀ j, 0 < V.σ j := fun j => one_pos.trans (h.σ_gt_one j)
  obtain ⟨ybar, hy0, hy⟩ := exists_pos_le
    (fun q : I × Nd => V.lab q.1 q.2 * ((V.prod.ω - (1 - V.tlo) * lbar)
      * V.prod.Y (cFl V q.2) (kFl V ψ q.2))) fun q =>
      mul_pos (lab_pos (hℓ q.1) q.2) (mul_pos (sub_pos.mpr h.wage_ok)
        (h.mreg.Y_pos (cFl_pos h q.2) (kFl_pos h q.2)))
  have hπ : ∀ (j : I) (n : Nd), 0 < V.P.β j ^ V.tr.rank n * V.pr n := fun j n =>
    mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n)
  set Λ := ∑ j, 1 / (V.σ j - 1)
  have hΛ : ∀ j, 1 / (V.σ j - 1) ≤ Λ := fun j =>
    single_le_sum (f := fun j => 1 / (V.σ j - 1))
      (fun i _ => (one_div_pos.mpr (sub_pos.mpr (h.σ_gt_one i))).le) (mem_univ j)
  obtain ⟨d, hd0, hdy, -, hd⟩ := exists_low h.σ_gt_one hπ hy0 Λ hy0
  refine ⟨d, Λ, ybar, hd0, fun j n => hy (j, n), ?_⟩
  exact
    { π_pos := hπ
      u_cont := fun j => flat_cont hd0
      u_mono := fun j => flat_mono (hσ0 j) (h.σ_gt_one j).ne' hd0
      u_sconc := fun j => flat_sconc (hσ0 j) (h.σ_gt_one j).ne' hd0
      δ_nonneg := hd0.le
      δ_le := hdy
      ybar_pos := hy0
      floor := Or.inr ⟨fun j c => (flat_le (h.σ_gt_one j) hd0 c).trans (hΛ j), fun j n => by
        show _ * flat (V.σ j) d d + _ < _ * flat (V.σ j) d ybar
        rw [flat_eq le_rfl, flat_eq hdy]; exact hd j n⟩
      K0_nonneg := h.reg.K0_pos.le
      F0_nonneg := fun j => mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
      F0_sum := by
        show ∑ j, V.x0 j * V.P.K0 = V.P.K0
        rw [← sum_mul, h.x0_sum, one_mul]
      κ_nonneg := fun _ => zero_le_one
      κ_le := fun _ => le_rfl
      dep_nonneg := h.δ_nonneg
      dep_le := h.reg.δ_le_one }

end House

/-! ## Marginal gains from a vote -/

section Marginal

variable (V : VTree Nd I κ J) (ρ q : Nd → ℝ → ℝ) (z : Plan Nd) (v : Nd → ℝ) (a : I → Nd → ℝ)

/-- What one more unit of income at a node is worth to a household. -/
noncomputable def muM (j : I) (n : Nd) : ℝ :=
  V.P.β j ^ V.tr.rank n * V.pr n * cN (frameM V fun j => crraUtility (V.σ j))
    (numsM V ρ q z v).1 (numsM V ρ q z v).2 j (a j) n ^ (-V.σ j)

/-- What capital's bearing a little more of the levy is worth. -/
noncomputable def dSplitM (n : Nd) (j : I) : ℝ := muM V ρ q z v a j n * (V.lab j n - xM V q v a n j)

/-- Household `j`'s income at `k` from one more unit of capacity there. -/
noncomputable def mIncM (k : Nd) (j : I) : ℝ :=
  xM V q v a k j * ((V.prod.α - z k 2 * V.lam k) * mpc V ρ z k
      + (V.prod.γ * mpc V ρ z k - V.prod.uc))
    + V.lab j k * ((V.prod.ω - (1 - z k 2) * V.lam k) * mpc V ρ z k)

variable [Fintype Nd]

open Classical in
/-- What one more unit of investment at `n` is worth: the owners pay now, and
incomes rise at the next nodes, each valued by the household's own marginal
utility and chances. -/
noncomputable def dInvM (n : Nd) (j : I) : ℝ :=
  -(muM V ρ q z v a j n * xM V q v a n j)
    + ∑ k, if V.tr.par k = some n then muM V ρ q z v a j k * mIncM V ρ q z v a k j / V.bc else 0

end Marginal

section Gains

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch MM vb vt : ℝ} {ψ bl bh : Nd → ℝ}
  (h : VHypT V lbar M ch ψ) (B : VBand bl bh vb vt) {z : Plan Nd} (hz : z ∈ ZBox V MM ch) {v : Nd → ℝ} {a : I → Nd → ℝ}
  (hb : ∀ j, BestN (frameM V fun j => crraUtility (V.σ j)) (V.σ j) (numsM V (hold ψ M) (holdV bl bh) z v).1
    (numsM V (hold ψ M) (holdV bl bh) z v).2 j (a j))
include h hb

/-- **A household that gains has a positive income gain at its own marginal
utility (PROVED).** -/
theorem gains_posM {j : I} {n : Nd} {y' : I → Nd → ℝ}
    (hg : GainsM V a j n (numsM V (hold ψ M) (holdV bl bh) z v).1 (numsM V (hold ψ M) (holdV bl bh) z v).2 y') :
    0 < ∑ k, muM V (hold ψ M) (holdV bl bh) z v a j k * (y' j k - (numsM V (hold ψ M) (holdV bl bh) z v).2 j k) := by
  obtain ⟨b, hbl, -, hbc, hlt⟩ := hg
  have hσ0 := one_pos.trans (h.σ_gt_one j)
  have h1 := gain_le hσ0 (h.σ_gt_one j).ne'
    (fun k => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos k)) (hb j) hbl hbc
  refine lt_of_lt_of_le (sub_pos.mpr hlt) (h1.trans (le_of_eq (sum_congr rfl fun k _ => ?_)))
  unfold muM
  show V.P.β j ^ V.tr.rank k * V.pr k * _ = _
  ring

/-- **Who gains from another split (PROVED).** -/
theorem split_gainM {j : I} {n : Nd} {τ : ℝ}
    (hg : GainsM V a j n (numsM V (hold ψ M) (holdV bl bh) z v).1 (numsM V (hold ψ M) (holdV bl bh) z v).2
      (ySplitM V (hold ψ M) (holdV bl bh) z v a n τ)) :
    0 < (τ - z n 2) * (V.lam n * yN V (hold ψ M) z n * dSplitM V (hold ψ M) (holdV bl bh) z v a n j) := by
  classical
  have h1 := gains_posM h hb hg
  have e : ∑ k, muM V (hold ψ M) (holdV bl bh) z v a j k
        * (ySplitM V (hold ψ M) (holdV bl bh) z v a n τ j k - (numsM V (hold ψ M) (holdV bl bh) z v).2 j k)
      = (τ - z n 2) * (V.lam n * yN V (hold ψ M) z n * dSplitM V (hold ψ M) (holdV bl bh) z v a n j) := by
    rw [sum_eq_single n]
    · unfold ySplitM dSplitM; rw [ite_eq_left rfl]; ring
    · intro k _ hk; unfold ySplitM; rw [ite_eq_right hk]; ring
    · intro hn; exact absurd (mem_univ n) hn
  rwa [e] at h1

theorem muM_pos (j : I) (n : Nd) : 0 < muM V (hold ψ M) (holdV bl bh) z v a j n :=
  mul_pos (mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n))
    (Real.rpow_pos_of_pos ((hb j).2.1 n) _)

include B in
theorem xM_nonneg (n : Nd) (j : I) : 0 ≤ xM V (holdV bl bh) v a n j := by
  refine div_nonneg ?_ (vIn_pos h B v n).le
  unfold ain
  show 0 ≤ (match V.tr.par n with
    | none => V.x0 j * V.P.K0
    | some m => a j m)
  rcases V.tr.par n with _ | m
  · exact mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
  · exact ((hb j).1 m).1

include hz B

/-- More capacity at a next node adds at most its marginal income there. -/
theorem inc_leM (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n) {n k : Nd}
    (hk : V.tr.par k = some n) (hJ : 0 < topN V (hold ψ M) z n - baseN V z n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (j : I) :
    incM V (hold ψ M) (holdV bl bh) z v a j k (capTh V (hold ψ M) z n θ)
        - incM V (hold ψ M) (holdV bl bh) z v a j k (capTh V (hold ψ M) z n (z n 3))
      ≤ mIncM V (hold ψ M) (holdV bl bh) z v a k j
        * ((θ - z n 3) * (topN V (hold ψ M) z n - baseN V z n) / V.bc) := by
  have hi : Inner V n := ⟨k, hk⟩
  have hP := h.mreg
  have hK := kN_pos h z k
  have hKe : kN V (hold ψ M) z k = hold ψ M n (z n 0) := by unfold kN; rw [hk]
  have hCe : cap V z k = capTh V (hold ψ M) z n (z n 3) := by
    have e1 : cap V z k = z n 1 := by unfold cap; rw [hk]
    have e2 : capOut V (hold ψ M) z n = capTh V (hold ψ M) z n (z n 3) := by
      unfold capOut; exact ite_eq_left hi
    rw [e1, hcap n, e2]
  obtain ⟨hC, hD⟩ := capTh_dem h hz hi hJ hθ
  obtain ⟨hC2, hD2⟩ := capTh_dem h hz hi hJ (hz n).2.2.2
  rw [← hKe] at hD hD2
  have hsp : ∀ t, spN V (hold ψ M) z n t
      = baseN V z n + t * (topN V (hold ψ M) z n - baseN V z n) := fun t => by
    unfold spN; exact ite_eq_left hi
  set dC := capTh V (hold ψ M) z n θ - capTh V (hold ψ M) z n (z n 3) with hdC
  have hdC' : dC = (θ - z n 3) * (topN V (hold ψ M) z n - baseN V z n) / V.bc := by
    rw [hdC]; unfold capTh; rw [hsp, hsp]; ring
  have hbse := hP.bs_pos hK
  have o1 := hP.Y_binding hC hK hD
  have o2 := hP.Y_binding hC2 hK hD2
  have r1 := hP.rn_eq hC hK
  have r2 := hP.rn_eq hC2 hK
  rw [min_eq_right hD] at r1
  rw [min_eq_right hD2] at r2
  have hY : V.prod.Y (capTh V (hold ψ M) z n θ) (kN V (hold ψ M) z k)
      - V.prod.Y (capTh V (hold ψ M) z n (z n 3)) (kN V (hold ψ M) z k)
      ≤ mpc V (hold ψ M) z k * dC := by
    have ht := rpow_tangent (hP.γ_pos.trans_le hP.γ_le_g) hP.g_lt_one hC2 hC
    have := mul_le_mul_of_nonneg_left ht hbse.le
    rw [o1, o2]
    unfold CompleteLoopVoteTree.mpc
    rw [hCe, hdC]
    linarith
  set Y1 := V.prod.Y (capTh V (hold ψ M) z n θ) (kN V (hold ψ M) z k)
  set Y2 := V.prod.Y (capTh V (hold ψ M) z n (z n 3)) (kN V (hold ψ M) z k)
  have hx := xM_nonneg h B hb k j
  obtain ⟨-, -, hc1, hc2⟩ := split_pos h hz k
  rw [← hdC']
  have e : incM V (hold ψ M) (holdV bl bh) z v a j k (capTh V (hold ψ M) z n θ)
        - incM V (hold ψ M) (holdV bl bh) z v a j k (capTh V (hold ψ M) z n (z n 3))
      = (xM V (holdV bl bh) v a k j * ((V.prod.α - z k 2 * V.lam k) + V.prod.γ)
          + V.lab j k * (V.prod.ω - (1 - z k 2) * V.lam k)) * (Y1 - Y2)
        - xM V (holdV bl bh) v a k j * V.prod.uc * dC := by
    unfold incM; rw [r1, r2, hdC]; ring
  rw [e]
  have hcoef : 0 ≤ xM V (holdV bl bh) v a k j * ((V.prod.α - z k 2 * V.lam k) + V.prod.γ)
      + V.lab j k * (V.prod.ω - (1 - z k 2) * V.lam k) :=
    add_nonneg (mul_nonneg hx (by linarith [hP.γ_pos])) (mul_nonneg (lab_nonneg h j k) hc2.le)
  have h1 := mul_le_mul_of_nonneg_left hY hcoef
  refine (sub_le_sub_right h1 _).trans (le_of_eq ?_)
  unfold mIncM; ring

/-- **Who gains from another investment share (PROVED).** -/
theorem invest_gainM (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n) {j : I} {n : Nd} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hg : GainsM V a j n (numsM V (hold ψ M) (holdV bl bh) z v).1 (numsM V (hold ψ M) (holdV bl bh) z v).2
      (yInvM V (hold ψ M) (holdV bl bh) z v a n θ)) :
    0 < (θ - z n 3)
      * (max 0 (topN V (hold ψ M) z n - baseN V z n) * dInvM V (hold ψ M) (holdV bl bh) z v a n j) := by
  classical
  have h1 := gains_posM h hb hg
  have hgap := sub_nonneg.mpr (base_le_top h hz n)
  rw [max_eq_right hgap]
  by_cases hi : Inner V n
  · have hsp : ∀ t, spN V (hold ψ M) z n t
        = baseN V z n + t * (topN V (hold ψ M) z n - baseN V z n) := fun t => by
      unfold spN; exact ite_eq_left hi
    rcases hgap.eq_or_lt with hJ | hJ
    · exfalso
      have hs : ∀ t, spN V (hold ψ M) z n t = spN V (hold ψ M) z n (z n 3) := fun t => by
        rw [hsp, hsp, ← hJ]; ring
      refine absurd h1 (not_lt.mpr (le_of_eq (sum_eq_zero fun k _ => ?_)))
      have e : yInvM V (hold ψ M) (holdV bl bh) z v a n θ j k = (numsM V (hold ψ M) (holdV bl bh) z v).2 j k := by
        unfold yInvM capTh iN; rw [hs θ]; simp
      rw [e, sub_self, mul_zero]
    · set Jn := topN V (hold ψ M) z n - baseN V z n with hJn
      have h2 : ∀ k, muM V (hold ψ M) (holdV bl bh) z v a j k
            * (yInvM V (hold ψ M) (holdV bl bh) z v a n θ j k - (numsM V (hold ψ M) (holdV bl bh) z v).2 j k)
          ≤ (if k = n then -((θ - z n 3) * Jn * (muM V (hold ψ M) (holdV bl bh) z v a j n
              * xM V (holdV bl bh) v a n j)) else 0)
            + (θ - z n 3) * Jn * (if V.tr.par k = some n then
              muM V (hold ψ M) (holdV bl bh) z v a j k * mIncM V (hold ψ M) (holdV bl bh) z v a k j / V.bc else 0) := fun k => by
        have hm := (muM_pos h hb j k).le
        have e : yInvM V (hold ψ M) (holdV bl bh) z v a n θ j k - (numsM V (hold ψ M) (holdV bl bh) z v).2 j k
            = (if k = n then xM V (holdV bl bh) v a n j
                * (iN V (hold ψ M) z n - spN V (hold ψ M) z n θ) else 0)
              + if V.tr.par k = some n then
                incM V (hold ψ M) (holdV bl bh) z v a j k (capTh V (hold ψ M) z n θ)
                  - incM V (hold ψ M) (holdV bl bh) z v a j k (capTh V (hold ψ M) z n (z n 3)) else 0 := by
          unfold yInvM; ring
        rw [e, mul_add]
        refine add_le_add (le_of_eq ?_) ?_
        · by_cases hkn : k = n
          · rw [ite_eq_left hkn, ite_eq_left hkn, hkn]; unfold iN; rw [hsp, hsp]; ring
          · rw [ite_eq_right hkn, ite_eq_right hkn, mul_zero]
        · by_cases hkn : V.tr.par k = some n
          · rw [ite_eq_left hkn, ite_eq_left hkn]
            refine (mul_le_mul_of_nonneg_left (inc_leM h B hz hb hcap hkn hJ hθ j) hm).trans
              (le_of_eq ?_)
            ring
          · rw [ite_eq_right hkn, ite_eq_right hkn, mul_zero, mul_zero]
      have h3 := h1.trans_le (sum_le_sum fun k (_ : k ∈ univ) => h2 k)
      rw [sum_add_distrib, sum_ite_eq' univ n, ite_eq_left (mem_univ n), ← mul_sum] at h3
      refine h3.trans_le (le_of_eq ?_)
      unfold dInvM; ring
  · exfalso
    have hs : ∀ t, spN V (hold ψ M) z n t = 0 := fun t => by unfold spN; exact ite_eq_right hi
    refine absurd h1 (not_lt.mpr (le_of_eq (sum_eq_zero fun k _ => ?_)))
    have e : yInvM V (hold ψ M) (holdV bl bh) z v a n θ j k = (numsM V (hold ψ M) (holdV bl bh) z v).2 j k := by
      unfold yInvM iN
      rw [hs, hs, ite_eq_right (fun hk => hi ⟨k, hk⟩)]; simp
    rw [e, sub_self, mul_zero]

end Gains

/-! ## The votes through their slopes -/

/-- **The ballots through their slopes.** When every member of a decisive
coalition would gain from a higher split, the split is at its top, and at its
bottom when every member would gain from a lower one. The same holds for the
investment share. These are conditions on continuous slopes. -/
structure SlopesM [Fintype Nd] (V : VTree Nd I κ J) (ρ q : Nd → ℝ → ℝ) (z : Plan Nd)
    (v : Nd → ℝ) (a : I → Nd → ℝ) : Prop where
  split_up : ∀ n G, VotingPower.Decisive ((V.rl n).weights (xM V q v a n)) (V.rl n).quota G →
    (∀ i ∈ G, 0 < dSplitM V ρ q z v a n i) → z n 2 = V.hi n
  split_down : ∀ n G, VotingPower.Decisive ((V.rl n).weights (xM V q v a n)) (V.rl n).quota G →
    (∀ i ∈ G, dSplitM V ρ q z v a n i < 0) → z n 2 = V.lo n
  invest_up : ∀ n G, VotingPower.Decisive ((V.rl n).weights (xM V q v a n)) (V.rl n).quota G →
    (∀ i ∈ G, 0 < dInvM V ρ q z v a n i) → z n 3 = 1
  invest_down : ∀ n G, VotingPower.Decisive ((V.rl n).weights (xM V q v a n)) (V.rl n).quota G →
    (∀ i ∈ G, dInvM V ρ q z v a n i < 0) → z n 3 = 0

/-- **From slopes to ballots (PROVED).** Best plans, clearing, the rule for
capacity and the slope conditions make a vote equilibrium. -/
theorem voteEqM_of_slopes [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch MM vb vt : ℝ} {ψ bl bh : Nd → ℝ}
    (h : VHypT V lbar M ch ψ) (B : VBand bl bh vb vt) {z : Plan Nd} (hz : z ∈ ZBox V MM ch) {v : Nd → ℝ} {a : I → Nd → ℝ}
    (hb : ∀ j, BestN (frameM V fun j => crraUtility (V.σ j)) (V.σ j) (numsM V (hold ψ M) (holdV bl bh) z v).1
      (numsM V (hold ψ M) (holdV bl bh) z v).2 j (a j)) (hc : ∀ n, v n = ∑ j, a j n)
    (hK : ∀ n, z n 0 = nextK V (hold ψ M) (holdV bl bh) z v n)
    (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n) (hs : SlopesM V (hold ψ M) (holdV bl bh) z v a) :
    VoteEqM V (hold ψ M) (holdV bl bh) z v a := by
  refine ⟨hb, hc, fun n _ => hK n, hcap, fun n => (hz n).2.2.1, fun n => (hz n).2.2.2, fun n τ hτ => ?_,
    fun n θ hθ => ?_⟩
  · rintro ⟨G, hG, hg⟩
    exact ballot_of_slopes (decisive_nonempty (V.keep.quota h.quota n) (xM_nonneg h B hb n) hG) hτ
      (mul_nonneg (h.lam_nonneg n) (yN_pos h hz n).le) (hs.split_up n G hG) (hs.split_down n G hG)
      fun i hi => split_gainM h hb (hg i hi)
  · rintro ⟨G, hG, hg⟩
    exact ballot_of_slopes (decisive_nonempty (V.keep.quota h.quota n) (xM_nonneg h B hb n) hG) hθ
      (le_max_left _ _) (hs.invest_up n G hG) (hs.invest_down n G hG)
      fun i hi => invest_gainM h B hz hb hcap hθ (hg i hi)

/-! ## Capital as a path of what claims are worth -/

section Path

variable (V : VTree Nd I κ J) (ρ q : Nd → ℝ → ℝ)

open Classical in
/-- Capital out of node `n` when `K` comes in and all claims are worth `x`. -/
noncomputable def nk (n : Nd) (K x : ℝ) : ℝ :=
  if V.kap n = 0 then (1 - V.P.δ) * K else max (q n x) ((1 - V.P.δ) * K)

/-- Capital at a node, `t` steps after the start. -/
noncomputable def capF (p : Plan Nd) : ℕ → Nd → ℝ
  | 0, _ => V.P.K0
  | t + 1, n => match V.tr.par n with
    | none => V.P.K0
    | some m => ρ m (nk V q m (capF p t m) (p m 0))

/-- **The whole plan, from what claims are worth.** `p n 0` is what claims are worth. In its place comes the capital that follows from it. -/
noncomputable def zP (p : Plan Nd) : Plan Nd := fun n =>
  ![nk V q n (capF V ρ q p (V.tr.rank n) n) (p n 0), p n 1, p n 2, p n 3]

/-- What claims are worth, out of the plan. -/
def vP (p : Plan Nd) : Nd → ℝ := fun n => p n 0

theorem kN_zP (p : Plan Nd) (n : Nd) : kN V ρ (zP V ρ q p) n = capF V ρ q p (V.tr.rank n) n := by
  unfold kN
  rcases hp : V.tr.par n with _ | m
  · rw [V.tr.rank_root n hp]; rfl
  · rw [V.tr.rank_par n m hp]
    simp only [capF, hp]
    rfl

theorem zP_next (p : Plan Nd) (n : Nd) : zP V ρ q p n 0 = nextK V ρ q (zP V ρ q p) (vP p) n := by
  unfold nextK restN
  rw [kN_zP]
  rfl

theorem zP_cont (hρ : ∀ n, Continuous (ρ n)) (hq : ∀ n, Continuous (q n)) : Continuous (zP V ρ q) := by
  have hnk : ∀ n (f g : Plan Nd → ℝ), Continuous f → Continuous g → Continuous fun p => nk V q n (f p) (g p) :=
    fun n f g hf hg => by
      unfold nk
      by_cases h0 : V.kap n = 0
      · simp only [h0, ite_true]; exact continuous_const.mul hf
      · simp only [h0, ite_false]; exact ((hq n).comp hg).max (continuous_const.mul hf)
  have h0 : ∀ (n : Nd) (i : Fin 4), Continuous fun p : Plan Nd => p n i := fun n i =>
    (continuous_apply i).comp (continuous_apply n)
  have hF : ∀ t n, Continuous fun p => capF V ρ q p t n := by
    intro t
    induction t with
    | zero => exact fun _ => continuous_const
    | succ t ih =>
      intro n
      simp only [capF]
      rcases V.tr.par n with _ | m
      · exact continuous_const
      · exact (hρ m).comp (hnk m _ _ (ih m) (h0 m 0))
  refine continuous_pi fun n => continuous_pi fun i => ?_
  fin_cases i
  · exact hnk n _ _ (hF _ n) (h0 n 0)
  · exact h0 n 1
  · exact h0 n 2
  · exact h0 n 3

end Path

/-! ## Continuity on the box -/

section Cont

variable {V : VTree Nd I κ J} {lbar M ch MM vb vt : ℝ} {ψ bl bh : Nd → ℝ}

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem hold_c (n : Nd) : Continuous (hold ψ M n) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem holdV_c (n : Nd) : Continuous (holdV bl bh n) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- The whole plan under the readings. -/
noncomputable abbrev zH (V : VTree Nd I κ J) (ψ : Nd → ℝ) (M : ℝ) (bl bh : Nd → ℝ) : Plan Nd → Plan Nd :=
  zP V (hold ψ M) (holdV bl bh)

theorem zH_cont : Continuous (zH V ψ M bl bh) := zP_cont V _ _ hold_c holdV_c

variable (h : VHypT V lbar M ch ψ) (B : VBand bl bh vb vt)
include h B

theorem zH_maps : Set.MapsTo (zH V ψ M bl bh) (ZBox V MM ch) (ZBox V (max vt M) ch) := fun p hp n =>
  ⟨by show zP V _ _ p n 0 ∈ _; rw [zP_next]; exact nextK_mem h B _ _ n, (hp n).2.1, (hp n).2.2.1, (hp n).2.2.2⟩

/-- What moves continuously with the core's plan does so with what claims are worth. -/
theorem lift {f : Plan Nd → ℝ} (hf : ContinuousOn f (ZBox V (max vt M) ch)) :
    ContinuousOn (fun p => f (zH V ψ M bl bh p)) (ZBox V MM ch) :=
  hf.comp zH_cont.continuousOn (zH_maps h B)

omit h B in
theorem vIn_cont (n : Nd) {T : Set (Plan Nd)} : ContinuousOn (fun p => vIn V (holdV bl bh) (vP p) n) T := by
  unfold vIn
  rcases V.tr.par n with _ | m
  · exact continuousOn_const
  · exact (holdV_c m).comp_continuousOn (zc m 0)

theorem payN_cont (n : Nd) : ContinuousOn (fun p => payN V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh p) (vP p) n)
    (ZBox V MM ch) := by
  refine (lift h B (((continuousOn_const.sub ((zc n 2).mul continuousOn_const)).mul (yN_cont h n)).add
    ((rnN_cont h n).sub (iN_cont h n)))).add ?_
  have h1 : ContinuousOn (fun p : Plan Nd => holdV bl bh n (vP p n)) (ZBox V MM ch) :=
    (holdV_c n).comp_continuousOn (zc n 0)
  unfold oldN
  split_ifs
  · exact h1
  · exact h1.inf (lift h B (continuousOn_const.mul (kN_cont n)))
  · exact continuousOn_const

theorem numsM_cont : ContinuousOn (fun p => numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh p) (vP p)) (ZBox V MM ch) :=
  (continuousOn_pi.mpr fun n => (payN_cont h B n).div (vIn_cont n) fun p _ => (vIn_pos h B (vP p) n).ne').prodMk
    (continuousOn_pi.mpr fun _ => continuousOn_pi.mpr fun n => continuousOn_const.mul (lift h B (wgN_cont h n)))

variable {a : Plan Nd → I → Nd → ℝ}
  (ha : ∀ j n, ContinuousOn (fun p => a p j n) (ZBox V MM ch))
include ha

omit h B in
theorem ainM_cont (j : I) (n : Nd) : ContinuousOn (fun p =>
    ain (frameM V fun j => crraUtility (V.σ j)) j (a p j) n) (ZBox V MM ch) := by
  show ContinuousOn (fun p => match V.tr.par n with
    | none => V.x0 j * V.P.K0
    | some m => a p j m) _
  rcases V.tr.par n with _ | m
  · exact continuousOn_const
  · exact ha j m

theorem xM_cont (n : Nd) (j : I) :
    ContinuousOn (fun p => xM V (holdV bl bh) (vP p) (a p) n j) (ZBox V MM ch) :=
  (ainM_cont ha j n).div (vIn_cont n) fun p _ => (vIn_pos h B (vP p) n).ne'

theorem mIncM_cont (k : Nd) (j : I) :
    ContinuousOn (fun p => mIncM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh p) (vP p) (a p) k j) (ZBox V MM ch) := by
  have hm := mpc_cont (MM := max vt M) h k
  exact ((xM_cont h B ha k j).mul (lift h B (((continuousOn_const.sub ((zc k 2).mul continuousOn_const)).mul
    hm).add ((continuousOn_const.mul hm).sub continuousOn_const)))).add
      (lift h B (continuousOn_const.mul ((continuousOn_const.sub
        ((continuousOn_const.sub (zc k 2)).mul continuousOn_const)).mul hm)))

variable (hpos : ∀ p ∈ ZBox V MM ch, ∀ j n, 0 < cN (frameM V fun j => crraUtility (V.σ j))
  (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh p) (vP p)).1
  (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh p) (vP p)).2 j (a p j) n)
include hpos

theorem muM_cont (j : I) (n : Nd) :
    ContinuousOn (fun p => muM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh p) (vP p) (a p) j n) (ZBox V MM ch) := by
  have h1 := continuousOn_pi.mp (numsM_cont (MM := MM) h B).fst n
  have h2 := continuousOn_pi.mp (continuousOn_pi.mp (numsM_cont (MM := MM) h B).snd j) n
  exact continuousOn_const.mul ((((h1.mul (ainM_cont ha j n)).add h2).sub (ha j n)).rpow_const
    fun p hp => Or.inl (hpos p hp j n).ne')

theorem dSplitM_cont (n : Nd) (j : I) :
    ContinuousOn (fun p => dSplitM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh p) (vP p) (a p) n j) (ZBox V MM ch) :=
  (muM_cont h B ha hpos j n).mul (continuousOn_const.sub (xM_cont h B ha n j))

theorem dInvM_cont [Fintype Nd] (n : Nd) (j : I) :
    ContinuousOn (fun p => dInvM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh p) (vP p) (a p) n j) (ZBox V MM ch) := by
  classical
  unfold dInvM
  refine ((muM_cont h B ha hpos j n).mul (xM_cont h B ha n j)).neg.add
    (continuousOn_finsetSum _ fun k _ => ?_)
  by_cases hk : V.tr.par k = some n
  · simp only [ite_eq_left hk]
    exact ((muM_cont h B ha hpos j k).mul (mIncM_cont h B ha k j)).div_const _
  · simp only [ite_eq_right hk]
    exact continuousOn_const

end Cont

theorem RbM_nonneg {V : VTree Nd I κ J} {lbar M ch vb vt : ℝ} {ψ bl bh : Nd → ℝ} (h : VHypT V lbar M ch ψ)
    (B : VBand bl bh vb vt) : 0 ≤ RbM V vb vt M := by
  have h1 := top_pos h
  have h2 := h.mreg.α_pos
  have h3 := h.mreg.γ_pos
  have h4 : 0 < vt := B.vb_pos.trans_le B.vb_le
  exact div_nonneg (by positivity) (lt_min B.vb_pos h.reg.K0_pos).le


/-! ## Existence under the readings -/

section Exists

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch MM vb vt : ℝ} {ψ bl bh : Nd → ℝ}

/-- One step: households choose claims, capacity is built, and each ballot
moves toward the side with more votes. -/
noncomputable def stepM (V : VTree Nd I κ J) (ρ q : Nd → ℝ → ℝ) (a : Plan Nd → I → Nd → ℝ) (N : ℕ)
    (z : Plan Nd) : Plan Nd := fun n =>
  ![∑ j, a z j n, capOut V ρ (zP V ρ q z) n,
    clamp (V.lo n) (V.hi n) (z n 2 + ∑ j, (V.rl n).weights (xM V q (vP z) (a z) n) j
      * sg N (dSplitM V ρ q (zP V ρ q z) (vP z) (a z) n j)),
    clamp 0 1 (z n 3 + ∑ j, (V.rl n).weights (xM V q (vP z) (a z) n) j
      * sg N (dInvM V ρ q (zP V ρ q z) (vP z) (a z) n j))]

/-- A bound on all claims together, from the bounds on returns and incomes. -/
noncomputable def claimTopM (V : VTree Nd I κ J) (vb vt M : ℝ) : ℝ :=
  V.P.K0 + ∑ n, Btop (RbM V vb vt M) (YbV V M) V.P.K0 (V.tr.rank n)

/-- **A vote equilibrium under the reading when every household works
(PROVED).** -/
theorem heldM_exists_workers (h : VHypT V lbar M ch ψ) (B : VBand bl bh vb vt) (hℓ : ∀ j, 0 < V.ℓ j) {mm : ℝ}
    (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n) :
    ∃ z a, z ∈ ZBox V (claimTopM V vb vt M) ch ∧ VoteEqM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z) a ∧
      SlopesM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z) a := by
  classical
  obtain ⟨δ, Λ, ybar, hδ, hy, H⟩ := house_hypM h hℓ
  have hRb : 0 ≤ RbM V vb vt M := RbM_nonneg h B
  have hYb := YbV_nonneg h
  set E := frameM V fun j => flat (V.σ j) δ with hE
  set MM := claimTopM V vb vt M with hMM
  have hnum : ∀ {z}, z ∈ ZBox V MM ch → numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z) ∈ Num Nd I ybar _ _ := fun hz =>
    numsM_mem h B (zH_maps h B hz) hmm hm hy (vP _)
  set a : Plan Nd → I → Nd → ℝ := fun z j => clm H.u_cont (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)) j with hadef
  have ha : ∀ j n, ContinuousOn (fun z => a z j n) (ZBox V MM ch) := fun j n =>
    (clm_cont H hRb hYb j n).comp (numsM_cont h B) fun z hz => hnum hz
  have hbest : ∀ z ∈ ZBox V MM ch, ∀ j, BestN (frameM V fun j => crraUtility (V.σ j)) (V.σ j)
      (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)).1 (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)).2 j (a z j) := fun z hz j =>
    clm_bestN H hδ (fun _ => Or.inr rfl) (fun j => one_pos.trans (h.σ_gt_one j))
      (fun j => (h.σ_gt_one j).ne') (fun _ => rfl) (hnum hz) hRb hYb j
  have hpos : ∀ z ∈ ZBox V MM ch, ∀ j n, 0 < cN (frameM V fun j => crraUtility (V.σ j))
      (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)).1 (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)).2 j (a z j) n := fun z hz j =>
    (hbest z hz j).2.1
  have hx : ∀ z ∈ ZBox V MM ch, ∀ n j, 0 ≤ xM V (holdV bl bh) (vP z) (a z) n j := fun z hz n j =>
    xM_nonneg h B (hbest z hz) n j
  have hwc : ∀ n j, ContinuousOn (fun z => (V.rl n).weights (xM V (holdV bl bh) (vP z) (a z) n) j)
      (ZBox V MM ch) := fun n j =>
    (V.keep.cont h.weights_cont n j).comp_continuousOn (continuousOn_pi.mpr fun i => xM_cont h B ha n i)
  have hcl : ∀ lo hi : ℝ, Continuous (clamp lo hi) := fun lo hi =>
    continuous_const.max (continuous_const.min continuous_id)
  have hstep : ∀ N n i, ContinuousOn (fun z => stepM V (hold ψ M) (holdV bl bh) a N z n i) (ZBox V MM ch) := by
    intro N n i
    fin_cases i
    · exact continuousOn_finsetSum _ fun j _ => ha j n
    · exact lift h B (capOut_cont h n)
    · exact (hcl _ _).comp_continuousOn ((zc n 2).add (continuousOn_finsetSum _ fun j _ =>
        (hwc n j).mul ((sg_cont N).comp_continuousOn (dSplitM_cont h B ha hpos n j))))
    · exact (hcl _ _).comp_continuousOn ((zc n 3).add (continuousOn_finsetSum _ fun j _ =>
        (hwc n j).mul ((sg_cont N).comp_continuousOn (dInvM_cont h B ha hpos n j))))
  have hmaps : ∀ N, ∀ z ∈ ZBox V MM ch, stepM V (hold ψ M) (holdV bl bh) a N z ∈ ZBox V MM ch := by
    intro N z hz n
    exact ⟨⟨sum_nonneg fun j _ => clm_nonneg H (hnum hz) hRb hYb j n,
      clm_sum_le H (hnum hz) hRb hYb n⟩, capOut_mem h (zH_maps h B hz) n, clamp_mem (V.keep.lo_le h.tlo_le n) _,
      clamp_mem zero_le_one _⟩
  have hcomp : IsCompact (ZBox V MM ch) := by
    rw [zbox_eq]; exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hconv : Convex ℝ (ZBox V MM ch) := by
    rw [zbox_eq]; exact convex_pi fun _ _ => convex_pi fun _ _ => convex_Icc _ _
  have hMM0 : 0 ≤ MM := add_nonneg H.K0_nonneg
    (sum_nonneg fun n _ => Btop_nonneg hRb hYb H.K0_nonneg _)
  have hne : (ZBox V MM ch).Nonempty := ⟨fun n => ![0, V.cl n, V.lo n, 0], fun n =>
    ⟨⟨le_rfl, hMM0⟩, ⟨le_rfl, h.cl_le n⟩, ⟨le_rfl, V.keep.lo_le h.tlo_le n⟩, le_rfl, zero_le_one⟩⟩
  have hfix : ∀ N, ∃ z ∈ ZBox V MM ch, stepM V (hold ψ M) (holdV bl bh) a N z = z := by
    intro N
    obtain ⟨x, hx⟩ := FixedPointToolkit.brouwer_interface (ZBox V MM ch) hconv hcomp hne
      ⟨fun z => ⟨stepM V (hold ψ M) (holdV bl bh) a N z, hmaps N z z.2⟩,
        ((continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_pi.mpr fun n => continuousOn_pi.mpr fun i => hstep N n i))).subtype_mk _⟩
    exact ⟨x, x.2, congrArg Subtype.val hx⟩
  choose w hw hwf using hfix
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hw
  have lim : ∀ {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) →
      Tendsto (fun n => f (w (φ n))) atTop (𝓝 (f z)) := fun hf =>
    (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => hw _⟩)
  have pass : ∀ (n : Nd) (i : Fin 4) {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) →
      (∀ N, w N n i = f (w N)) → z n i = f z := fun n i f hf he =>
    tendsto_nhds_unique (lim (zc n i)) ((lim hf).congr fun N => (he (φ N)).symm)
  have e0 : ∀ n, z n 0 = ∑ j, a z j n := fun n =>
    pass n 0 (continuousOn_finsetSum _ fun j _ => ha j n) fun N =>
      (congrFun (congrFun (hwf N) n) 0).symm
  have e1 : ∀ n, z n 1 = capOut V (hold ψ M) (zH V ψ M bl bh z) n := fun n =>
    pass n 1 (lift h B (capOut_cont h n)) fun N => (congrFun (congrFun (hwf N) n) 1).symm
  have hsp := fun n G => slopes_limit (N := φ) hφ.tendsto_atTop (V.rl n) (V.keep.quota h.quota n) (V.keep.lo_le h.tlo_le n)
      (lim (zc n 2)) (hz n).2.2.1 (x := fun N => xM V (holdV bl bh) (vP (w (φ N))) (a (w (φ N))) n)
      (fun N j => hx _ (hw _) n j) (hx z hz n) (fun j => lim (hwc n j))
      (d := fun N j => dSplitM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh (w (φ N))) (vP (w (φ N))) (a (w (φ N))) n j)
      (d0 := dSplitM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z) (a z) n) (fun j => lim (dSplitM_cont h B ha hpos n j))
      (Eventually.of_forall fun N => (congrFun (congrFun (hwf (φ N)) n) 2).symm) (G := G)
  have hin := fun n G => slopes_limit (N := φ) hφ.tendsto_atTop (V.rl n) (V.keep.quota h.quota n) zero_le_one
      (lim (zc n 3)) (hz n).2.2.2 (x := fun N => xM V (holdV bl bh) (vP (w (φ N))) (a (w (φ N))) n)
      (fun N j => hx _ (hw _) n j) (hx z hz n) (fun j => lim (hwc n j))
      (d := fun N j => dInvM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh (w (φ N))) (vP (w (φ N))) (a (w (φ N))) n j)
      (d0 := dInvM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z) (a z) n) (fun j => lim (dInvM_cont h B ha hpos n j))
      (Eventually.of_forall fun N => (congrFun (congrFun (hwf (φ N)) n) 3).symm) (G := G)
  have hs : SlopesM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z) (a z) :=
    ⟨fun n G hG => (hsp n G hG).1, fun n G hG => (hsp n G hG).2,
      fun n G hG => (hin n G hG).1, fun n G hG => (hin n G hG).2⟩
  exact ⟨z, a z, hz, voteEqM_of_slopes h B (zH_maps h B hz) (hbest z hz) e0 (zP_next V _ _ z) e1 hs, hs⟩

/-! ## Households that do not work -/

/-- **One low bound on returns (PROVED).** Claims pay at least capital's income, and they are worth at most the top of the band. -/
theorem numsM_low (h : VHypT V lbar M ch ψ) (B : VBand bl bh vb vt) :
    ∃ rl, 0 < rl ∧ ∀ z ∈ ZBox V MM ch, ∀ v n, rl ≤ (numsM V (hold ψ M) (holdV bl bh) z v).1 n := by
  have ha : 0 < V.prod.α - V.thi * lbar := by linarith [h.cap_ok]
  have hvt : 0 < max vt V.P.K0 := h.reg.K0_pos.trans_le (le_max_right _ _)
  have hY : ∀ n, 0 < V.prod.Y (cFl V n) (kFl V ψ n) := fun n => h.mreg.Y_pos (cFl_pos h n) (kFl_pos h n)
  obtain ⟨y, hy, hyn⟩ := exists_pos_le (fun n => V.prod.Y (cFl V n) (kFl V ψ n)) hY
  refine ⟨(V.prod.α - V.thi * lbar) * y / max vt V.P.K0, by positivity, fun z hz v n => ?_⟩
  have h1 : vIn V (holdV bl bh) v n ≤ max vt V.P.K0 := by
    unfold vIn
    rcases V.tr.par n with _ | m
    · exact le_max_right _ _
    · exact (holdV_low B m _).2.trans (le_max_left _ _)
  have h2 : y ≤ yN V (hold ψ M) z n := (hyn n).trans
    (h.mreg.Y_mono (cFl_pos h n) (cap_mem h hz n).1 (kFl_pos h n) (kN_mem h z n).1)
  have h3 : (V.prod.α - V.thi * lbar) * y ≤ payN V (hold ψ M) (holdV bl bh) z v n := by
    have g1 := mul_le_mul (split_pos h hz n).1 h2 hy.le (split_pos h hz n).2.2.1.le
    have g2 := (spN_bounds h hz n (hz n).2.2.2).2.1
    have g3 := (oldN_mem h B z v n).1
    unfold payN iN
    linarith
  exact div_le_div₀ (payN_pos h B hz v n).le h3 (vIn_pos h B v n) h1

omit [Fintype Nd] in
/-- Who works has no part in how capital follows from claims. -/
theorem zP_mix [Nonempty I] (ρ q : Nd → ℝ → ℝ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    zP (mix V ε h0 h1) ρ q = zP V ρ q := by
  have h2 : ∀ p t, capF (mix V ε h0 h1) ρ q p t = capF V ρ q p t := by
    intro p t
    induction t with
    | zero => rfl
    | succ t ih =>
      funext n
      simp only [capF, ih]
      rfl
  funext p n
  unfold zP
  rw [h2]
  rfl

/-- **One floor of consumption for every small `ε` (PROVED).** The household
could always carry out half of what may be carried, and consume the rest. -/
theorem mixM_floor [Nonempty I] (h : VHypT V lbar M ch ψ) (B : VBand bl bh vb vt) (j : I) :
    ∃ c : Nd → ℝ, (∀ n, 0 < c n) ∧ ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1 / 2), ∀ z ∈ ZBox V MM ch,
      ∀ v b, BestN (frameM V fun j => crraUtility (V.σ j)) (V.σ j) (numsM (mix V ε h0 h1) (hold ψ M) (holdV bl bh) z v).1
        (numsM (mix V ε h0 h1) (hold ψ M) (holdV bl bh) z v).2 j b →
      ∀ n, c n ≤ cN (frameM V fun j => crraUtility (V.σ j)) (numsM (mix V ε h0 h1) (hold ψ M) (holdV bl bh) z v).1
        (numsM (mix V ε h0 h1) (hold ψ M) (holdV bl bh) z v).2 j b n := by
  set T := frameM V fun j => crraUtility (V.σ j) with hT
  obtain ⟨rl, hrl, hrn⟩ := numsM_low (MM := MM) h B
  set q := rl / 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hF : 0 ≤ V.x0 j * V.P.K0 := mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
  have hw0 : 0 < V.prod.ω - (1 - V.tlo) * lbar := sub_pos.mpr h.wage_ok
  have hY : ∀ n, 0 < (V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V ψ n) := fun n =>
    mul_pos hw0 (h.mreg.Y_pos (cFl_pos h n) (kFl_pos h n))
  set low : Nd → ℝ := fun n => q * (q ^ V.tr.rank n * (V.x0 j * V.P.K0))
    + V.lq * V.ℓ j / 2 * ((V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V ψ n)) with hlow
  have hl : ∀ n, 0 < low n := fun n => by
    have h1 : 0 ≤ q * (q ^ V.tr.rank n * (V.x0 j * V.P.K0)) :=
      mul_nonneg hq0 (mul_nonneg (pow_nonneg hq0 _) hF)
    have h2 := mul_nonneg (div_nonneg (mul_nonneg V.keep.lq_pos.le (h.ℓ_nonneg j)) zero_le_two) (hY n).le
    rcases h.able j with h3 | ⟨h3, h4⟩
    · exact add_pos_of_nonneg_of_pos h1 (mul_pos (half_pos (mul_pos V.keep.lq_pos h3)) (hY n))
    · have hq1 : 0 < q := by rw [hq]; linarith
      exact add_pos_of_pos_of_nonneg
        (mul_pos hq1 (mul_pos (pow_pos hq1 _) (mul_pos h3 h.reg.K0_pos))) h2
  have hπ : ∀ n, 0 < T.π j n := fun n => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n)
  set S := ∑ k, T.π j k * low k ^ (1 - V.σ j) with hS
  have hBn : ∀ n, 0 < T.π j n * low n ^ (1 - V.σ j) := fun n =>
    mul_pos (hπ n) (Real.rpow_pos_of_pos (hl n) _)
  refine ⟨fun n => (T.π j n / S) ^ (1 / (V.σ j - 1)), fun n => Real.rpow_pos_of_pos
    (div_pos (hπ n) (sum_pos (fun k _ => hBn k) ⟨n, mem_univ n⟩)) _, fun ε h0 h1 z hz v b hb n => ?_⟩
  -- the plan that carries out half of what may be carried
  set pl : Nd → ℝ := fun n => q * (q ^ V.tr.rank n * (V.x0 j * V.P.K0)) with hpl
  have hain : ∀ n, ain T j pl n = q ^ V.tr.rank n * (V.x0 j * V.P.K0) := fun n => by
    show (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => pl m) = _
    rcases hp : V.tr.par n with _ | m
    · simp [V.tr.rank_root n hp]
    · rw [V.tr.rank_par n m hp, pow_succ]; simp only [hpl]; ring
  have hx : ∀ n, 0 ≤ q ^ V.tr.rank n * (V.x0 j * V.P.K0) := fun n =>
    mul_nonneg (pow_nonneg hq0 _) hF
  refine best_low (b := pl) (h.σ_gt_one j) hπ hb (fun n => ⟨mul_nonneg hq0 (hx n), fun hk => absurd (show (1:ℝ) = 0 from hk) one_ne_zero⟩) hl
    (fun n => ?_) hS.ge n
  · have hK := kN_pos h z n
    have hr : rl ≤ (numsM (mix V ε h0 h1) (hold ψ M) (holdV bl bh) z v).1 n := hrn z hz v n
    have hy : V.lq * V.ℓ j / 2 * ((V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V ψ n))
        ≤ (numsM (mix V ε h0 h1) (hold ψ M) (holdV bl bh) z v).2 j n := by
      have h2 : V.prod.Y (cFl V n) (kFl V ψ n) ≤ yN V (hold ψ M) z n :=
        h.mreg.Y_mono (cFl_pos h n) (cap_mem h hz n).1 (kFl_pos h n) (kN_mem h z n).1
      have h3 : V.lq * V.ℓ j / 2 ≤ (1 - ε) * V.lab j n + ε / Fintype.card I := by
        have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - ε by linarith) (lab_nonneg h j n)
        have := V.keep.lab_low j n
        have : 0 ≤ ε / Fintype.card I := by positivity
        linarith
      have h4 := mul_le_mul (split_pos h hz n).2.1 h2
        (h.mreg.Y_pos (cFl_pos h n) (kFl_pos h n)).le (split_pos h hz n).2.2.2.le
      exact mul_le_mul h3 h4 (hY n).le ((div_nonneg (mul_nonneg V.keep.lq_pos.le (h.ℓ_nonneg j)) zero_le_two).trans h3)
    have h5 := mul_le_mul_of_nonneg_right hr (hx n)
    unfold cN
    rw [hain]
    show q * _ + _ ≤ _ * _ + _ - q * _
    have h6 : rl = q + q := by rw [hq]; ring
    rw [h6] at h5
    linarith

/-- **A vote equilibrium on the tree under the reading (PROVED).** Capital is
read in the band. That the band is never left is
`CoreClaimsBand.claims_range`. A household may have no labour, when it starts with some claims. -/
theorem heldM_exists [Nonempty I] (h : VHypT V lbar M ch ψ) (B : VBand bl bh vb vt) :
    ∃ MM z a, z ∈ ZBox V MM ch ∧ 
      VoteEqM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z) a ∧ SlopesM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z) a := by
  classical
  obtain ⟨mm, hmm, hm⟩ := exists_pos_le (kFl V ψ) (kFl_pos h)
  set MM := claimTopM V vb vt M
  set T := frameM V fun j => crraUtility (V.σ j) with hT
  have he : ∀ N : ℕ, 0 < 1 / ((N : ℝ) + 2) ∧ 1 / ((N : ℝ) + 2) ≤ 1 / 2 := fun N =>
    ⟨by positivity, one_div_le_one_div_of_le two_pos (by linarith [N.cast_nonneg (α := ℝ)])⟩
  set e : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 2) with hedef
  have hex : ∀ N, ∃ z a, z ∈ ZBox V MM ch ∧ VoteEqM (mix V (e N) (he N).1 (he N).2) (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z) a ∧
      SlopesM (mix V (e N) (he N).1 (he N).2) (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z) a := fun N => by
    obtain ⟨h1, h2⟩ := mix_hyp h (he N).1 (he N).2
    have h3 := heldM_exists_workers h1 B h2 hmm hm
    rw [show zH (mix V (e N) (he N).1 (he N).2) ψ M bl bh = zH V ψ M bl bh from zP_mix _ _ _ _] at h3
    exact h3
  choose w b hw hv hs using hex
  have hb0 : ∀ N j n, 0 ≤ b N j n := fun N j n => (((hv N).best j).1 n).1
  have hbM : ∀ N j n, b N j n ≤ MM := fun N j n =>
    (single_le_sum (f := fun j => b N j n) (fun i _ => hb0 N i n) (mem_univ j)).trans
      (((hv N).clear n).symm.le.trans (hw N n).1.2)
  have hcomp : IsCompact (ZBox V MM ch ×ˢ
      Set.pi Set.univ fun _ : I => Set.pi Set.univ fun _ : Nd => Set.Icc 0 MM) := by
    rw [zbox_eq]
    exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨⟨z, a⟩, ⟨hz, -⟩, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := fun N => (w N, b N))
    fun N => ⟨hw N, fun j _ n _ => ⟨hb0 N j n, hbM N j n⟩⟩
  have hlz : Tendsto (fun N => w (φ N)) atTop (𝓝 z) := (continuous_fst.tendsto _).comp hlim
  have hla : ∀ j n, Tendsto (fun N => b (φ N) j n) atTop (𝓝 (a j n)) := fun j n =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp hlim) j) n
  have lim : ∀ {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) →
      Tendsto (fun N => f (w (φ N))) atTop (𝓝 (f z)) := fun hf =>
    (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlz, Eventually.of_forall fun n => hw _⟩)
  have hle : ∀ j n, Tendsto (fun N => (mix V (e (φ N)) (he _).1 (he _).2).lab j n) atTop
      (𝓝 (V.lab j n)) := fun j n => by
    have h1 : Tendsto e atTop (𝓝 0) := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      exact this.inv_tendsto_atTop.congr fun N => by simp [hedef]
    have h2 := h1.comp hφ.tendsto_atTop
    have h3 := ((h2.const_sub 1).mul_const (V.lab j n)).add (h2.div_const (Fintype.card I : ℝ))
    rw [sub_zero, one_mul, zero_div, add_zero] at h3
    exact h3
  -- returns and incomes
  have hr : ∀ n, Tendsto (fun N => (numsM (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (holdV bl bh) (zH V ψ M bl bh (w (φ N))) (vP (w (φ N)))).1 n) atTop
      (𝓝 ((numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)).1 n)) := fun n =>
    lim ((payN_cont h B n).div (vIn_cont n) fun z _ => (vIn_pos h B (vP z) n).ne')
  have hy : ∀ j n, Tendsto (fun N => (numsM (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (holdV bl bh) (zH V ψ M bl bh (w (φ N))) (vP (w (φ N)))).2 j n) atTop
      (𝓝 ((numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)).2 j n)) := fun j n => (hle j n).mul (lim (lift h B (wgN_cont h n)))
  have hcl : ∀ j (p : ℕ → Nd → ℝ) (p0 : Nd → ℝ), (∀ n, Tendsto (fun N => p N n) atTop (𝓝 (p0 n))) →
      ∀ n, Tendsto (fun N => ain T j (p N) n) atTop (𝓝 (ain T j p0 n)) := fun j p p0 hp n => by
    unfold ain
    rcases T.tr.par n with _ | m
    · exact tendsto_const_nhds
    · exact hp m
  have hcn : ∀ j (p : ℕ → Nd → ℝ) (p0 : Nd → ℝ), (∀ n, Tendsto (fun N => p N n) atTop (𝓝 (p0 n))) →
      ∀ n, Tendsto (fun N => cN T (numsM (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (holdV bl bh) (zH V ψ M bl bh (w (φ N))) (vP (w (φ N)))).1
        (numsM (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (holdV bl bh) (zH V ψ M bl bh (w (φ N))) (vP (w (φ N)))).2 j (p N) n) atTop
        (𝓝 (cN T (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)).1 (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)).2 j p0 n)) := fun j p p0 hp n =>
    (((hr n).mul (hcl j p p0 hp n)).add (hy j n)).sub (hp n)
  have hu : ∀ j (p : ℕ → Nd → ℝ) (p0 : Nd → ℝ), (∀ n, Tendsto (fun N => p N n) atTop (𝓝 (p0 n))) →
      (∀ n, 0 < cN T (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)).1 (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)).2 j p0 n) →
      Tendsto (fun N => uN T (V.σ j) (numsM (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (holdV bl bh) (zH V ψ M bl bh (w (φ N))) (vP (w (φ N)))).1
        (numsM (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (holdV bl bh) (zH V ψ M bl bh (w (φ N))) (vP (w (φ N)))).2 j (p N)) atTop
        (𝓝 (uN T (V.σ j) (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)).1 (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)).2 j p0)) :=
      fun j p p0 hp hpos => tendsto_finsetSum _ fun n _ => Tendsto.const_mul _ (by
    unfold crraUtility
    exact (((hcn j p p0 hp n).rpow_const (Or.inl (hpos n).ne')).sub_const 1).div_const _)
  -- plans stay best
  have hpos : ∀ j n, 0 < cN T (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)).1 (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)).2 j (a j) n :=
      fun j n => by
    obtain ⟨c, hc0, hc⟩ := mixM_floor (MM := max vt M) h B j
    exact (hc0 n).trans_le (ge_of_tendsto' (hcn j (fun N => b (φ N) j) (a j) (hla j) n) fun N =>
      hc _ (he _).1 (he _).2 _ (zH_maps h B (hw _)) _ _ ((hv (φ N)).best j) n)
  have hbest : ∀ j, BestN T (V.σ j) (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)).1 (numsM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z)).2 j (a j) :=
      fun j => by
    refine ⟨fun n => ⟨ge_of_tendsto' (hla j n) fun N => hb0 _ j n, fun hκ =>
      le_of_tendsto_of_tendsto' (hla j n) ((hcl j _ _ (hla j) n).const_mul _) fun N =>
        (((hv (φ N)).best j).1 n).2 hκ⟩, hpos j, fun p hp hpc => ?_⟩
    have h1 := hu j (fun _ => p) p (fun n => tendsto_const_nhds) hpc
    refine le_of_tendsto_of_tendsto h1 (hu j (fun N => b (φ N) j) (a j) (hla j) (hpos j)) ?_
    filter_upwards [eventually_all.mpr fun n => (hcn j (fun _ => p) p
      (fun n => tendsto_const_nhds) n).eventually_const_lt (hpc n)] with N hN
    exact ((hv (φ N)).best j).2.2 p hp hN
  -- the slopes of the ballots
  have hx : ∀ n j, Tendsto (fun N => xM V (holdV bl bh) (vP (w (φ N))) (b (φ N)) n j) atTop
      (𝓝 (xM V (holdV bl bh) (vP z) a n j)) := fun n j =>
    (hcl j _ _ (hla j) n).div (lim (vIn_cont n)) (vIn_pos h B (vP z) n).ne'
  have hmu : ∀ j n, Tendsto (fun N => muM (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (holdV bl bh) (zH V ψ M bl bh (w (φ N))) (vP (w (φ N))) (b (φ N)) j n)
      atTop (𝓝 (muM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z) a j n)) := fun j n =>
    Tendsto.const_mul _ ((hcn j _ _ (hla j) n).rpow_const (Or.inl (hpos j n).ne'))
  have hd1 : ∀ n j, Tendsto (fun N => dSplitM (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (holdV bl bh) (zH V ψ M bl bh (w (φ N))) (vP (w (φ N))) (b (φ N)) n j)
      atTop (𝓝 (dSplitM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z) a n j)) := fun n j =>
    (hmu j n).mul ((hle j n).sub (hx n j))
  have hmi : ∀ k j, Tendsto (fun N => mIncM (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (holdV bl bh) (zH V ψ M bl bh (w (φ N))) (vP (w (φ N))) (b (φ N)) k j)
      atTop (𝓝 (mIncM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z) a k j)) := fun k j => by
    have hm := mpc_cont (MM := max vt M) h k
    exact ((hx k j).mul (lim (lift h B (((continuousOn_const.sub ((zc k 2).mul continuousOn_const)).mul
      hm).add ((continuousOn_const.mul hm).sub continuousOn_const))))).add
        ((hle j k).mul (lim (lift h B ((continuousOn_const.sub
          ((continuousOn_const.sub (zc k 2)).mul continuousOn_const)).mul hm))))
  have hd2 : ∀ n j, Tendsto (fun N => dInvM (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (holdV bl bh) (zH V ψ M bl bh (w (φ N))) (vP (w (φ N))) (b (φ N)) n j)
      atTop (𝓝 (dInvM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z) a n j)) := fun n j => by
    refine ((hmu j n).mul (hx n j)).neg.add (tendsto_finsetSum _ fun k _ => ?_)
    show Tendsto (fun N => if V.tr.par k = some n then _ else _) _ _
    by_cases hk : V.tr.par k = some n
    · simp only [ite_eq_left hk]
      exact ((hmu j k).mul (hmi k j)).div_const _
    · simp only [ite_eq_right hk]
      exact tendsto_const_nhds
  have hdec : ∀ n G, VotingPower.Decisive ((V.rl n).weights (xM V (holdV bl bh) (vP z) a n)) (V.rl n).quota G →
      ∀ᶠ N in atTop, VotingPower.Decisive ((V.rl n).weights
        (xM V (holdV bl bh) (vP (w (φ N))) (b (φ N)) n)) (V.rl n).quota G := fun n G hG => by
    have h1 : ∀ j, Tendsto (fun N => (V.rl n).weights (xM V (holdV bl bh) (vP (w (φ N))) (b (φ N)) n) j)
        atTop (𝓝 ((V.rl n).weights (xM V (holdV bl bh) (vP z) a n) j)) := fun j =>
      ((V.keep.cont h.weights_cont n j).tendsto _).comp (tendsto_pi_nhds.mpr (hx n))
    exact ((tendsto_finsetSum _ fun j _ => h1 j).const_mul _).eventually_lt
      (tendsto_finsetSum _ fun j _ => h1 j) hG
  have hup : ∀ (d : I → ℝ) (dN : ℕ → I → ℝ), (∀ j, Tendsto (fun N => dN N j) atTop (𝓝 (d j))) →
      ∀ G : Finset I, ((∀ i ∈ G, 0 < d i) → ∀ᶠ N in atTop, ∀ i ∈ G, 0 < dN N i) ∧
        ((∀ i ∈ G, d i < 0) → ∀ᶠ N in atTop, ∀ i ∈ G, dN N i < 0) := fun d dN hd G =>
    ⟨fun hG => (eventually_all_finset G).mpr fun i hi => (hd i).eventually_const_lt (hG i hi),
      fun hG => (eventually_all_finset G).mpr fun i hi => (hd i).eventually_lt_const (hG i hi)⟩
  have hend : ∀ (n : Nd) (i : Fin 4) (o : ℝ), (∀ᶠ N in atTop, w (φ N) n i = o) → z n i = o :=
    fun n i o ho => tendsto_nhds_unique (lim (zc n i))
      ((tendsto_const_nhds (x := o)).congr' (ho.mono fun N hN => hN.symm))
  have hsl : SlopesM V (hold ψ M) (holdV bl bh) (zH V ψ M bl bh z) (vP z) a :=
    { split_up := fun n G hG hd => hend n 2 _ (((hdec n G hG).and
        ((hup _ _ (hd1 n) G).1 hd)).mono fun N hN => (hs (φ N)).split_up n G hN.1 hN.2)
      split_down := fun n G hG hd => hend n 2 _ (((hdec n G hG).and
        ((hup _ _ (hd1 n) G).2 hd)).mono fun N hN => (hs (φ N)).split_down n G hN.1 hN.2)
      invest_up := fun n G hG hd => hend n 3 _ (((hdec n G hG).and
        ((hup _ _ (hd2 n) G).1 hd)).mono fun N hN => (hs (φ N)).invest_up n G hN.1 hN.2)
      invest_down := fun n G hG hd => hend n 3 _ (((hdec n G hG).and
        ((hup _ _ (hd2 n) G).2 hd)).mono fun N hN => (hs (φ N)).invest_down n G hN.1 hN.2) }
  have e0 : ∀ n, z n 0 = ∑ j, a j n := fun n =>
    tendsto_nhds_unique (lim (zc n 0)) ((tendsto_finsetSum _ fun j _ => hla j n).congr fun N =>
      ((hv (φ N)).clear n).symm)
  have e1 : ∀ n, z n 1 = capOut V (hold ψ M) (zH V ψ M bl bh z) n := fun n =>
    tendsto_nhds_unique (lim (zc n 1)) ((lim (lift h B (capOut_cont h n))).congr fun N =>
      ((hv (φ N)).build n).symm)
  exact ⟨MM, z, a, hz, voteEqM_of_slopes h B (zH_maps h B hz) hbest e0 (zP_next V _ _ z) e1 hsl, hsl⟩

end Exists

end CoreClaimsTree

#print axioms CoreClaimsTree.heldM_exists_workers
#print axioms CoreClaimsTree.heldM_exists
#print axioms CoreClaimsTree.voteEqM_of_slopes
#print axioms CoreClaimsTree.zH_maps
#print axioms CoreClaimsTree.numsM_low
