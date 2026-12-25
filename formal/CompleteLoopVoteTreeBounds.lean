/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeWitness

/-!
# Bounds on a vote equilibrium that do not use the length of the tree

These serve the limit with no last date. Every constant depends on
technology, patience, labour, the levy bound and the bound `k` on closures in a
row, and not on how many dates the tree has.

## Results

- `weights_le` (**PROVED**): discounted chances add up to at most `1 / (1 - β)` on
  every tree whose first nodes have total chance at most one.
- `best_consumption_floor` (**PROVED**): a best plan never consumes less than
  `cLow`, which is the least income times a power of the discounted chance of the
  node. The argument compares it with carrying no claims, which is allowed at
  closed nodes too.
- `node_bounds` (**PROVED**): in any vote equilibrium in the band, bounds on
  capital, capacity, returns, incomes, consumption net of the cost of work, and
  claims, at every node.
- `votes_consumption_floor` (**PROVED**): existence as in `votes_on_every_tree`, for
  trees meeting `TreeOK` with root chances adding to at most one, with these bounds
  for every vote equilibrium in the band. `ballot_consumption_floor`: one set of
  constants for every narrower ballot `[lo, hi]` with `tlo ≤ lo ≤ hi ≤ thi`, on such
  trees for the changed data. The positive income floor is stated for households
  with labour.
- `reach_root` (**PROVED**): a tree of shocks has one first node, of chance one.
- `year_bounds_witness` (**PROVED**): one set of bounds serves the yearly
  economy of `CompleteLoopVoteTreeWitness` on trees of every length.

## Limits

- Curvature is above one and patience below one.
- The floor of consumption uses income from work. It is zero for a household with
  no labour, and `CompleteLoopVoteTreeOwners` gives such a household its own
  floor. The floor falls with the date and with the chance of the node.
-/

namespace CompleteLoopVoteTreeBounds

open Finset
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeRange CompleteLoopNodeRange CrraGeneralSigma

universe w

section Weights

variable {Nd : Type*} [Fintype Nd] [DecidableEq Nd]

/-- **Discounted chances add up to at most `1 / (1 - β)` (PROVED)**, however
long the tree is. -/
theorem weights_le {tr : CompleteLoopTree.Tree Nd} {pr : Nd → ℝ} {β : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (hp : ∀ n, 0 < pr n)
    (hsum : ∀ n, (∃ c, tr.par c = some n) →
      ∑ c ∈ univ.filter (fun c => tr.par c = some n), pr c = pr n)
    (hroot : ∑ n ∈ univ.filter (fun n => tr.par n = none), pr n ≤ 1) :
    ∑ n, β ^ tr.rank n * pr n ≤ 1 / (1 - β) := by
  set A := ∑ n, β ^ tr.rank n * pr n with hA
  have h1 : ∀ n, β ^ tr.rank n * pr n = (if tr.par n = none then pr n else 0)
      + ∑ m, if tr.par n = some m then β * (β ^ tr.rank m * pr n) else 0 := fun n => by
    rcases h : tr.par n with _ | m
    · simp [tr.rank_root n h]
    · rw [ite_eq_right (by simp), zero_add]
      simp only [Option.some.injEq]
      rw [sum_ite_eq univ m, ite_eq_left (mem_univ _), tr.rank_par n m h, pow_succ]
      ring
  have h2 : ∀ m, (∑ n, if tr.par n = some m then β * (β ^ tr.rank m * pr n) else 0)
      ≤ β * (β ^ tr.rank m * pr m) := fun m => by
    rw [← sum_filter]
    by_cases hm : ∃ c, tr.par c = some m
    · rw [← mul_sum, ← mul_sum, hsum m hm]
    · rw [sum_eq_zero fun c hc => absurd ⟨c, (mem_filter.mp hc).2⟩ hm]
      exact mul_nonneg hβ.le (mul_nonneg (pow_nonneg hβ.le _) (hp m).le)
  have h3 : A ≤ 1 + β * A := by
    calc A = ∑ n, ((if tr.par n = none then pr n else 0)
          + ∑ m, if tr.par n = some m then β * (β ^ tr.rank m * pr n) else 0) :=
          sum_congr rfl fun n _ => h1 n
      _ = ∑ n ∈ univ.filter (fun n => tr.par n = none), pr n
          + ∑ m, ∑ n, if tr.par n = some m then β * (β ^ tr.rank m * pr n) else 0 := by
          rw [sum_add_distrib, ← sum_filter, sum_comm]
      _ ≤ 1 + ∑ m, β * (β ^ tr.rank m * pr m) :=
          add_le_add hroot (sum_le_sum fun m _ => h2 m)
      _ = _ := by rw [← mul_sum]
  rw [le_div_iff₀ (by linarith)]
  linarith

end Weights

/-- **The floor of consumption** at a node reached at date `t` with chance `p`,
for a household whose income is always at least `y`. -/
noncomputable def cLow (σ β y : ℝ) (t : ℕ) (p : ℝ) : ℝ :=
  y * ((1 - β) * (β ^ t * p)) ^ (1 / (σ - 1))

theorem cLow_pos {σ β y p : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hy : 0 < y) (hp : 0 < p) (t : ℕ) :
    0 < cLow σ β y t p :=
  mul_pos hy (Real.rpow_pos_of_pos (mul_pos (by linarith) (mul_pos (pow_pos hβ t) hp)) _)

/-- **A best plan never consumes less than a floor that does not depend on the
length of the tree (PROVED).** With curvature above one, a household that
carries no claims consumes its income at least. Its best plan is worth no
less, so no single node can be too poor. -/
theorem best_consumption_floor {Nd I : Type*} [Fintype Nd] [DecidableEq Nd] {T : TreeEcon Nd I}
    {σ β ymin : ℝ} {r : Nd → ℝ} {y : I → Nd → ℝ} {j : I} {a : Nd → ℝ} {pr : Nd → ℝ}
    (hσ : 1 < σ) (hβ : 0 < β) (hβ1 : β < 1) (hπ : ∀ n, T.π j n = β ^ T.tr.rank n * pr n)
    (hp : ∀ n, 0 < pr n)
    (hsum : ∀ n, (∃ c, T.tr.par c = some n) →
      ∑ c ∈ univ.filter (fun c => T.tr.par c = some n), pr c = pr n)
    (hroot : ∑ n ∈ univ.filter (fun n => T.tr.par n = none), pr n ≤ 1)
    (hF : 0 ≤ T.F0 j) (hdep : T.dep ≤ 1) (hr : ∀ n, 0 ≤ r n) (hy0 : 0 < ymin)
    (hy : ∀ n, ymin ≤ y j n) (h : BestN T σ r y j a) (n : Nd) :
    cLow σ β ymin (T.tr.rank n) (pr n) ≤ cN T r y j a n := by
  have hx : ∀ n, 0 ≤ ain T j (fun _ => (0 : ℝ)) n := fun n => by
    unfold ain
    rcases T.tr.par n with _ | m
    · exact hF
    · exact le_rfl
  have hq := mul_pos (pow_pos hβ (T.tr.rank n)) (hp n)
  have h1 := best_low (b := fun _ => 0) (low := fun _ => ymin) (B := ymin ^ (1 - σ) / (1 - β)) hσ
    (fun n => by rw [hπ]; exact mul_pos (pow_pos hβ _) (hp n)) h
    (fun n => ⟨le_rfl, fun _ => mul_nonneg (by linarith) (hx n)⟩) (fun _ => hy0)
    (fun n => by unfold cN; linarith [hy n, mul_nonneg (hr n) (hx n)]) (by
      rw [← sum_mul]
      simp only [hπ]
      have := mul_le_mul_of_nonneg_right (weights_le hβ hβ1 hp hsum hroot)
        (Real.rpow_nonneg hy0.le (1 - σ))
      rwa [one_div_mul_eq_div] at this) n
  refine le_trans (le_of_eq ?_) h1
  unfold cLow
  have hs : σ - 1 ≠ 0 := by linarith
  rw [hπ, div_div_eq_mul_div, div_eq_mul_inv _ (ymin ^ (1 - σ)), ← Real.rpow_neg hy0.le,
    Real.mul_rpow (mul_pos hq (by linarith)).le (Real.rpow_nonneg hy0.le _), ← Real.rpow_mul hy0.le,
    show -(1 - σ) * (1 / (σ - 1)) = 1 by field_simp; ring, Real.rpow_one, mul_comm ymin,
    mul_comm (1 - β)]

/-! ## The bounds of a vote equilibrium -/

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- The least income of household `j` from work, net of its largest part of
the levy, when capital is at least `m0` and capacity at least `c`. -/
noncomputable def yLow (D : VData I κ J) (lbar m0 c : ℝ) (j : I) : ℝ :=
  D.ℓ j * ((D.prod.ω - (1 - D.tlo) * lbar) * D.prod.Y c m0)

/-- All goods there can ever be at a node when capital is at most `M`. -/
noncomputable def gTop (D : VData I κ J) (M : ℝ) : ℝ := D.prod.top M + (1 - D.P.δ) * M

/-- **Bounds at a node.** `V.lq` is the part of its labour that a household keeps at every
node. It is one when labour does not differ by node. Each side is a function of the primitives, the levels
`m0`, `M`, `c`, `ch`, and for the floor of consumption also of the date and
the chance of the node. -/
structure NodeBounds {Nd : Type*} (V : VTree Nd I κ J) (lbar m0 M c ch : ℝ) (z : Plan Nd)
    (a : I → Nd → ℝ) (n : Nd) : Prop where
  capital : m0 ≤ kN V plain z n ∧ kN V plain z n ≤ M
  capacity : c ≤ cap V z n ∧ cap V z n ≤ ch
  returns : 0 ≤ (nums V plain z).1 n ∧ (nums V plain z).1 n ≤ RbV V m0 M
  income : ∀ j, V.lq * yLow V.toVData lbar m0 c j ≤ (nums V plain z).2 j n ∧
    (nums V plain z).2 j n ≤ YbV V M
  /-- consumption net of the cost of work -/
  consumption : ∀ j, cLow (V.σ j) (V.P.β j) (V.lq * yLow V.toVData lbar m0 c j) (V.tr.rank n)
      (V.pr n) ≤ cons V z a j n ∧ cons V z a j n ≤ gTop V.toVData M
  claims : ∀ j, 0 ≤ a j n ∧ a j n ≤ gTop V.toVData M

section Bounds

variable {Nd : Type*} [Fintype Nd] [DecidableEq Nd] {V : VTree Nd I κ J} {lbar M ch m0 c : ℝ}
  {ψ : Nd → ℝ}

omit [Fintype Nd] [DecidableEq Nd] in
/-- In the band the reading does not change returns and incomes. -/
theorem nums_plain {z : Plan Nd}
    (hr : ∀ n, CompleteLoopVoteTree.Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) :
    nums V (hold ψ M) z = nums V plain z := by
  have ek := kN_plain (V := V) hr
  have es := spN_plain (V := V) hr
  have hi : iN V (hold ψ M) z = iN V plain z := by funext n; unfold iN; rw [es]
  have hy : yN V (hold ψ M) z = yN V plain z := by funext n; unfold yN; rw [ek]
  have hrn : rnN V (hold ψ M) z = rnN V plain z := by funext n; unfold rnN; rw [ek]
  have hc : capI V (hold ψ M) z = capI V plain z := by
    funext n; unfold capI; rw [ek, hi, hy, hrn]
  have hw : wgN V (hold ψ M) z = wgN V plain z := by funext n; unfold wgN; rw [hy]
  unfold nums; rw [ek, hc, hw]

omit [DecidableEq Nd] in
/-- In a vote equilibrium in the band, returns are at least what is left after
depreciation. -/
theorem return_ge (h : VHypT V lbar M ch ψ) {z : Plan Nd} {a : I → Nd → ℝ}
    (hv : VoteEq V plain z a)
    (hr : ∀ n, CompleteLoopVoteTree.Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) (k : Nd) :
    1 - V.P.δ ≤ (nums V plain z).1 k := by
  obtain ⟨MM, hz⟩ := in_box h ((voteEq_hold_iff hr).1.mpr hv)
  rw [← nums_plain (V := V) hr]
  have hK := kN_pos h z k
  show _ ≤ capI V (hold ψ M) z k / kN V (hold ψ M) z k
  rw [le_div_iff₀ hK]
  have h2 := mul_pos (split_pos h hz k).2.2.1 (yN_pos h hz k)
  have h3 := (spN_bounds h hz k (hz k).2.2.2).2.1
  unfold CompleteLoopVoteTree.capI iN
  linarith

/-- **Every vote equilibrium in the band has these bounds (PROVED).** -/
theorem node_bounds (h : VHypT V lbar M ch ψ) (hm : 0 < m0) (hmK : m0 ≤ V.P.K0)
    (hψ : ∀ n, m0 ≤ ψ n) (hc : 0 < c) (hcT : c ≤ capTot V.P) (hcl : ∀ n, c ≤ V.cl n)
    (hβ1 : ∀ j, V.P.β j < 1)
    (hsum : ∀ n, (∃ k, V.tr.par k = some n) →
      ∑ k ∈ univ.filter (fun k => V.tr.par k = some n), V.pr k = V.pr n)
    (hroot : ∑ n ∈ univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1) {z : Plan Nd}
    {a : I → Nd → ℝ} (hv : VoteEq V plain z a)
    (hr : ∀ n, CompleteLoopVoteTree.Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) (n : Nd) :
    NodeBounds V lbar m0 M c ch z a n := by
  obtain ⟨MM, hz⟩ := in_box h ((voteEq_hold_iff hr).1.mpr hv)
  have ek := kN_plain (V := V) hr
  have es := spN_plain (V := V) hr
  have hk : ∀ n, m0 ≤ kFl V ψ n := fun n => by
    unfold kFl
    rcases V.tr.par n with _ | i
    · exact hmK
    · exact hψ i
  have hcf : ∀ n, c ≤ cFl V n := fun n => by
    unfold cFl
    rcases V.tr.par n with _ | i
    · exact hcT
    · exact hcl i
  have hn := nums_plain hr
  have hw0 : 0 < V.prod.ω - (1 - V.tlo) * lbar := sub_pos.mpr h.wage_ok
  have hY0 := h.mreg.Y_pos hc hm
  have hylow : ∀ j, 0 ≤ V.lq * yLow V.toVData lbar m0 c j := fun j =>
    mul_nonneg V.keep.lq_pos.le (mul_nonneg (h.ℓ_nonneg j) (mul_pos hw0 hY0).le)
  have hinc : ∀ j n, V.lq * yLow V.toVData lbar m0 c j ≤ (nums V plain z).2 j n := fun j n => by
    have h1 := (split_pos h hz n).2.1
    have h2 : V.prod.Y c m0 ≤ yN V (hold ψ M) z n :=
      h.mreg.Y_mono hc ((hcf n).trans (cap_mem h hz n).1) hm ((hk n).trans (kN_mem h z n).1)
    rw [← hn]
    show V.lq * (V.ℓ j * _) ≤ V.lab j n * _
    rw [← mul_assoc]
    exact mul_le_mul (V.keep.lab_low j n) (mul_le_mul h1 h2 hY0.le (split_pos h hz n).2.2.2.le)
      (mul_pos hw0 hY0).le (lab_nonneg h j n)
  have hnum : ∀ n, (0 ≤ (nums V plain z).1 n ∧ (nums V plain z).1 n ≤ RbV V m0 M) ∧
      ∑ j, (nums V plain z).2 j n ≤ YbV V M := fun n => by
    have h1 := nums_mem (ybar := 0) h hm hk (fun j n => mul_nonneg (lab_nonneg h j n) (mul_nonneg hw0.le
      (h.mreg.Y_pos (cFl_pos h n) (kFl_pos h n)).le)) hz
    rw [hn] at h1
    exact ⟨h1.1 n, h1.2.2 n⟩
  have hK := kN_mem h z n
  rw [ek] at hK
  have hK0 : 0 < kN V plain z n := by rw [← ek]; exact kN_pos h z n
  have hclaim : ∀ j n, 0 ≤ a j n := fun j n => ((hv.best j).1 n).1
  have hcons : ∀ j n, 0 < cons V z a j n := fun j n => (hv.best j).2.1 n
  -- all consumption and all claims carried out are at most the goods there
  have hgoods : ∑ j, cons V z a j n + ∑ j, a j n ≤ gTop V.toVData M := by
    have h1 := goods_cons h.x0_sum h.ℓ_sum h.mreg hv n hK0 (cap_pos h hz n)
    have h2 := spN_bounds h hz n (hz n).2.2.2
    rw [es] at h2
    have hY : 0 < yN V plain z n := h.mreg.Y_pos (cap_pos h hz n) hK0
    have h3 := mul_nonneg (h.lam_nonneg n) hY.le
    have h4 := mul_nonneg h.mreg.uc_pos.le (lt_min (h.mreg.D_pos hK0) (cap_pos h hz n)).le
    have h5 := mul_nonneg (show 0 ≤ 1 - V.prod.α - V.prod.γ - V.prod.ω by linarith [h.mreg.shares]) hY.le
    have h6 : yN V plain z n ≤ V.prod.top M :=
      (h.mreg.Y_le_top (cap_pos h hz n) hK0).trans (h.mreg.top_mono hK0 hK.2)
    have h7 := mul_le_mul_of_nonneg_left hK.2 (sub_nonneg.mpr h.reg.δ_le_one)
    have h8 : 0 ≤ iN V plain z n := h2.1
    rw [← hv.clear n]
    unfold gTop
    linarith
  have hS1 : 0 ≤ ∑ j, cons V z a j n := sum_nonneg fun j _ => (hcons j n).le
  have hS2 : 0 ≤ ∑ j, a j n := sum_nonneg fun j _ => hclaim j n
  refine ⟨⟨(hk n).trans hK.1, hK.2⟩, ⟨(hcf n).trans (cap_mem h hz n).1, (cap_mem h hz n).2⟩,
    (hnum n).1, fun j => ⟨hinc j n, ?_⟩, fun j => ⟨?_, ?_⟩, fun j => ⟨hclaim j n, ?_⟩⟩
  · exact (single_le_sum (f := fun j => (nums V plain z).2 j n)
      (fun i _ => (hylow i).trans (hinc i n)) (mem_univ j)).trans (hnum n).2
  · rcases (hylow j).eq_or_lt with h0 | h0
    · unfold cLow; rw [← h0, zero_mul]; exact (hcons j n).le
    exact best_consumption_floor (T := frame V fun j => crraUtility (V.σ j)) (h.σ_gt_one j)
      (h.reg.β_pos j) (hβ1 j) (fun _ => rfl) h.pr_pos hsum hroot
      (mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le) h.reg.δ_le_one (fun n => (hnum n).1.1) h0
      (hinc j) (hv.best j) n
  · linarith [single_le_sum (f := fun j => cons V z a j n) (fun i _ => (hcons i n).le) (mem_univ j)]
  · linarith [single_le_sum (f := fun j => a j n) (fun i _ => hclaim i n) (mem_univ j)]

end Bounds

/-- **The same constants for every ballot (PROVED).** `votes_consumption_floor` with one set of
constants for every ballot `[lo, hi]` inside the economy's own. -/
theorem ballot_consumption_floor [Nonempty I] {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar)
    (k : ℕ) :
    ∃ m0 M c cT ch, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧ c ≤ cT ∧
      ∀ (lo hi : ℝ), D.tlo ≤ lo → lo ≤ hi → hi ≤ D.thi →
      (∀ j, 0 < D.ℓ j → 0 < yLow { D with tlo := lo, thi := hi } lbar m0 c j) ∧
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J),
        V.toVData = { D with tlo := lo, thi := hi } →
        V.cl = (fun _ => cT) → TreeOK V.tr V.lam V.kap V.pr lbar k →
        ∑ n ∈ univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1 →
        VHypT V lbar M ch (fun _ => m0) ∧
        (∃ z a, VoteEq V plain z a ∧ Slopes V plain z a ∧
          ∀ n, CompleteLoopVoteTree.Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
        ∀ z a, VoteEq V plain z a →
          (∀ n, CompleteLoopVoteTree.Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) →
          ∀ n, NodeBounds V lbar m0 M c ch z a n := by
  obtain ⟨m0, M, cT, ch, h1, h2, h3, h4, h⟩ := votes_on_every_ballot.{w} b k
  have hc : 0 < min cT (capTot D.P) := lt_min h4 (capTot_pos b.reg)
  refine ⟨m0, M, min cT (capTot D.P), cT, ch, h1, h2, h3, hc, min_le_left _ _,
    fun lo hi hlo hlh hhi => ⟨fun j hj =>
      mul_pos hj (mul_pos (sub_pos.mpr (b.ballot hlo hlh hhi).wage_ok) (b.mreg.Y_pos hc h1)),
    fun Nd _ _ V hV hcl t hroot => ?_⟩⟩
  obtain ⟨hyp, hex⟩ := h lo hi hlo hlh hhi Nd V hV hcl t
  refine ⟨hyp, hex, fun z a hv hr n => ?_⟩
  have e : V.P = D.P := congrArg (fun d => d.P) hV
  exact node_bounds hyp h1 (by rw [e]; exact h2) (fun _ => le_rfl) hc (by rw [e]; exact min_le_right _ _)
    (fun n => by rw [hcl]; exact min_le_left _ _) (by rw [e]; exact b.β_lt_one) t.pr_sum hroot hv hr n

/-- **Votes on every finite tree, with bounds that do not use its length
(PROVED).** The levels are those of `votes_on_every_tree`. Every vote
equilibrium in the band, on every tree, has the bounds of `NodeBounds` at
every node. The floor of consumption depends only on the date and the chance
of the node, and it is above zero for a household with some labour. -/
theorem votes_consumption_floor [Nonempty I] {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar)
    (k : ℕ) :
    ∃ m0 M c cT ch, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧ c ≤ cT ∧
      (∀ j, 0 < D.ℓ j → 0 < yLow D lbar m0 c j) ∧
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J), V.toVData = D →
        V.cl = (fun _ => cT) → TreeOK V.tr V.lam V.kap V.pr lbar k →
        ∑ n ∈ univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1 →
        VHypT V lbar M ch (fun _ => m0) ∧
        (∃ z a, VoteEq V plain z a ∧ Slopes V plain z a ∧
          ∀ n, CompleteLoopVoteTree.Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
        ∀ z a, VoteEq V plain z a →
          (∀ n, CompleteLoopVoteTree.Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) →
          ∀ n, NodeBounds V lbar m0 M c ch z a n := by
  obtain ⟨m0, M, c, cT, ch, h1, h2, h3, h4, h5, h⟩ := ballot_consumption_floor.{w} b k
  exact ⟨m0, M, c, cT, ch, h1, h2, h3, h4, h5, h D.tlo D.thi le_rfl b.tlo_le le_rfl⟩

/-! ## Trees of shocks -/

section Shocks

open InstitutionalAccessControl CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairEquilibrium CompleteLoopVoteTreeWitness

/-- A tree of shocks has one first node, and its chance is one. -/
theorem reach_root {St : Type*} {P : List St → St → ℝ} {T : ℕ} [Fintype (RHist P T)]
    [DecidableEq (RHist P T)] :
    ∑ n ∈ univ.filter (fun n => (reachTree P T).par n = none), histProb P (nodeList n.1) ≤ 1 := by
  have h1 : ∀ n ∈ univ.filter (fun n => (reachTree P T).par n = none),
      histProb P (nodeList n.1) = 1 := fun n hn => by
    rw [reach_follows.root n (mem_filter.mp hn).2]; rfl
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
  have h2 : (univ.filter (fun n => (reachTree P T).par n = none)).card ≤ 1 := by
    refine card_le_one.mpr fun n hn m hm => Subtype.ext ?_
    have e1 : n.1.1.val = 0 := (reachTree P T).rank_root n (mem_filter.mp hn).2
    have e2 : m.1.1.val = 0 := (reachTree P T).rank_root m (mem_filter.mp hm).2
    obtain ⟨⟨⟨t, ht⟩, v⟩, hr⟩ := n
    obtain ⟨⟨⟨t', ht'⟩, v'⟩, hr'⟩ := m
    obtain rfl : t = 0 := e1
    obtain rfl : t' = 0 := e2
    exact congrArg (Sigma.mk _) (funext fun i => i.elim0)
  exact_mod_cast h2

/-- The yearly tree of budget cuts, with the levy that reacts, meets every
condition on a tree, with at most one closure in a row. -/
theorem year_ok (T : ℕ) [Fintype (RHist (cutLaw (1 / 4)) T)]
    [DecidableEq (RHist (cutLaw (1 / 4)) T)] : TreeOK (reachTree (cutLaw (1 / 4)) T)
      (fun n => levyAt id canonicalInstitutionalState (raiseRule 150 200) (nodeList n.1)
        * (1 / 10000 : ℝ))
      (fun n => switchAt id canonicalInstitutionalState (raiseRule 150 200) (nodeList n.1))
      (fun n => histProb (cutLaw (1 / 4)) (nodeList n.1)) (1 / 50) 1 := by
  have hv := canonical_institutional_viability
  have hw := reach_weights (T := T) (cutLaw_nonneg quarter0 quarter1) (cutLaw_sum _)
    (E := houses (full yearD) yearD.x0 (reachTree (cutLaw (1 / 4)) T) (fun _ => 1)
      fun n => nodeProb (cutLaw (1 / 4)) n.1) rfl yearD_base.reg.β_pos fun j n => rfl
  exact
    { lam_nonneg := fun n => mul_nonneg (Nat.cast_nonneg _) (by norm_num)
      lam_le := fun n => by
        have hl : (levyAt id canonicalInstitutionalState (raiseRule 150 200) (nodeList n.1) : ℝ)
            ≤ 200 := by
          exact_mod_cast raise_le _ _
        show (levyAt id canonicalInstitutionalState (raiseRule 150 200) (nodeList n.1) : ℝ)
          * (1 / 10000) ≤ 1 / 50
        linarith
      open_or := fun n => by
        show switchAt id canonicalInstitutionalState (raiseRule 150 200) _ = 0 ∨
          switchAt id canonicalInstitutionalState (raiseRule 150 200) _ = 1
        unfold switchAt; split_ifs <;> simp
      rows := raise_row hv fun h s hr _ => wit_le _ hr
      pr_pos := hw.p_pos
      pr_sum := hw.p_children }

/-- **Witness (PROVED).** One set of bounds, with a floor of consumption above
zero at every node, for the yearly economy with votes on trees of every length. -/
theorem year_bounds_witness :
    ∃ m0 M c cT ch, 0 < m0 ∧ 0 < c ∧ (∀ j, 0 < yLow yearD (1 / 50) m0 c j) ∧ ∀ (T : ℕ)
      [Fintype (RHist (cutLaw (1 / 4)) T)] [DecidableEq (RHist (cutLaw (1 / 4)) T)],
      ∃ z a, VoteEq (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
          canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4)) yearD (1 / 10000)
          fun _ => cT) plain z a ∧
        ∀ n, NodeBounds (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
          canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4)) yearD (1 / 10000)
          fun _ => cT) (1 / 50) m0 M c ch z a n ∧
          ∀ j, 0 < cLow 2 (yearD.P.β j) (yLow yearD (1 / 50) m0 c j)
            ((reachTree (cutLaw (1 / 4)) T).rank n) (histProb (cutLaw (1 / 4)) (nodeList n.1)) := by
  have hv := canonical_institutional_viability
  obtain ⟨m0, M, c, cT, ch, h1, -, -, h4, -, h6, h⟩ := votes_consumption_floor yearD_base 1
  have h6 : ∀ j, 0 < yLow yearD (1 / 50) m0 c j := fun j => h6 j (by norm_num [yearD])
  refine ⟨m0, M, c, cT, ch, h1, h4, h6, fun T _ _ => ?_⟩
  have hP0 := cutLaw_nonneg quarter0 quarter1
  have hw := reach_weights (T := T) hP0 (cutLaw_sum _) (E := houses (full yearD) yearD.x0
    (reachTree (cutLaw (1 / 4)) T) (fun _ => 1) fun n => nodeProb (cutLaw (1 / 4)) n.1) rfl
    yearD_base.reg.β_pos fun j n => rfl
  obtain ⟨-, ⟨z, a, e1, -, e3⟩, e4⟩ := h _ (voteOn (reachTree (cutLaw (1 / 4)) T)
    (fun n => nodeList n.1) id canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4))
    yearD (1 / 10000) fun _ => cT) rfl rfl
    (year_ok T) reach_root
  exact ⟨z, a, e1, fun n => ⟨e4 z a e1 e3 n, fun j =>
    cLow_pos (yearD_base.reg.β_pos j) (yearD_base.β_lt_one j) (h6 j) (hw.p_pos n) _⟩⟩

end Shocks

end CompleteLoopVoteTreeBounds

#print axioms CompleteLoopVoteTreeBounds.weights_le
#print axioms CompleteLoopVoteTreeBounds.cLow_pos
#print axioms CompleteLoopVoteTreeBounds.best_consumption_floor
#print axioms CompleteLoopVoteTreeBounds.nums_plain
#print axioms CompleteLoopVoteTreeBounds.return_ge
#print axioms CompleteLoopVoteTreeBounds.node_bounds
#print axioms CompleteLoopVoteTreeBounds.ballot_consumption_floor
#print axioms CompleteLoopVoteTreeBounds.votes_consumption_floor
#print axioms CompleteLoopVoteTreeBounds.reach_root
#print axioms CompleteLoopVoteTreeBounds.year_ok
#print axioms CompleteLoopVoteTreeBounds.year_bounds_witness
