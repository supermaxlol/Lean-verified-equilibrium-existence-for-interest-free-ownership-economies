/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTree
import CompleteLoopRepairTree

/-!
# The milestone chain on the tree, with votes in it

What a vote equilibrium on a finite tree of shocks delivers at each node.

## Results

- `goods_vote` (**PROVED**): goods balance at every node with nothing left
  over. What households use (`eats`) is their consumption and the cost of the
  hours they work.
- `fixed_hours_shares` (**PROVED**): with fixed hours that balance holds only
  if labour is paid all that capital and compute leave.
- `net_income`, `owes` (**PROVED**): each household's part of the levy in the
  voted split, and its income before and after it.
- `split_moves`, `split_low`, `split_high` (**PROVED**): when a decisive
  coalition wants another split, the split in force moves.
- `vote_at`, `vote_chain` (**PARTIAL**): the chain at every node of an
  equilibrium whose capital stays in the band. The band is assumed here.
  `CompleteLoopVoteTreeRange.votes_chain_from_primitives` has the same
  conclusion with no band assumed.
- `floor_share`, `small_floor` (**PROVED**): technology gives one share of the
  demand for compute, the same at every level of capital, up to which the
  rent can always keep a floor of capacity.

## NEGATIVE

- `lost_share_NEGATIVE`: drop the tie between the gap in the shares and the
  cost of work. With fixed hours goods go missing at every node.

## Gap

- **The levy counts as used up.** In `VoteAt.goods` the whole levy leaves the
  households. What the institution does with it, and what stays in its budget,
  is not followed here.
-/

namespace CompleteLoopVoteTreeChain

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree CrraGeneralSigma

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## Goods at a node -/

section Goods

variable [Fintype Nd] {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ}

/-- Claims brought into a node add up to its capital. -/
theorem owned_all (hx : ∑ j, V.x0 j = 1) (hv : VoteEq V plain z a) (n : Nd) :
    ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n := by
  show ∑ j, (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => a j m) = match V.tr.par n with
      | none => V.P.K0
      | some m => plain m (z m 0)
  rcases V.tr.par n with _ | m
  · show ∑ j, V.x0 j * V.P.K0 = V.P.K0
    rw [← sum_mul, hx, one_mul]
  · exact (hv.clear m).symm

/-- What household `j` consumes at a node. -/
noncomputable def cons (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (j : I) (n : Nd) : ℝ :=
  cN (frame V fun j => crraUtility (V.σ j)) (nums V plain z).1 (nums V plain z).2 j (a j) n

/-- The goods household `j` uses at a node. Its wages in `nums` are net of the
cost of its work, so what it uses is `cons` and that cost. With fixed hours
the cost is zero and this is its consumption. -/
noncomputable def eats (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (j : I) (n : Nd) : ℝ :=
  cons V z a j n + V.work j (cap V z n) (kN V plain z n)

/-- What households consume beyond the cost of work, with everything else that
uses goods, is short of output by the part of output that is paid to nobody. -/
theorem goods_cons (hx : ∑ j, V.x0 j = 1) (hℓ : ∑ j, V.ℓ j = 1) (hP : MktReg V.prod)
    (hv : VoteEq V plain z a) (n : Nd) (hK : 0 < kN V plain z n) (hC : 0 < cap V z n) :
    ∑ j, cons V z a j n + z n 0 + iN V plain z n + V.lam n * yN V plain z n
        + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
        + (1 - V.prod.α - V.prod.γ - V.prod.ω) * yN V plain z n
      = yN V plain z n + (1 - V.P.δ) * kN V plain z n := by
  have h1 : ∑ j, cons V z a j n = capI V plain z n + wgN V plain z n - z n 0 := by
    show ∑ j, (capI V plain z n / kN V plain z n
      * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n + V.lab j n * wgN V plain z n - a j n) = _
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, owned_all hx hv n, ← sum_mul, V.keep.lab_sum hℓ n, one_mul,
      div_mul_cancel₀ _ hK.ne', hv.clear n]
  have h2 : rnN V plain z n = V.prod.γ * yN V plain z n
      - V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n) := hP.rn_eq hC hK
  rw [h1]
  unfold capI wgN
  rw [h2]
  ring

/-- **Goods balance at every node, with nothing left over (PROVED).** What the
households use, the capital they carry out, the voted investment in capacity,
the levy and the running cost of the compute in use are all of output and the
undepreciated capital. The rent that is not invested is part of what
households use or carry out, so no goods are lost when compute is scarce. -/
theorem goods_vote (hx : ∑ j, V.x0 j = 1) (hℓ : ∑ j, V.ℓ j = 1) (hP : MktReg V.prod)
    (hw : ∀ C K, 0 < C → 0 < K →
      ∑ j, V.work j C K = (1 - V.prod.α - V.prod.γ - V.prod.ω) * V.prod.Y C K)
    (hv : VoteEq V plain z a) (n : Nd) (hK : 0 < kN V plain z n) (hC : 0 < cap V z n) :
    ∑ j, eats V z a j n + z n 0 + iN V plain z n + V.lam n * yN V plain z n
        + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
      = yN V plain z n + (1 - V.P.δ) * kN V plain z n := by
  have h1 := goods_cons hx hℓ hP hv n hK hC
  have h3 : ∑ j, V.work j (cap V z n) (kN V plain z n)
      = (1 - V.prod.α - V.prod.γ - V.prod.ω) * yN V plain z n := hw _ _ hC hK
  unfold eats
  rw [sum_add_distrib, h3]
  linarith

/-- **NEGATIVE: a share of output that nobody gets is a leak.** Drop the tie
between the gap and the cost of work. If hours are fixed and the three shares
add up to less than one, then in every vote equilibrium goods go missing at
every node. -/
theorem lost_share_NEGATIVE (hx : ∑ j, V.x0 j = 1) (hℓ : ∑ j, V.ℓ j = 1) (hP : MktReg V.prod)
    (h0 : ∀ j C K, V.work j C K = 0) (hgap : V.prod.α + V.prod.γ + V.prod.ω < 1)
    (hv : VoteEq V plain z a) (n : Nd) (hK : 0 < kN V plain z n) (hC : 0 < cap V z n) :
    ∑ j, eats V z a j n + z n 0 + iN V plain z n + V.lam n * yN V plain z n
        + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
      < yN V plain z n + (1 - V.P.δ) * kN V plain z n := by
  have h1 := goods_cons hx hℓ hP hv n hK hC
  have hY : 0 < yN V plain z n := hP.Y_pos hC hK
  unfold eats
  simp only [h0, add_zero]
  nlinarith [mul_pos (show 0 < 1 - V.prod.α - V.prod.γ - V.prod.ω by linarith) hY]

omit [Fintype Nd] in
/-- **With fixed hours the shares have to add up (PROVED).** If no household
has a cost of work, labour is paid all that capital and compute leave. -/
theorem fixed_hours_shares (hP : MktReg V.prod)
    (hw : ∀ C K, 0 < C → 0 < K →
      ∑ j, V.work j C K = (1 - V.prod.α - V.prod.γ - V.prod.ω) * V.prod.Y C K)
    (h0 : ∀ j C K, V.work j C K = 0) : V.prod.ω = 1 - V.prod.α - V.prod.γ := by
  have h1 := hw 1 1 one_pos one_pos
  simp only [h0, sum_const_zero] at h1
  have h2 := (mul_eq_zero.mp h1.symm).resolve_right (hP.Y_pos one_pos one_pos).ne'
  linarith

/-- **At a closed node capital wears out (PROVED).** -/
theorem closed_wears (hx : ∑ j, V.x0 j = 1) (hv : VoteEq V plain z a) {n : Nd}
    (h0 : V.kap n = 0) :
    (∀ j, a j n ≤ (1 - V.P.δ) * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n) ∧
      z n 0 ≤ (1 - V.P.δ) * kN V plain z n := by
  have h1 := fun j => ((hv.best j).1 n).2 h0
  refine ⟨h1, ?_⟩
  rw [hv.clear n, ← owned_all hx hv n, mul_sum]
  exact sum_le_sum fun j _ => h1 j

end Goods

/-! ## What decides the split -/

section Split

variable [Fintype Nd] {V : VTree Nd I κ J} {ρ : Nd → ℝ → ℝ} {z : Plan Nd} {a : I → Nd → ℝ}

/-- A household that gets more income at one node, and no less at any other,
gains: it can keep its plan. -/
theorem gains_of_more (hσ : ∀ j, 1 < V.σ j) (hπ : ∀ j n, 0 < V.P.β j ^ V.tr.rank n * V.pr n)
    (hv : VoteEq V ρ z a) {j : I} {n n0 : Nd} {y' : I → Nd → ℝ}
    (hle : ∀ k, (nums V ρ z).2 j k ≤ y' j k) (hlt : (nums V ρ z).2 j n0 < y' j n0) :
    Gains V a j n (nums V ρ z).1 (nums V ρ z).2 y' := by
  obtain ⟨h1, h2⟩ := more_income (one_pos.trans (hσ j)) (hσ j).ne' (hπ j) (hv.best j).2.1 hle hlt
  exact ⟨a j, (hv.best j).1, fun _ _ => rfl, h1, h2⟩

/-- **When a decisive coalition would rather have another split, that split
is not in force (PROVED).** Members with less labour than claims want labour
to pay, the others want capital to pay. -/
theorem split_moves (hσ : ∀ j, 1 < V.σ j) (hπ : ∀ j n, 0 < V.P.β j ^ V.tr.rank n * V.pr n)
    (hv : VoteEq V ρ z a) {n : Nd} (hY : 0 < V.lam n * yN V ρ z n) {G : Finset I}
    (hG : VotingPower.Decisive ((V.rl n).weights (xN V ρ z a n)) (V.rl n).quota G) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (V.lo n) (V.hi n)) :
    ¬ ∀ i ∈ G, 0 < (τ - z n 2) * (V.lab i n - xN V ρ z a n i) := by
  classical
  intro hall
  refine hv.split_unbeaten n τ hτ ⟨G, hG, fun i hi => ?_⟩
  have h1 : ∀ k, ySplit V ρ z a n τ i k = (nums V ρ z).2 i k
      + if k = n then (V.lam n * yN V ρ z n) * ((τ - z n 2) * (V.lab i n - xN V ρ z a n i)) else 0 :=
    fun k => by unfold ySplit; congr 1; split_ifs <;> ring
  have h2 := mul_pos hY (hall i hi)
  refine gains_of_more hσ hπ hv (n0 := n) (fun k => ?_) ?_
  · rw [h1]; split_ifs
    · linarith
    · linarith
  · rw [h1, ite_eq_left rfl]; linarith

/-- **Owners with a majority put the levy on labour (PROVED).** -/
theorem split_low (hσ : ∀ j, 1 < V.σ j) (hπ : ∀ j n, 0 < V.P.β j ^ V.tr.rank n * V.pr n)
    (hv : VoteEq V ρ z a) {n : Nd} (hY : 0 < V.lam n * yN V ρ z n) {G : Finset I}
    (hG : VotingPower.Decisive ((V.rl n).weights (xN V ρ z a n)) (V.rl n).quota G)
    (hx : ∀ i ∈ G, V.lab i n < xN V ρ z a n i) : z n 2 = V.lo n := by
  have hm := hv.split_mem n
  by_contra hne
  have hlt : V.lo n < z n 2 := lt_of_le_of_ne hm.1 (Ne.symm hne)
  exact split_moves hσ hπ hv hY hG ⟨le_rfl, hm.1.trans hm.2⟩ fun i hi =>
    mul_pos_of_neg_of_neg (by linarith) (by linarith [hx i hi])

/-- **Workers with a majority put the levy on capital (PROVED).** -/
theorem split_high (hσ : ∀ j, 1 < V.σ j) (hπ : ∀ j n, 0 < V.P.β j ^ V.tr.rank n * V.pr n)
    (hv : VoteEq V ρ z a) {n : Nd} (hY : 0 < V.lam n * yN V ρ z n) {G : Finset I}
    (hG : VotingPower.Decisive ((V.rl n).weights (xN V ρ z a n)) (V.rl n).quota G)
    (hx : ∀ i ∈ G, xN V ρ z a n i < V.lab i n) : z n 2 = V.hi n := by
  have hm := hv.split_mem n
  by_contra hne
  have hlt : z n 2 < V.hi n := lt_of_le_of_ne hm.2 hne
  exact split_moves hσ hπ hv hY hG ⟨hm.1.trans hm.2, le_rfl⟩ fun i hi =>
    mul_pos (by linarith) (by linarith [hx i hi])

end Split

/-! ## The institution's tree -/

section Dues

variable (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)

/-- **What household `j` owes at a node**: the voted part of the levy falls on
claims, by shares of capital, and the rest on work, by shares of labour. -/
noncomputable def owes (n : Nd) (j : I) : ℝ :=
  xN V plain z a n j * (z n 2 * (V.lam n * yN V plain z n))
    + V.lab j n * ((1 - z n 2) * (V.lam n * yN V plain z n))

/-- Household `j`'s income at a node before the levy: its share of capital's
part of output, of the rent that is not invested and of the undepreciated
capital, and its wages net of the cost of its work. -/
noncomputable def gross (n : Nd) (j : I) : ℝ :=
  xN V plain z a n j * (V.prod.α * yN V plain z n + (rnN V plain z n - iN V plain z n)
      + (1 - V.P.δ) * kN V plain z n)
    + V.lab j n * (V.prod.ω * yN V plain z n)

variable {V z a}

/-- What a household has at a node is its gross income less what it owes. -/
theorem net_income {n : Nd} (hK : 0 < kN V plain z n) (j : I) :
    (nums V plain z).1 n * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
      + (nums V plain z).2 j n = gross V z a n j - owes V z a n j := by
  have e : ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
      = xN V plain z a n j * kN V plain z n := (div_mul_cancel₀ _ hK.ne').symm
  rw [e]
  show capI V plain z n / kN V plain z n * (xN V plain z a n j * kN V plain z n)
    + V.lab j n * wgN V plain z n = _
  have e2 : capI V plain z n / kN V plain z n * (xN V plain z a n j * kN V plain z n)
      = xN V plain z a n j * capI V plain z n := by field_simp
  rw [e2]
  unfold gross owes capI wgN
  ring

end Dues

section Inst

variable {St : Type*} (tr : CompleteLoopTree.Tree Nd) (hl : Nd → List St) (e : St → Disturbance)
  (x0 : InstitutionalState) (f : LevyRule St) (P : List St → St → ℝ)

/-- **The voting economy with the institution in it**, on a tree whose nodes
stand for histories of shocks. The levy rule sets how many units are raised
at a node, and a unit costs the share `u` of output. A repair that failed
closes financing. The households vote on who pays and on new capacity, above
the floor `cl`. -/
noncomputable def voteOn (D : VData I κ J) (u : ℝ) (cl : Nd → ℝ) : VTree Nd I κ J where
  toVData := D
  tr := tr
  lam := fun n => levyAt e x0 f (hl n) * u
  kap := fun n => switchAt e x0 f (hl n)
  pr := fun n => histProb P (hl n)
  cl := cl

variable {tr hl e x0 f P} {D : VData I κ J} {u : ℝ}

/-- **The economy's links at a node, with the votes.** -/
structure VoteAt [Fintype Nd] (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) :
    Prop where
  /-- Capital is owned: the claims brought in add up to it. -/
  owned : 0 < kN V plain z n ∧
    ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n
  /-- There is compute capacity. -/
  room : 0 < cap V z n
  /-- Contracts: what each household owes, adding up to the levy, out of its
  gross income. -/
  dues : (∀ j, 0 ≤ owes V z a n j) ∧ ∑ j, owes V z a n j = V.lam n * yN V plain z n ∧
    ∀ j, (nums V plain z).1 n * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
      + (nums V plain z).2 j n = gross V z a n j - owes V z a n j
  /-- What is left of capital's part and of wages is positive. -/
  covers : 0 < V.prod.α - z n 2 * V.lam n ∧ 0 < wgN V plain z n
  /-- Production: compute earns a rent exactly when capacity is short. -/
  compute : 0 ≤ rnN V plain z n ∧
    (0 < rnN V plain z n ↔ cap V z n < V.prod.D (kN V plain z n))
  /-- Income: claims earn capital income and the rent that is not invested. -/
  income : ∑ j, (nums V plain z).1 n * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
      = capI V plain z n
  /-- Saving: no debt, and consumption is positive. -/
  saving : ∀ j, 0 ≤ a j n ∧ 0 < cons V z a j n
  /-- Ownership passes on: capital carried out is the claims carried out. -/
  carried : z n 0 = ∑ j, a j n
  /-- Investment is paid from the rent and from the part of claims' earnings that may be added to it (`topUp`, zero unless an
  economy says otherwise). It builds the next nodes' capacity. -/
  capacity : 0 ≤ iN V plain z n ∧ iN V plain z n ≤ rnN V plain z n + topUpN V plain z n ∧
    ∀ k, V.tr.par k = some n → cap V z k = (1 - V.dc) * cap V z n + iN V plain z n / V.bc
  /-- Whatever is built, claims still get something out of output. -/
  pays : 0 < (V.prod.α - z n 2 * V.lam n) * yN V plain z n + (rnN V plain z n - iN V plain z n)
  /-- Governance: at this node no decisive coalition gains from another split
  or another investment share. -/
  votes : (∀ τ ∈ Set.Icc (V.lo n) (V.hi n), ¬ Moves V plain z a n (ySplit V plain z a n τ)) ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ Moves V plain z a n (yInv V plain z a n θ)
  /-- Settlement: goods balance, and no term is left over. What a household
  uses is its consumption and the cost of the hours it works. -/
  goods : ∑ j, eats V z a j n + z n 0 + iN V plain z n + V.lam n * yN V plain z n
      + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
    = yN V plain z n + (1 - V.P.δ) * kN V plain z n

/-- **What a failed repair leaves in the voting economy.** The institution is
outside its viable set, no household carries out more than the worn part of
what it brought in, and capital wears out. -/
def VoteClosed (x0 : InstitutionalState) (e : St → Disturbance) (f : LevyRule St)
    (hl : Nd → List St) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) : Prop :=
  ¬ InstitutionalViability (stateAt e x0 f (hl n)) ∧
  (∀ j, a j n ≤ (1 - V.P.δ) * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n) ∧
  z n 0 ≤ (1 - V.P.δ) * kN V plain z n

end Inst

/-! ## Facts of any vote equilibrium in the band -/

section Band

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
  (h : VHypT V lbar M ch ψ) {z : Plan Nd} {a : I → Nd → ℝ}
include h

/-- The capacity, the split and the share are in the box, whatever carried
capital does. -/
theorem in_box (hv : VoteEq V (hold ψ M) z a) : ∃ MM, z ∈ ZBox V MM ch := by
  have hS : ∀ n, 0 ≤ z n 0 := fun n => by
    rw [hv.clear n]; exact sum_nonneg fun j _ => ((hv.best j).1 n).1
  -- up the ranks: capacity below rank `r` is in its range, so at `r` too
  have key : ∀ r n, V.tr.rank n = r → z n 1 ∈ Set.Icc (V.cl n) ch := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro n hn
      classical
      set w : Plan Nd := fun m => if V.tr.rank m < r then z m else ![0, V.cl m, z m 2, z m 3] with hw
      set z' : Plan Nd := fun m => ![z m 0, w m 1, z m 2, z m 3] with hz'
      have hz'b : z' ∈ ZBox V (∑ m, z m 0) ch := fun m => by
        refine ⟨⟨hS m, single_le_sum (f := fun m => z m 0) (fun i _ => hS i) (mem_univ m)⟩, ?_,
          hv.split_mem m, hv.share_mem m⟩
        show w m 1 ∈ _
        by_cases hm : V.tr.rank m < r
        · rw [hw]; simp only [ite_eq_left hm]; exact ih _ hm m rfl
        · rw [hw]; simp only [ite_eq_right hm]
          exact ⟨le_rfl, h.cl_le m⟩
      have hk : ∀ m, kN V (hold ψ M) z' m = kN V (hold ψ M) z m := fun m => rfl
      have hc : cap V z' n = cap V z n := by
        unfold cap
        rcases hp : V.tr.par n with _ | m
        · rfl
        · have : V.tr.rank m < r := by have := V.tr.rank_par n m hp; omega
          show w m 1 = z m 1
          rw [hw]; simp only [ite_eq_left this]
      have ho : capOut V (hold ψ M) z' n = capOut V (hold ψ M) z n := by
        unfold capOut iN spN topN topUpN yN rnN baseN
        rw [hc, hk]
        rfl
      rw [hv.build n, ← ho]
      exact capOut_mem h hz'b n
  exact ⟨∑ m, z m 0, fun n => ⟨⟨hS n, single_le_sum (f := fun m => z m 0) (fun i _ => hS i)
    (mem_univ n)⟩, key _ n rfl, hv.split_mem n, hv.share_mem n⟩⟩

end Band

/-! ## The chain -/

section Chain

variable [Fintype Nd] {St : Type*} {tr : CompleteLoopTree.Tree Nd} {hl : Nd → List St}
  {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ}
  {D : VData I κ J} {u : ℝ} {cl : Nd → ℝ} {lbar M ch : ℝ} {ψ : Nd → ℝ}

/-- **The economy's links hold at every node (PARTIAL: the band is assumed).**
This does not use the institution. -/
theorem vote_at {V : VTree Nd I κ J} (h : VHypT V lbar M ch ψ) {z : Plan Nd} {a : I → Nd → ℝ}
    (hv : VoteEq V plain z a) (hr : ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) (n : Nd) :
    VoteAt V z a n := by
  obtain ⟨MM, hz⟩ := in_box h ((voteEq_hold_iff hr).1.mpr hv)
  have ek := kN_plain (V := V) hr
  have es := spN_plain (V := V) hr
  have hK : 0 < kN V plain z n := by rw [← ek]; exact kN_pos h z n
  have hC := cap_pos h hz n
  have hin := owned_all h.x0_sum hv n
  have hY : 0 < yN V plain z n := h.mreg.Y_pos hC hK
  obtain ⟨-, -, hα, hω⟩ := split_pos h hz n
  have hsp := spN_bounds h hz n (hz n).2.2.2
  rw [es] at hsp
  have hrn : rnN V (hold ψ M) z n = rnN V plain z n := by unfold rnN; rw [ek]
  have hro : topUpN V (hold ψ M) z n = topUpN V plain z n := by unfold topUpN yN; rw [ek]
  rw [hrn, hro] at hsp
  have hx : ∑ j, xN V plain z a n j = 1 := by
    unfold xN; rw [← sum_div, hin, div_self hK.ne']
  have hx0 : ∀ j, 0 ≤ xN V plain z a n j := fun j => by
    refine div_nonneg ?_ hK.le
    show 0 ≤ (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => a j m)
    rcases V.tr.par n with _ | m
    · exact mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
    · exact ((hv.best j).1 m).1
  have hL : 0 ≤ V.lam n * yN V plain z n := mul_nonneg (h.lam_nonneg n) hY.le
  have hτ := hv.split_mem n
  refine ⟨⟨hK, hin⟩, hC, ⟨fun j => ?_, ?_, fun j => net_income hK j⟩, ⟨hα, mul_pos hω hY⟩,
    ⟨h.mreg.rn_nonneg hC hK, h.mreg.rn_pos_iff hC hK⟩, ?_,
    fun j => ⟨((hv.best j).1 n).1, (hv.best j).2.1 n⟩, hv.clear n,
    ⟨hsp.1, hsp.2.1, fun k hk => ?_⟩, ?_, ⟨hv.split_unbeaten n, hv.invest_unbeaten n⟩,
    goods_vote h.x0_sum h.ℓ_sum h.mreg h.work_sum hv n hK hC⟩
  · exact add_nonneg (mul_nonneg (hx0 j) (mul_nonneg ((h.tlo_nonneg.trans (V.keep.lo_ge n)).trans hτ.1) hL))
      (mul_nonneg (lab_nonneg h j n)
        (mul_nonneg (sub_nonneg.mpr ((hτ.2.trans (V.keep.hi_le n)).trans h.thi_le_one)) hL))
  · unfold owes
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, hx, V.keep.lab_sum h.ℓ_sum n]; ring
  · rw [← mul_sum, hin]
    exact div_mul_cancel₀ _ hK.ne'
  · have e1 : cap V z k = z n 1 := by unfold cap; rw [hk]
    rw [e1, hv.build n]
    unfold capOut
    exact ite_eq_left ⟨k, hk⟩
  · have h1 := pay_pos h hz n (hz n).2.2.2
    rw [es, hrn, show yN V (hold ψ M) z n = yN V plain z n by unfold yN; rw [ek]] at h1
    exact h1

/-- **The milestone chain at every node, with the votes in it (PARTIAL).**
Take any vote equilibrium on a finite tree of shocks whose capital stays in
the band. At every node the economy's links hold: ownership, what each
household owes in the voted split, compute's rent, income, saving, investment
paid from the rent and building capacity, both ballots unbeaten, and goods
that balance. The shock, the levy and the repair link every node to its
parent. The institution's links hold exactly where financing is open. Where
it is closed, claims fall and capital wears out. What keeps this partial is
the band, which is assumed here. -/
theorem vote_chain (hf : Follows tr hl P) (hx0 : InstitutionalViability x0)
    (h : VHypT (voteOn tr hl e x0 f P D u cl) lbar M ch ψ) {z : Plan Nd} {a : I → Nd → ℝ}
    (hv : VoteEq (voteOn tr hl e x0 f P D u cl) plain z a)
    (hr : ∀ n, Inner (voteOn tr hl e x0 f P D u cl) n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) (n : Nd) :
    VoteAt (voteOn tr hl e x0 f P D u cl) z a n ∧ EventOn tr hl e x0 f P n ∧
      (FinancingOpen (stateAt e x0 f (hl n)) ↔ InstAt x0 (stateAt e x0 f (hl n))) ∧
      (¬ FinancingOpen (stateAt e x0 f (hl n)) →
        VoteClosed x0 e f hl (voteOn tr hl e x0 f P D u cl) z a n) := by
  refine ⟨vote_at h hv hr n, event_on hf hx0 n, (instAt_iff hx0 _).symm, fun hn => ?_⟩
  have h0 : (voteOn tr hl e x0 f P D u cl).kap n = 0 := ite_eq_right hn
  exact ⟨fun hv => hn ((viable_iff_open hx0 _).1 hv), closed_wears h.x0_sum hv h0⟩

end Chain

/-! ## Floors on capacity from technology -/

section Floor

/-- **A floor that is a small share of demand can always be kept (PROVED).**
Technology gives one share `q` of the demand for compute. At any level `K1`
of capital, the rent pays for the upkeep of any floor up to that share of the
demand at `K1`, at any capacity from the floor on and any capital from `K1`
on. The share depends on no level of capital and on no tree. -/
theorem floor_share {m : Mkt} (H : MktReg m) {dc bc : ℝ} (hd0 : 0 ≤ dc) (hd : dc < 1)
    (hb : 0 < bc) : ∃ q, 0 < q ∧ q ≤ 1 ∧ ∀ K1, 0 < K1 → ∀ c, 0 < c → c ≤ q * m.D K1 →
      c ≤ m.D K1 ∧ ∀ C K, c ≤ C → K1 ≤ K → bc * (c - (1 - dc) * C) ≤ m.rn C K := by
  have hd' : 0 < 1 - dc := by linarith
  have hA : 0 < m.uc / (1 - dc) + bc * dc :=
    add_pos_of_pos_of_nonneg (div_pos H.uc_pos hd') (mul_nonneg hb.le hd0)
  have hg0 : 0 < m.g := H.γ_pos.trans_le H.γ_le_g
  have hg1 : 0 < 1 - m.g := by linarith [H.g_lt_one]
  have hx : 0 < m.uc / (m.uc / (1 - dc) + bc * dc) := div_pos H.uc_pos hA
  set q := min (1 - dc) ((m.uc / (m.uc / (1 - dc) + bc * dc)) ^ (1 / (1 - m.g))) with hq
  have hq0 : 0 < q := lt_min hd' (Real.rpow_pos_of_pos hx _)
  refine ⟨q, hq0, (min_le_left _ _).trans (by linarith), fun K1 hK1 c hc hc0 => ?_⟩
  have hD := H.D_pos hK1
  have h1 : c ≤ (1 - dc) * m.D K1 :=
    hc0.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hD.le)
  have h2 : (m.uc / (1 - dc) + bc * dc) * c ≤ m.γ * (m.bs K1 * c ^ m.g) := by
    have hDg : m.D K1 ^ (1 - m.g) * m.uc = m.γ * m.bs K1 := by
      have h5 : m.D K1 ^ (1 - m.g) * m.D K1 ^ (m.g - 1) = 1 := by
        rw [← Real.rpow_add hD, show 1 - m.g + (m.g - 1) = 0 by ring, Real.rpow_zero]
      rw [← H.at_demand hK1]
      linear_combination (m.γ * m.bs K1) * h5
    have h3 : c ^ (1 - m.g) * (m.uc / (1 - dc) + bc * dc) ≤ m.γ * m.bs K1 := by
      have h6 : c ^ (1 - m.g) ≤ q ^ (1 - m.g) * m.D K1 ^ (1 - m.g) := by
        rw [← Real.mul_rpow hq0.le hD.le]
        exact Real.rpow_le_rpow hc.le hc0 hg1.le
      have h7 : q ^ (1 - m.g) ≤ m.uc / (m.uc / (1 - dc) + bc * dc) := by
        refine (Real.rpow_le_rpow hq0.le (min_le_right _ _) hg1.le).trans ?_
        rw [← Real.rpow_mul hx.le, one_div_mul_cancel hg1.ne', Real.rpow_one]
      rw [le_div_iff₀ hA] at h7
      have h8 := Real.rpow_pos_of_pos hD (1 - m.g)
      calc _ ≤ q ^ (1 - m.g) * m.D K1 ^ (1 - m.g) * (m.uc / (1 - dc) + bc * dc) :=
            mul_le_mul_of_nonneg_right h6 hA.le
        _ = m.D K1 ^ (1 - m.g) * (q ^ (1 - m.g) * (m.uc / (1 - dc) + bc * dc)) := by ring
        _ ≤ m.D K1 ^ (1 - m.g) * m.uc := mul_le_mul_of_nonneg_left h7 h8.le
        _ = _ := hDg
    have h4 : c = c ^ (1 - m.g) * c ^ m.g := by
      rw [← Real.rpow_add hc, sub_add_cancel, Real.rpow_one]
    calc (m.uc / (1 - dc) + bc * dc) * c
        = c ^ (1 - m.g) * (m.uc / (1 - dc) + bc * dc) * c ^ m.g := by
          conv_lhs => rw [h4]
          ring
      _ ≤ m.γ * m.bs K1 * c ^ m.g := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hc.le _)
      _ = _ := by ring
  refine ⟨h1.trans (by nlinarith), fun C K hC hK => ?_⟩
  have hC0 := hc.trans_le hC
  have hK0 := hK1.trans_le hK
  rcases le_total (c - (1 - dc) * C) 0 with hs | hs
  · exact (mul_nonpos_of_nonneg_of_nonpos hb.le hs).trans (H.rn_nonneg hC0 hK0)
  · have hCle : C ≤ c / (1 - dc) := by rw [le_div_iff₀ hd']; linarith
    have hdem : C ≤ m.D K :=
      hCle.trans (((div_le_iff₀ hd').mpr (by linarith)).trans (H.D_mono hK1 hK))
    rw [H.rn_eq hC0 hK0, H.Y_binding hC0 hK0 hdem, min_eq_right hdem]
    have h5 : m.bs K1 * c ^ m.g ≤ m.bs K * C ^ m.g :=
      mul_le_mul (H.bs_mono hK1 hK) (Real.rpow_le_rpow hc.le hC hg0.le)
        (Real.rpow_nonneg hc.le _) (H.bs_pos hK0).le
    have h6 := mul_le_mul_of_nonneg_left h5 H.γ_pos.le
    have h7 := mul_le_mul_of_nonneg_left hCle H.uc_pos.le
    have h8 : m.uc * (c / (1 - dc)) = m.uc / (1 - dc) * c := by ring
    have h9 : bc * (c - (1 - dc) * C) ≤ bc * dc * c := by
      have := mul_le_mul_of_nonneg_left hC hd'.le
      have := mul_le_mul_of_nonneg_left (show c - (1 - dc) * C ≤ dc * c by linarith) hb.le
      linarith
    linarith

/-- **Small floors can always be kept (PROVED).** When capital stays above
`K1`, technology gives a level `c0 > 0` such that for any floor `c` up to
`c0` the rent pays for the upkeep of the floor. -/
theorem small_floor {m : Mkt} (H : MktReg m) {dc bc K1 : ℝ} (hd0 : 0 ≤ dc) (hd : dc < 1)
    (hb : 0 < bc) (hK1 : 0 < K1) : ∃ c0, 0 < c0 ∧ ∀ c, 0 < c → c ≤ c0 → c ≤ m.D K1 ∧
      ∀ C K, c ≤ C → K1 ≤ K → bc * (c - (1 - dc) * C) ≤ m.rn C K := by
  obtain ⟨q, h0, -, h⟩ := floor_share H hd0 hd hb
  exact ⟨q * m.D K1, mul_pos h0 (H.D_pos hK1), h K1 hK1⟩

end Floor

end CompleteLoopVoteTreeChain

#print axioms CompleteLoopVoteTreeChain.owned_all
#print axioms CompleteLoopVoteTreeChain.goods_cons
#print axioms CompleteLoopVoteTreeChain.goods_vote
#print axioms CompleteLoopVoteTreeChain.lost_share_NEGATIVE
#print axioms CompleteLoopVoteTreeChain.fixed_hours_shares
#print axioms CompleteLoopVoteTreeChain.closed_wears
#print axioms CompleteLoopVoteTreeChain.gains_of_more
#print axioms CompleteLoopVoteTreeChain.split_moves
#print axioms CompleteLoopVoteTreeChain.split_low
#print axioms CompleteLoopVoteTreeChain.split_high
#print axioms CompleteLoopVoteTreeChain.net_income
#print axioms CompleteLoopVoteTreeChain.in_box
#print axioms CompleteLoopVoteTreeChain.vote_at
#print axioms CompleteLoopVoteTreeChain.vote_chain
#print axioms CompleteLoopVoteTreeChain.floor_share
#print axioms CompleteLoopVoteTreeChain.small_floor
