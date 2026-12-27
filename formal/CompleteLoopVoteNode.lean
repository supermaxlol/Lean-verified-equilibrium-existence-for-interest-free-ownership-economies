/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTight

/-!
# The voted accounts at a node, on any tree

`CompleteLoopVoteTight` accounts for every unit of output in the voting economy
on finite trees. A vote equilibrium is defined there with sums over the whole
tree. But the accounts at one node do not need such sums. This file proves them
from what they do need, so that they hold on a tree with no last date too.

## What is asked

`Kept` is the condition on the plans. Every household keeps its limits and
consumes a positive amount. Claims carried out add up to capital carried out.
Capacity is what investment builds. The split and the investment share are on
the ballot. No plan has to be best and no ballot has to be unbeaten.

## Results

- `node_links` (**PROVED**): ownership, dues, compute's rent, income, saving,
  capacity and settlement at every node of any tree. Capital and capacity above
  zero are asked, and a floor of capacity that the rent can keep.
- `band_links` (**PROVED**): a band for capital gives those three.
- `voteAt_iff` (**PROVED**): on a finite tree these links and the two unbeaten
  ballots are exactly `VoteAt`.
- `node_chain` (**PROVED**): with the institution, the milestone chain less the
  ballots, and settlement with every use of the levy named.
- `infinite_accounts` (**PROVED**): the tight levy with no last date. The stock
  never exceeds one administration. No date is the last, so nothing is left in
  the institution or in capacity at an end.
- `infinite_hours` (**PROVED**): the same with chosen hours.

## Witness and NEGATIVE

- `wear_kept`, `wear_witness`: plans on the infinite tree that keep the accounts,
  at yearly numbers. In the second a cut closes financing.
- `unowned_NEGATIVE`: drop the condition that claims add up, and goods do not
  balance wherever it fails. `goods_gap` gives the exact amount.

## Remaining gaps

- **This is not an equilibrium with no last date.** That needs plans that are
  best and ballots that are unbeaten. They are not proved here. The witness has
  neither.
- **A surge in costs is left out**, as in `CompleteLoopRepairLedger`.
- The levy's size is a rule, not a vote.
-/

namespace CompleteLoopVoteNode

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeRange CompleteLoopVoteTight CrraGeneralSigma

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## What is asked of the plans -/

/-- **Plans that keep the accounts.** Every household keeps its limits and
consumes a positive amount, the claims carried out are the capital carried out,
capacity is what the investment builds, and the split and the share are on the
ballot. Nothing is said about whether a plan is best or how a vote goes. -/
structure Kept (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) : Prop where
  limits : ∀ j, Limits (frame V fun j => crraUtility (V.σ j)) j (a j)
  pos : ∀ j n, 0 < cons V z a j n
  clear : ∀ n, z n 0 = ∑ j, a j n
  build : ∀ n, z n 1 = capOut V plain z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (V.lo n) (V.hi n)
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1

/-- **The links at a node that need no ballot.** They are those of
`CompleteLoopVoteTreeChain.VoteAt`, with the votes left out. The tree may have
no last date. -/
structure NodeLinks (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) : Prop where
  /-- Capital is owned. -/
  owned : 0 < kN V plain z n ∧
    ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n
  /-- There is compute capacity. -/
  room : 0 < cap V z n
  /-- What each household owes, adding up to the levy, out of its gross income. -/
  dues : (∀ j, 0 ≤ owes V z a n j) ∧ ∑ j, owes V z a n j = V.lam n * yN V plain z n ∧
    ∀ j, (nums V plain z).1 n * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
      + (nums V plain z).2 j n = gross V z a n j - owes V z a n j
  /-- What is left of capital's part and of wages is positive. -/
  covers : 0 < V.prod.α - z n 2 * V.lam n ∧ 0 < wgN V plain z n
  /-- Compute earns a rent exactly when capacity is short. -/
  compute : 0 ≤ rnN V plain z n ∧
    (0 < rnN V plain z n ↔ cap V z n < V.prod.D (kN V plain z n))
  /-- Claims earn capital income and the rent that is not invested. -/
  income : ∑ j, (nums V plain z).1 n * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
      = capI V plain z n
  /-- No debt, and consumption is positive. -/
  saving : ∀ j, 0 ≤ a j n ∧ 0 < cons V z a j n
  /-- Capital carried out is the claims carried out. -/
  carried : z n 0 = ∑ j, a j n
  /-- Investment is paid from the rent and from the part of claims' earnings that may be added to it (`topUp`, zero unless an
  economy says otherwise). It builds the next nodes' capacity. -/
  capacity : 0 ≤ iN V plain z n ∧ iN V plain z n ≤ rnN V plain z n + topUpN V plain z n ∧
    ∀ k, V.tr.par k = some n → cap V z k = (1 - V.dc) * cap V z n + iN V plain z n / V.bc
  /-- Whatever is built, claims still get something out of output. -/
  pays : 0 < (V.prod.α - z n 2 * V.lam n) * yN V plain z n + (rnN V plain z n - iN V plain z n)
  /-- Goods balance, and no term is left over. -/
  goods : ∑ j, eats V z a j n + z n 0 + iN V plain z n + V.lam n * yN V plain z n
      + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
    = yN V plain z n + (1 - V.P.δ) * kN V plain z n

section Links

variable {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ}

/-- A vote equilibrium on a finite tree keeps the accounts. -/
theorem kept_of_vote [Fintype Nd] (hv : VoteEq V plain z a) : Kept V z a :=
  ⟨fun j => (hv.best j).1, fun j => (hv.best j).2.1, hv.clear, hv.build, hv.split_mem, hv.share_mem⟩

/-- **On a finite tree these are the links of the voted chain, less the votes
(PROVED).** -/
theorem voteAt_iff [Fintype Nd] {n : Nd} : VoteAt V z a n ↔ NodeLinks V z a n ∧
    (∀ τ ∈ Set.Icc (V.lo n) (V.hi n), ¬ Moves V plain z a n (ySplit V plain z a n τ)) ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ Moves V plain z a n (yInv V plain z a n θ) :=
  ⟨fun h => ⟨⟨h.owned, h.room, h.dues, h.covers, h.compute, h.income, h.saving, h.carried,
    h.capacity, h.pays, h.goods⟩, h.votes⟩,
   fun ⟨h, h'⟩ => ⟨h.owned, h.room, h.dues, h.covers, h.compute, h.income, h.saving, h.carried,
    h.capacity, h.pays, h', h.goods⟩⟩

/-- Claims brought into a node add up to its capital. -/
theorem owned_sum (hx : ∑ j, V.x0 j = 1) (hc : ∀ n, z n 0 = ∑ j, a j n) (n : Nd) :
    ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n := by
  show ∑ j, (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => a j m) = match V.tr.par n with
      | none => V.P.K0
      | some m => plain m (z m 0)
  rcases V.tr.par n with _ | m
  · show ∑ j, V.x0 j * V.P.K0 = V.P.K0
    rw [← sum_mul, hx, one_mul]
  · exact (hc m).symm

/-- **Goods at a node, and the only thing that can go wrong with them
(PROVED).** Uses less sources are the capital carried out less the claims
carried out. -/
theorem goods_gap {lbar : ℝ} (b : VoteBase V.toVData lbar) {n : Nd}
    (ho : ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n)
    (hK : 0 < kN V plain z n) (hC : 0 < cap V z n) :
    ∑ j, eats V z a j n + z n 0 + iN V plain z n + V.lam n * yN V plain z n
        + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
      = yN V plain z n + (1 - V.P.δ) * kN V plain z n + (z n 0 - ∑ j, a j n) := by
  have h1 : ∑ j, cons V z a j n = capI V plain z n + wgN V plain z n - ∑ j, a j n := by
    show ∑ j, (capI V plain z n / kN V plain z n
      * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n + V.lab j n * wgN V plain z n - a j n) = _
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ho, ← sum_mul, V.keep.lab_sum b.ℓ_sum n, one_mul,
      div_mul_cancel₀ _ hK.ne']
  have h2 : rnN V plain z n = V.prod.γ * yN V plain z n
      - V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n) := b.mreg.rn_eq hC hK
  have h3 : ∑ j, V.work j (cap V z n) (kN V plain z n)
      = (1 - V.prod.α - V.prod.γ - V.prod.ω) * yN V plain z n := b.work_sum _ _ hC hK
  unfold eats
  rw [sum_add_distrib, h3, h1]
  unfold capI wgN
  rw [h2]
  ring

/-- **NEGATIVE: capital that nobody owns breaks settlement.** Drop the condition
that claims add up. Wherever the capital carried out is not the claims carried
out, goods do not balance. -/
theorem unowned_NEGATIVE {lbar : ℝ} (b : VoteBase V.toVData lbar) {n : Nd}
    (ho : ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n)
    (hK : 0 < kN V plain z n) (hC : 0 < cap V z n) (hne : z n 0 ≠ ∑ j, a j n) :
    ∑ j, eats V z a j n + z n 0 + iN V plain z n + V.lam n * yN V plain z n
        + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
      ≠ yN V plain z n + (1 - V.P.δ) * kN V plain z n := by
  rw [goods_gap b ho hK hC]
  intro h
  exact hne (by linarith)

/-- What may be added to the rent is never below zero, and leaves claims something at every split on the ballot. -/
theorem topUp_mem {lbar : ℝ} (b : VoteBase V.toVData lbar) {n : Nd} (hl : V.lam n ≤ lbar) (hl0 : 0 ≤ V.lam n)
    (hτ : z n 2 ≤ V.thi) (hY : 0 < yN V plain z n) :
    0 ≤ topUpN V plain z n ∧ topUpN V plain z n < (V.prod.α - z n 2 * V.lam n) * yN V plain z n := by
  have h1 := mul_le_mul_of_nonneg_left hl (b.tlo_nonneg.trans b.tlo_le)
  have h2 := mul_le_mul_of_nonneg_right hτ hl0
  have h3 : 0 < V.prod.α - V.thi * V.lam n := by linarith [b.cap_ok]
  have h5 : max 0 (V.prod.α - V.lam n) ≤ V.prod.α - V.thi * V.lam n :=
    max_le h3.le (by linarith [mul_le_mul_of_nonneg_right b.thi_le_one hl0])
  have h6 := mul_le_mul_of_nonneg_left h5 V.topUp_ok.1
  refine ⟨mul_nonneg V.topUp_ok.1 (mul_nonneg (le_max_left _ _) hY.le), ?_⟩
  unfold topUpN
  rw [← mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ hY
  have h4 := mul_lt_mul_of_pos_right V.topUp_ok.2 h3
  linarith

/-- What claims keep of output, whatever is built and whatever the split. -/
theorem NodeLinks.keeps {lbar : ℝ} (b : VoteBase V.toVData lbar) {n : Nd} (hl : V.lam n ≤ lbar) (hl0 : 0 ≤ V.lam n)
    (hτ : z n 2 ≤ V.thi) (hY : 0 ≤ yN V plain z n) (h : NodeLinks V z a n) :
    (1 - V.topUp) * (V.prod.α - V.thi * lbar) * yN V plain z n
      ≤ (V.prod.α - z n 2 * V.lam n) * yN V plain z n + (rnN V plain z n - iN V plain z n) := by
  have h1 := mul_le_mul_of_nonneg_left hl (b.tlo_nonneg.trans b.tlo_le)
  have h2 := mul_le_mul_of_nonneg_right hτ hl0
  have h3 := mul_le_mul_of_nonneg_left (show V.prod.α - V.thi * lbar ≤ V.prod.α - V.thi * V.lam n by linarith)
    (sub_nonneg.2 V.topUp_ok.2.le)
  have h6 : max 0 (V.prod.α - V.lam n) ≤ V.prod.α - V.thi * V.lam n :=
    max_le (by linarith [b.cap_ok]) (by linarith [mul_le_mul_of_nonneg_right b.thi_le_one hl0])
  have h7 := mul_le_mul_of_nonneg_left h6 V.topUp_ok.1
  have h4 := mul_le_mul_of_nonneg_right (show (1 - V.topUp) * (V.prod.α - V.thi * lbar)
      ≤ V.prod.α - z n 2 * V.lam n - V.topUp * max 0 (V.prod.α - V.lam n) by linarith) hY
  have h5 := h.capacity.2.1
  unfold topUpN at h5
  linarith

/-- **The links at every node of any tree (PROVED).** Take the conditions on
technology and households, levies up to `lbar`, plans that keep the accounts,
capital and capacity above zero, and at each node with a next date a floor of
capacity that the rent can keep. The tree may have no last date. -/
theorem node_links {lbar : ℝ} (b : VoteBase V.toVData lbar) (hl0 : ∀ n, 0 ≤ V.lam n)
    (hl : ∀ n, V.lam n ≤ lbar) (h : Kept V z a) (hK : ∀ n, 0 < kN V plain z n)
    (hC : ∀ n, 0 < cap V z n)
    (hf : ∀ n, CompleteLoopVoteTree.Inner V n → baseN V z n ≤ topN V plain z n) (n : Nd) :
    NodeLinks V z a n := by
  have ho := owned_sum b.x0_sum h.clear n
  have hY : 0 < yN V plain z n := b.mreg.Y_pos (hC n) (hK n)
  have hτ := h.split_mem n
  have hθ := h.share_mem n
  have hthi : 0 ≤ V.thi := b.tlo_nonneg.trans b.tlo_le
  have h1 : z n 2 * V.lam n ≤ V.thi * lbar := mul_le_mul (V.wide hτ).2 (hl n) (hl0 n) hthi
  have h2 : (1 - z n 2) * V.lam n ≤ (1 - V.tlo) * lbar :=
    mul_le_mul (by linarith [(V.wide hτ).1]) (hl n) (hl0 n) (by linarith [b.tlo_le, b.thi_le_one])
  have hrn : 0 ≤ rnN V plain z n := b.mreg.rn_nonneg (hC n) (hK n)
  have hb0 : 0 ≤ baseN V z n := mul_nonneg b.bc_pos.le (le_max_left _ _)
  obtain ⟨hu0, hu1⟩ := topUp_mem b (hl n) (hl0 n) (V.wide hτ).2 hY
  have hi : 0 ≤ iN V plain z n ∧ iN V plain z n ≤ rnN V plain z n + topUpN V plain z n := by
    by_cases hn : CompleteLoopVoteTree.Inner V n
    · have e : iN V plain z n = baseN V z n + z n 3 * (topN V plain z n - baseN V z n) :=
        ite_eq_left hn
      have h3 := hf n hn
      have h4 : topN V plain z n ≤ rnN V plain z n + topUpN V plain z n := min_le_left _ _
      have h5 := mul_nonneg hθ.1 (sub_nonneg.2 h3)
      have h6 := mul_le_mul_of_nonneg_right hθ.2 (sub_nonneg.2 h3)
      rw [e]; constructor <;> linarith
    · have e : iN V plain z n = 0 := ite_eq_right hn
      rw [e]; exact ⟨le_rfl, add_nonneg hrn hu0⟩
  have hx : ∑ j, xN V plain z a n j = 1 := by
    unfold xN; rw [← sum_div, ho, div_self (hK n).ne']
  have hx0 : ∀ j, 0 ≤ xN V plain z a n j := fun j => by
    refine div_nonneg ?_ (hK n).le
    show 0 ≤ (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => a j m)
    rcases V.tr.par n with _ | m
    · exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
    · exact (h.limits j m).1
  have hL : 0 ≤ V.lam n * yN V plain z n := mul_nonneg (hl0 n) hY.le
  refine ⟨⟨hK n, ho⟩, hC n, ⟨fun j => ?_, ?_, fun j => net_income (hK n) j⟩,
    ⟨by linarith [b.cap_ok], mul_pos (by linarith [b.wage_ok]) hY⟩,
    ⟨hrn, b.mreg.rn_pos_iff (hC n) (hK n)⟩, ?_, fun j => ⟨(h.limits j n).1, h.pos j n⟩,
    h.clear n, ⟨hi.1, hi.2, fun k hk => ?_⟩, by linarith, ?_⟩
  · exact add_nonneg (mul_nonneg (hx0 j) (mul_nonneg (b.tlo_nonneg.trans (V.wide hτ).1) hL))
      (mul_nonneg ((mul_nonneg V.keep.lq_pos.le (b.ℓ_nonneg j)).trans (V.keep.lab_low j n))
        (mul_nonneg (sub_nonneg.2 ((V.wide hτ).2.trans b.thi_le_one)) hL))
  · unfold owes
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, hx, V.keep.lab_sum b.ℓ_sum n]; ring
  · rw [← mul_sum, ho]
    exact div_mul_cancel₀ _ (hK n).ne'
  · have e1 : cap V z k = z n 1 := by unfold cap; rw [hk]
    rw [e1, h.build n]
    exact ite_eq_left ⟨k, hk⟩
  · rw [goods_gap b ho (hK n) (hC n), h.clear n, sub_self, add_zero]

/-- **A band for capital gives the rest (PROVED).** With the standing conditions
of the voted tree and capital in the band wherever a date follows, capital and
capacity are positive and the rent keeps the floor, on a tree of any length. -/
theorem band_links {lbar M ch MM : ℝ} {ψ : Nd → ℝ} (h : VHypT V lbar M ch ψ) (hk : Kept V z a)
    (hr : ∀ n, CompleteLoopVoteTree.Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M)
    (hM : ∀ n, z n 0 ≤ MM) :
    (∀ n, 0 < kN V plain z n) ∧ (∀ n, 0 < cap V z n) ∧
      ∀ n, CompleteLoopVoteTree.Inner V n → baseN V z n ≤ topN V plain z n := by
  have hS : ∀ n, 0 ≤ z n 0 := fun n => by
    rw [hk.clear n]; exact sum_nonneg fun j _ => (hk.limits j n).1
  have ei : iN V (hold ψ M) z = iN V plain z := by funext n; unfold iN; rw [spN_plain hr]
  have key : ∀ r n, V.tr.rank n = r → z n 1 ∈ Set.Icc (V.cl n) ch := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro n hn
      classical
      set w : Plan Nd := fun m => if V.tr.rank m < r then z m else ![0, V.cl m, z m 2, z m 3] with hw
      set z' : Plan Nd := fun m => ![z m 0, w m 1, z m 2, z m 3] with hz'
      have hz'b : z' ∈ ZBox V MM ch := fun m => by
        refine ⟨⟨hS m, hM m⟩, ?_, hk.split_mem m, hk.share_mem m⟩
        show w m 1 ∈ _
        by_cases hm : V.tr.rank m < r
        · rw [hw]; simp only [ite_eq_left hm]; exact ih _ hm m rfl
        · rw [hw]; simp only [ite_eq_right hm]
          exact ⟨le_rfl, h.cl_le m⟩
      have hkn : ∀ m, kN V (hold ψ M) z' m = kN V (hold ψ M) z m := fun m => rfl
      have hc : cap V z' n = cap V z n := by
        unfold cap
        rcases hp : V.tr.par n with _ | m
        · rfl
        · have : V.tr.rank m < r := by have := V.tr.rank_par n m hp; omega
          show w m 1 = z m 1
          rw [hw]; simp only [ite_eq_left this]
      have ho : capOut V (hold ψ M) z' n = capOut V (hold ψ M) z n := by
        unfold capOut iN spN topN topUpN yN rnN baseN
        rw [hc, hkn]
        rfl
      have ho' : capOut V (hold ψ M) z n = capOut V plain z n := by unfold capOut; rw [ei]
      rw [hk.build n, ← ho', ← ho]
      exact capOut_mem h hz'b n
  have hz : z ∈ ZBox V MM ch := fun n => ⟨⟨hS n, hM n⟩, key _ n rfl, hk.split_mem n, hk.share_mem n⟩
  refine ⟨fun n => ?_, cap_pos h hz, fun n hn => ?_⟩
  · rw [← kN_plain hr]; exact kN_pos h z n
  · rw [← topN_plain hr hn]; exact base_le_top h hz n

end Links

/-! ## The chain and the settlement, whichever date comes next -/

section Inst

variable {St : Type*} {tr : CompleteLoopTree.Tree Nd} {hl : Nd → List St} {e : St → Disturbance}
  {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ} {D : VData I κ J} {u : ℝ}
  {cl : Nd → ℝ} {z : Plan Nd} {a : I → Nd → ℝ}

/-- **The chain at a node with the ballots left out.** -/
def NodeChain (tr : CompleteLoopTree.Tree Nd) (hl : Nd → List St) (e : St → Disturbance)
    (x0 : InstitutionalState) (f : LevyRule St) (P : List St → St → ℝ) (V : VTree Nd I κ J)
    (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) : Prop :=
  NodeLinks V z a n ∧ EventOn tr hl e x0 f P n ∧
    (FinancingOpen (stateAt e x0 f (hl n)) ↔ InstAt x0 (stateAt e x0 f (hl n))) ∧
    (¬ FinancingOpen (stateAt e x0 f (hl n)) → VoteClosed x0 e f hl V z a n)

/-- **From the links to the chain and the split settlement (PROVED)**, on any
tree whose nodes stand for histories of shocks. -/
theorem node_chain (hf : Follows tr hl P) (hx0 : InstitutionalViability x0)
    (h : Kept (voteOn tr hl e x0 f P D u cl) z a)
    (hn : ∀ n, NodeLinks (voteOn tr hl e x0 f P D u cl) z a n) :
    (∀ n, NodeChain tr hl e x0 f P (voteOn tr hl e x0 f P D u cl) z a n) ∧
      ∀ m n, tr.par n = some m →
        VoteSplit hl e x0 f u (voteOn tr hl e x0 f P D u cl) z a m n := by
  refine ⟨fun n => ⟨hn n, event_on hf hx0 n, (instAt_iff hx0 _).symm, fun hc => ?_⟩,
    fun m n hp => ?_⟩
  · have h0 : (voteOn tr hl e x0 f P D u cl).kap n = 0 := ite_eq_right hc
    have h1 := fun j => (h.limits j n).2 h0
    refine ⟨fun hv => hc ((viable_iff_open hx0 _).1 hv), h1, ?_⟩
    rw [h.clear n, ← (hn n).owned.2, mul_sum]
    exact sum_le_sum fun j _ => h1 j
  · obtain ⟨s, hs, h1⟩ := levy_split (e := e) (x0 := x0) (f := f) hf
      (u * yN (voteOn tr hl e x0 f P D u cl) plain z m) hp
    have h2 := (hn m).goods
    have h3 : (voteOn tr hl e x0 f P D u cl).lam m = levyAt e x0 f (hl m) * u := rfl
    rw [h3, mul_assoc] at h2
    exact ⟨s, hs, by linarith⟩

end Inst

/-! ## No last date -/

section NoLastDate

variable {St : Type*} {e : St → Disturbance} {x0 : InstitutionalState} {P : List St → St → ℝ}
  {D : VData I κ J} {u lbar c : ℝ} {z : Plan (IHist St)} {a : I → IHist St → ℝ}

/-- The voting economy with the tight levy on the tree with no last date. -/
noncomputable abbrev tightInf (e : St → Disturbance) (x0 : InstitutionalState)
    (P : List St → St → ℝ) (D : VData I κ J) (u : ℝ) (cl : IHist St → ℝ) :
    VTree (IHist St) I κ J :=
  voteOn (itree St) ihl e x0 (tightRule x0) P D u cl

/-- **Every account at every node, with no last date.** -/
structure InfAccounts (e : St → Disturbance) (x0 : InstitutionalState) (P : List St → St → ℝ)
    (D : VData I κ J) (u : ℝ) (cl : IHist St → ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ) :
    Prop where
  /-- the chain at every node -/
  chain : ∀ n, NodeChain (itree St) ihl e x0 (tightRule x0) P (tightInf e x0 P D u cl) z a n
  /-- the institution's stock is one administration while financing is open, and
  zero after a failure -/
  stock : ∀ n, (FinancingOpen (stateAt e x0 (tightRule x0) (ihl n)) →
      (stateAt e x0 (tightRule x0) (ihl n)).budget = adminCost x0) ∧
    (¬ FinancingOpen (stateAt e x0 (tightRule x0) (ihl n)) →
      (stateAt e x0 (tightRule x0) (ihl n)).budget = 0)
  /-- settlement with every use named, whichever shock comes next -/
  split : ∀ n s, VoteSplit ihl e x0 (tightRule x0) u (tightInf e x0 P D u cl) z a n (CompleteLoopTreeRangeInfinite.ich n s)

/-- **The voted accounts with no last date (PROVED).** The levy is one
administration while financing is open and two after a failure, and costs at
most `lbar` of output. Every shock but a surge in costs may follow every
history. Take any plans that keep the accounts, with capital and capacity above
zero and a floor of capacity that the rent can keep. Then the chain holds at
every node, the institution's stock never exceeds one administration, and
output is used up by named uses whichever shock comes next. Every node has a
next one, so nothing has to be said about a last date. -/
theorem infinite_accounts (b : VoteBase D lbar) (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hb : x0.budget ≤ adminCost x0) (hs : ∀ s, e s ≠ Disturbance.costSurge)
    (hP : ∀ h s, 0 < P h s) (hlev : 2 * adminCost x0 * u ≤ lbar) {cl : IHist St → ℝ}
    (h : Kept (tightInf e x0 P D u cl) z a)
    (hK : ∀ n, 0 < kN (tightInf e x0 P D u cl) plain z n)
    (hC : ∀ n, 0 < cap (tightInf e x0 P D u cl) z n)
    (hf : ∀ n, baseN (tightInf e x0 P D u cl) z n ≤ topN (tightInf e x0 P D u cl) plain z n) :
    InfAccounts e x0 P D u cl z a := by
  have hl : ∀ n : IHist St, (levyAt e x0 (tightRule x0) (ihl n) : ℝ) * u ≤ lbar := fun n => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hu) hlev
    have : levyAt e x0 (tightRule x0) (ihl n) ≤ 2 * adminCost x0 := by
      unfold levyAt tightRule raiseRule
      split_ifs <;> omega
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := node_chain (infinite_follows hP) hx0 h
    (node_links b (fun n => mul_nonneg (Nat.cast_nonneg _) hu) hl h hK hC fun n _ => hf n)
  refine ⟨h1, fun n => ?_, fun n s => h2 n _ (CompleteLoopTreeRangeInfinite.ipar_ich n s)⟩
  have h3 := tight_stock hx0 hb hs (ihl n)
  exact ⟨h3.2.1, h3.2.2.1⟩

/-- **The same with chosen hours (PROVED).** Take the technology with chosen
hours. At every node the labour market also clears, and each household's hours
are its best choice at the wage it nets. -/
theorem infinite_hours [Nonempty I] [DecidableEq J] {G : CompleteLoopHours.HEcon I κ J}
    {x : I → ℝ} {dc bc tlo thi : ℝ} {r : VotingRulesOnMenu.VotingRule I}
    (h : CompleteLoopVoteTreeHours.HoursBase G x dc bc tlo thi r lbar) {cl : IHist St → ℝ}
    (hA : InfAccounts e x0 P (CompleteLoopVoteTreeHours.hoursD G x dc bc tlo thi r) u cl z a)
    (n : IHist St) :
    CompleteLoopVoteTreeHours.HoursAt G
      (tightInf e x0 P (CompleteLoopVoteTreeHours.hoursD G x dc bc tlo thi r) u cl) z a n :=
  CompleteLoopVoteTreeHours.hours_node h.hreg rfl rfl (hA.chain n).1.owned.1 (hA.chain n).1.room

end NoLastDate

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopTreeRangeInfiniteWitness CompleteLoopVoteTreeWitness

/-- Capital and capacity that only wear out, with the levy on labour. -/
noncomputable def wearZ {St : Type*} : Plan (IHist St) := fun n =>
  ![(1 - yearD.P.δ) ^ (n.1 + 1) * yearD.P.K0, (1 - yearD.dc) ^ (n.1 + 1) * capTot yearD.P, 0, 0]

/-- The first household holds all claims and carries out what does not wear out. -/
noncomputable def wearA {St : Type*} : Fin 2 → IHist St → ℝ := fun j n =>
  (1 - yearD.P.δ) ^ (n.1 + 1) * (yearD.x0 j * yearD.P.K0)

/-- The least capacity to carry out: what does not wear out. -/
noncomputable def wearC {St : Type*} : IHist St → ℝ := fun n => (1 - yearD.dc) ^ (n.1 + 1) * capTot yearD.P

/-- Yearly numbers on the tree with no last date, with any levies, closures and
chances, and that least capacity. -/
noncomputable def wearV {St : Type*} (lam kap pr : IHist St → ℝ) :
    VTree (IHist St) (Fin 2) (Fin 1) (Fin 1) :=
  { yearD with tr := itree St, lam := lam, kap := kap, pr := pr, cl := wearC }

/-- **Plans that keep the accounts exist (PROVED)**, for any shocks and any
levies up to 2% of output. The first household holds all claims. Nobody saves
beyond what does not wear out, and nothing is invested in capacity. -/
theorem wear_kept {St : Type*} [Nonempty St] {lam kap pr : IHist St → ℝ}
    (hlam : ∀ n, lam n ≤ 1 / 50) :
    Kept (wearV lam kap pr) wearZ wearA ∧ (∀ n, 0 < kN (wearV lam kap pr) plain wearZ n) ∧
      (∀ n, 0 < cap (wearV lam kap pr) wearZ n) ∧
      ∀ n, baseN (wearV lam kap pr) wearZ n ≤ topN (wearV lam kap pr) plain wearZ n := by
  have b := yearD_base
  have hd : 0 < 1 - yearD.P.δ := by linarith [b.δ_lt_one]
  have hc : 0 < 1 - yearD.dc := by linarith [b.dc_lt_one]
  have hK0 := b.reg.K0_pos
  have hC0 := capTot_pos b.reg
  set V := wearV lam kap pr with hV
  have hpar : ∀ n : IHist St, (V.tr.par n = none ∧ n.1 = 0) ∨
      ∃ m : IHist St, V.tr.par n = some m ∧ n.1 = m.1 + 1 := fun n => by
    rcases hp : V.tr.par n with _ | m
    · exact .inl ⟨rfl, V.tr.rank_root n hp⟩
    · obtain ⟨s, rfl⟩ := CompleteLoopTreeRangeInfinite.ich_of_par hp
      exact .inr ⟨m, rfl, rfl⟩
  have hK : ∀ n, kN V plain wearZ n = (1 - yearD.P.δ) ^ n.1 * yearD.P.K0 := fun n => by
    unfold kN
    rcases hpar n with ⟨h1, h2⟩ | ⟨m, h1, h2⟩
    · rw [h1, h2, pow_zero, one_mul]; rfl
    · rw [h1, h2]; rfl
  have hC : ∀ n, cap V wearZ n = (1 - yearD.dc) ^ n.1 * capTot yearD.P := fun n => by
    unfold cap
    rcases hpar n with ⟨h1, h2⟩ | ⟨m, h1, h2⟩
    · rw [h1, h2, pow_zero, one_mul]; rfl
    · rw [h1, h2]; rfl
  have ha : ∀ j n, ain (frame V fun j => crraUtility (V.σ j)) j (wearA j) n
      = (1 - yearD.P.δ) ^ n.1 * (yearD.x0 j * yearD.P.K0) := fun j n => by
    unfold ain
    have e : (frame V fun j => crraUtility (V.σ j)).tr.par n = V.tr.par n := rfl
    rw [e]
    rcases hpar n with ⟨h1, h2⟩ | ⟨m, h1, h2⟩
    · rw [h1, h2, pow_zero, one_mul]; rfl
    · rw [h1, h2]; rfl
  have hKp : ∀ n, 0 < kN V plain wearZ n := fun n => by
    rw [hK]; exact mul_pos (pow_pos hd _) hK0
  have hCp : ∀ n, 0 < cap V wearZ n := fun n => by
    rw [hC]; exact mul_pos (pow_pos hc _) hC0
  have hb0 : ∀ n, baseN V wearZ n = 0 := fun n => by
    have : V.cl n - (1 - V.dc) * cap V wearZ n = 0 := by
      rw [hC]; show (1 - yearD.dc) ^ (n.1 + 1) * _ - (1 - yearD.dc) * _ = 0; ring
    unfold baseN; rw [this, max_self, mul_zero]
  have hin : ∀ n, CompleteLoopVoteTree.Inner V n := fun n =>
    ⟨CompleteLoopTreeRangeInfinite.ich n (Classical.arbitrary St),
      CompleteLoopTreeRangeInfinite.ipar_ich n _⟩
  have hi : ∀ n, iN V plain wearZ n = 0 := fun n => by
    have e : iN V plain wearZ n = baseN V wearZ n + wearZ n 3
      * (topN V plain wearZ n - baseN V wearZ n) := ite_eq_left (hin n)
    rw [e, hb0]
    show 0 + (0 : ℝ) * _ = 0
    ring
  have hY : ∀ n, 0 < yN V plain wearZ n := fun n => b.mreg.Y_pos (hCp n) (hKp n)
  have hr : ∀ n, 0 ≤ rnN V plain wearZ n := fun n => b.mreg.rn_nonneg (hCp n) (hKp n)
  have ha0 : ∀ j n, 0 ≤ ain (frame V fun j => crraUtility (V.σ j)) j (wearA j) n := fun j n => by
    rw [ha]; exact mul_nonneg (pow_pos hd _).le (mul_nonneg (b.x0_nonneg j) hK0.le)
  have hstep : ∀ j n, wearA j n = (1 - yearD.P.δ)
      * ain (frame V fun j => crraUtility (V.σ j)) j (wearA j) n := fun j n => by
    rw [ha]; unfold wearA; ring
  have hk : Kept V wearZ wearA :=
    { limits := fun j n => ⟨by rw [hstep]; exact mul_nonneg hd.le (ha0 j n), fun _ => (hstep j n).le⟩
      pos := fun j n => by
        have h1 : 1 - yearD.P.δ ≤ capI V plain wearZ n / kN V plain wearZ n := by
          rw [le_div_iff₀ (hKp n)]
          have h2 : capI V plain wearZ n = (V.prod.α - 0 * V.lam n) * yN V plain wearZ n
            + (rnN V plain wearZ n - iN V plain wearZ n)
            + (1 - yearD.P.δ) * kN V plain wearZ n := rfl
          rw [h2, hi]
          have := mul_pos b.mreg.α_pos (hY n)
          have := hr n
          have e : V.prod = yearD.prod := rfl
          rw [e]; linarith
        have h3 : 0 < V.lab j n * wgN V plain wearZ n := by
          refine mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) (mul_pos ?_ (hY n))
          show 0 < yearD.prod.ω - (1 - 0) * V.lam n
          have := b.wage_ok
          have h5 : yearD.tlo = 0 := rfl
          rw [h5] at this
          have h6 : V.lam n ≤ 1 / 50 := hlam n
          linarith
        have h4 := mul_le_mul_of_nonneg_right h1 (ha0 j n)
        show 0 < capI V plain wearZ n / kN V plain wearZ n * _ + V.lab j n * wgN V plain wearZ n - wearA j n
        rw [hstep j n]; linarith
      clear := fun n => by
        show (1 - yearD.P.δ) ^ (n.1 + 1) * yearD.P.K0 = ∑ j, wearA j n
        unfold wearA
        rw [← mul_sum, ← sum_mul, b.x0_sum, one_mul]
      build := fun n => by
        have e : capOut V plain wearZ n = (1 - V.dc) * cap V wearZ n + iN V plain wearZ n / V.bc :=
          ite_eq_left (hin n)
        rw [e, hi, hC, zero_div, add_zero]
        show (1 - yearD.dc) ^ (n.1 + 1) * _ = (1 - yearD.dc) * _
        ring
      split_mem := fun n => ⟨le_rfl, zero_le_one⟩
      share_mem := fun n => ⟨le_rfl, zero_le_one⟩ }
  exact ⟨hk, hKp, hCp, fun n => by
    rw [hb0]; exact le_min (by rw [topUpN_zero _ _ _ rfl, add_zero]; exact hr n) (mul_nonneg b.bc_pos.le (le_max_left _ _))⟩

/-- **Witness: such plans exist (PROVED).** Yearly numbers, a cut with chance
`1/4` after every history, votes on the ballot's limits, and no last date. The
first household holds all claims. Nobody saves beyond what does not wear out,
and nothing is invested in capacity. All accounts hold at every node, and a cut
closes financing. This is not an equilibrium. It shows only that the conditions
of `infinite_accounts` can be met. -/
theorem wear_witness :
    InfAccounts shock canonicalInstitutionalState cutP yearD (1 / 10000) wearC wearZ wearA ∧
      ∃ n, ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) (ihl n)) := by
  have hv := canonical_institutional_viability
  obtain ⟨h1, h2, h3, h4⟩ := wear_kept (St := Bool)
    (lam := fun n => levyAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) (ihl n) * (1 / 10000))
    (kap := fun n => switchAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) (ihl n))
    (pr := fun n => histProb cutP (ihl n)) fun n => by
      have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) ≤ 200 := by
        show (if _ then 2 * 100 else 100) ≤ 200
        split_ifs <;> norm_num
      have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) : ℝ) ≤ 200 := by exact_mod_cast h1
      linarith
  refine ⟨infinite_accounts yearD_base (by norm_num) hv canonical_tight.1
    (fun s => by cases s <;> decide) (fun h s => by cases s <;> norm_num [cutP])
    (by rw [canonical_tight.2]; norm_num) h1 h2 h3 h4,
    ⟨CompleteLoopTreeRangeInfinite.ich ⟨0, Fin.elim0⟩ true, ?_⟩⟩
  have h1 := first_cut (T := 1) le_rfl
  rw [state_lastFree (T := 1) [true] le_rfl] at h1
  rw [ihl_ich]
  exact h1

end Witness

end CompleteLoopVoteNode

#print axioms CompleteLoopVoteNode.kept_of_vote
#print axioms CompleteLoopVoteNode.voteAt_iff
#print axioms CompleteLoopVoteNode.owned_sum
#print axioms CompleteLoopVoteNode.goods_gap
#print axioms CompleteLoopVoteNode.unowned_NEGATIVE
#print axioms CompleteLoopVoteNode.node_links
#print axioms CompleteLoopVoteNode.band_links
#print axioms CompleteLoopVoteNode.node_chain
#print axioms CompleteLoopVoteNode.infinite_accounts
#print axioms CompleteLoopVoteNode.infinite_hours
#print axioms CompleteLoopVoteNode.wear_kept
#print axioms CompleteLoopVoteNode.wear_witness
