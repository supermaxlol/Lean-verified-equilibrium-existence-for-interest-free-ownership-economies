/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopMissedPayments
import CompleteLoopOutOfOrder
import CompleteLoopLongShareRisk

/-!
# From debt to ownership: part claims, part wages, part written off

An economy starts with old loans that may be too large to be paid. The loans are frozen: what is owed at the first date is a
number, and it gathers no more interest. Nobody lends again. Is there a path from there to the core's own loop, and who
loses on the way?

## The path

1. At the first date pledged claims are handed over (`CompleteLoopMissedPayments.Settles`). This is the only date at which claims pass
   for the old loans.
2. For what is still missed, a debtor gives its lenders a part of its wages at each date, up to date `T`. Everybody foresees this. Lenders
   share by the size of their loans. A debtor that misses nothing pays nothing. The payments are income to lenders, who may eat it or
   save it as claims.
3. Straight after a date with financing shut nobody's part of labour income may rise in the core. So payments that end at such a
   date go on until the first date that does not follow a shut one.
4. What is left is written off.

## PROVED

- `path_data`: these incomes are data by node as the core allows (`CompleteLoopVoteTree.NodeData`).
- `path_any`: for loans of any size, any `T` and any parts of wages below one there is a vote equilibrium with no last date on that path. The
  band for capital and the floor and ceiling on the wage bill do not depend on the parts, nor on `T`.
- `path_loop`: so for every `T` there are parts of wages, above zero for every debtor that misses something, with which **nobody ever pays more than
  it owes**, on any history. What is written off is never below zero.
- `OnPath` lists what holds: every use of output is named at every node. What debtors pay at a node is what lenders get
  there. Each debtor with wages pays at least a fixed amount a date. After date `T + k` on every history the payments
  are over, and incomes and rules are the core's own from there on. Here `k` is the longest run of shut dates.
- `loop_from`: from any node after the last payment on, nothing is due, incomes, ballots and the voting rule are the core's own, nobody can do better with another
  plan that starts from the claims it has there, and no decisive group gains from another choice.
- `both_starts`: the same when the institution starts out of order too, with shocks that take no money and raise no cost.
- `path_witness`: yearly numbers and real shocks, with a loan too large for any returns to clear if it is paid in full.

## Who loses

- A debtor loses its pledged claims and a part of its wages until the payments end.
- A lender loses what is written off. For each loan the face is the claims handed over, the wages paid and the part
  written off (`face_split`).
- Prices and votes move for everybody. Nothing is claimed about who gains from that.

## NEGATIVE

- `rate_NEGATIVE`: a statement on the path of one debt. If it gathers interest at the rate `r` and the wages paid stay below the first interest
  by a fixed amount, then the debt passes every bound. So the freeze is needed there. It does not say that every debt with interest grows.
- `all_wages_NEGATIVE`: a debtor with no claims left, whose wages are all taken at the first date and to whom nobody owes anything, has nothing to eat.
  There is no equilibrium. So parts below one are needed.
- `CompleteLoopMissedPayments.full_payment_NEGATIVE`: loans that are large enough can't be paid in full.

## Limits

- The pledged parts and `T` are given. The parts of wages are found here and nobody votes on them. No claim is made that lenders would agree, or that the path is
  the best one for anybody. Lenders get nothing for waiting.
- A part of wages is not a fixed sum. So lenders share the risk of wages, and the amount written off differs by history. It has bounds
  and is not computed.
- While they last, the payments change who gains from the split of the levy, so they can change votes.
- Hours are fixed, so paying out of wages makes nobody work less. With chosen hours it would. That case is OPEN.
- The parts of wages are small enough that nobody can pay too much on any history. So on most histories more could have been paid. A loan that could be paid in
  full over time may still be partly written off here. "Pay until the debt is gone, then stop" is the better rule. It needs what was paid
  before inside the data of a node, and that is OPEN.
- `loop_from` speaks of the rest of the same tree. It does not write that rest as a new economy with its own first date.
- That interest stops is a rule from outside. Law is not modeled.
- The limits of `CompleteLoopMissedPayments` hold: claims pass at book value, and nobody chooses to miss.
-/

namespace CompleteLoopDebtToOwnership

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopNodeRange CompleteLoopConstitution CompleteLoopWitness CompleteLoopVoteTreeJoin
  CompleteLoopVoteTreeBounds
open CompleteLoopRepairRisk (LevyRule SameCharter)
open CompleteLoopDebtOverhang (shared shared_base Clears thrift firstGoods)
open CompleteLoopMissedPayments

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## Payments out of wages -/

/-- One while payments are due at a node, and zero after. They stop after date `T`, but not straight after a run of shut
dates that began by then. -/
noncomputable def still (W : VInf S I κ J) (T : ℕ) (n : IHist S) : ℝ :=
  if n.1 ≤ T + rowBefore (itree S) W.kap n then 1 else 0

/-- Labour incomes on the path, as parts of all wages. While payments are due, `j` gives the part `c j` of its own and gets its share of
what its debtors give. -/
noncomputable def labPath (W : VInf S I κ J) (face : I → I → ℝ) (c : I → ℝ) (T : ℕ) (j : I) (n : IHist S) : ℝ :=
  W.ℓ j + still W T n * (received face (fun i => c i * W.ℓ i) j - c j * W.ℓ j)

variable {W : VInf S I κ J} {lbar cT : ℝ} {k T : ℕ} {face : I → I → ℝ} {g pay h c : I → ℝ}

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem still_mem [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] (W : VInf S I κ J) (T : ℕ) (n : IHist S) :
    0 ≤ still W T n ∧ still W T n ≤ 1 := by
  unfold still; split_ifs <;> norm_num

theorem rowBefore_le (ho : ∀ n, row (itree S) W.kap n ≤ k) (n : IHist S) : rowBefore (itree S) W.kap n ≤ k := by
  unfold rowBefore
  rcases (itree S).par n with _ | i
  exacts [Nat.zero_le _, ho i]

/-- After date `T + k` nothing is due. -/
theorem still_over (ho : ∀ n, row (itree S) W.kap n ≤ k) {n : IHist S} (hn : T + k < n.1) : still W T n = 0 := by
  have := rowBefore_le ho n
  unfold still; rw [ite_eq_right (by omega)]

theorem still_on {n : IHist S} (hn : n.1 ≤ T) : still W T n = 1 := by
  unfold still; rw [ite_eq_left (by omega)]

/-- Straight after a shut node the payments are as they were. -/
theorem still_shut {n m : IHist S} (hk : W.kap n = 0) (hp : (itree S).par m = some n) :
    still W T m = still W T n := by
  have h1 : m.1 = n.1 + 1 := (itree S).rank_par m n hp
  have h2 : rowBefore (itree S) W.kap m = rowBefore (itree S) W.kap n + 1 := by
    have h3 : rowBefore (itree S) W.kap m = row (itree S) W.kap n := by unfold rowBefore; rw [hp]
    rw [h3, row_eq, ite_eq_right (by rw [hk]; exact zero_ne_one)]
  unfold still
  rw [h1, h2]
  congr 1
  exact propext ⟨fun h => by omega, fun h => by omega⟩

omit [DecidableEq I] in
theorem due_ne_zero (hp : ∀ i, 0 ≤ pay i) {i : I} (h : 0 < missed face pay i) :
    due face i ≠ 0 := fun e => by
  unfold missed at h; rw [e] at h; linarith [hp i]

omit [DecidableEq I] in
/-- What debtors give is what lenders get. -/
theorem passes (hc : ∀ i, due face i = 0 → c i = 0) (v : I → ℝ) :
    ∑ j, received face (fun i => c i * v i) j = ∑ i, c i * v i := by
  unfold received
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  by_cases h : due face i = 0
  · simp only [hc i h, zero_mul]
  · rw [part_sum h, mul_one]

/-- **The path is data by node (PROVED).** Incomes add up to all wages. Nobody's falls below the part `1 - q` of its own, when `q`
bounds the parts given. They do not rise straight after a shut node. -/
theorem path_data (hℓ : ∀ j, 0 ≤ W.ℓ j) (hf : ∀ i j, 0 ≤ face i j) (h0 : ∀ i, 0 ≤ c i)
    (hz : ∀ i, due face i = 0 → c i = 0) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hq : ∀ i, c i ≤ q) (T : ℕ) :
    NodeData W.ℓ W.tlo W.thi W.rule (itree S) W.kap (1 - q) (labPath W face c T) (fun _ => W.tlo) (fun _ => W.thi)
      fun _ => W.rule where
  lq_pos := by linarith
  lq_le := by linarith
  lab_low := fun j n => by
    obtain ⟨s0, s1⟩ := still_mem W T n
    have h1 : 0 ≤ received face (fun i => c i * W.ℓ i) j :=
      sum_nonneg fun i _ => mul_nonneg (mul_nonneg (h0 i) (hℓ i)) (part_nonneg hf i j)
    have h2 := mul_nonneg s0 h1
    have h3 := mul_le_mul_of_nonneg_right (hq j) (hℓ j)
    have h4 := mul_le_of_le_one_left (mul_nonneg (h0 j) (hℓ j)) s1
    unfold labPath
    rw [mul_sub]; linarith
  lab_sum := fun h1 n => by
    unfold labPath
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, passes hz, sub_self, mul_zero, add_zero, h1]
  lab_shut := fun j n m hk hp => by unfold labPath; rw [still_shut hk hp]
  lo_ge := fun _ => le_rfl
  lo_le := fun h _ => h
  hi_le := fun _ => le_rfl
  quota := fun h _ => h
  cont := fun h _ j => h j

/-- **The economy on the path**: the first capital in the shares `x`, and labour incomes `lab`. The rest is that of `W`. -/
def pathOf (W : VInf S I κ J) (x : I → ℝ) {lq : ℝ} {lab : I → IHist S → ℝ}
    (hN : NodeData W.ℓ W.tlo W.thi W.rule (itree S) W.kap lq lab (fun _ => W.tlo) (fun _ => W.thi) fun _ => W.rule) :
    VInf S I κ J :=
  { W.toVData with
    x0 := x, lam := W.lam, kap := W.kap, pr := W.pr, lq := lq, lab := lab
    lo := fun _ => W.tlo, hi := fun _ => W.thi, rl := fun _ => W.rule, keep := hN }

/-- The wage bill at a node, after labour's part of the levy. -/
noncomputable def bill (W : VInf S I κ J) (cT : ℝ) (z : Plan (IHist S)) (n : IHist S) : ℝ := wgN (W.full cT) plain z n

/-- The node at date `t` of the endless history `s`. -/
def at_ (s : ℕ → S) (t : ℕ) : IHist S := ⟨t, fun i => s i⟩

/-- What `i` has paid out of wages before date `N` on the history `s`. -/
noncomputable def paid (W : VInf S I κ J) (T : ℕ) (c : I → ℝ) (w : IHist S → ℝ) (i : I) (s : ℕ → S) (N : ℕ) : ℝ :=
  ∑ t ∈ range N, still W T (at_ s t) * (c i * W.ℓ i * w (at_ s t))

variable [Fintype S]

/-- **Loans of any size, and any parts of wages (PROVED).** `x` are the shares after claims are handed over. There is one band for capital,
and one floor and one ceiling on the wage bill, that serve every `T` and all parts below one. For each there is a vote
equilibrium with no last date in which the payments are foreseen, and every use of output is named at every
node. -/
theorem path_any [DecidableEq S] [Nonempty S] [Nonempty I] {x : I → ℝ}
    (b : VoteBase (shared W x).toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) :
    ∃ (w0 w1 m0 M cT : ℝ), 0 < w0 ∧ 0 < w1 ∧ 0 < m0 ∧ 0 < cT ∧
      ∀ {lq : ℝ} {lab : I → IHist S → ℝ} (hN : NodeData W.ℓ W.tlo W.thi W.rule (itree S) W.kap lq lab
        (fun _ => W.tlo) (fun _ => W.thi) fun _ => W.rule),
        ∃ (z : Plan (IHist S)) (a : I → IHist S → ℝ), (pathOf W x hN).VoteEq cT z a ∧
          (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1) ∧ (∀ n, NodeLinks ((pathOf W x hN).full cT) z a n) ∧
          ∀ n, w0 ≤ bill (pathOf W x hN) cT z n ∧ bill (pathOf W x hN) cT z n ≤ w1 := by
  obtain ⟨m0, M, c, cT, ch, B⟩ := votes_consumption_floor.{u} b k
  have hm := B.1
  have hcT : 0 < cT := B.2.2.2.1.trans_le B.2.2.2.2.1
  have hKM : W.P.K0 ≤ M := B.2.2.1
  have hK0 : 0 < W.P.K0 := b.reg.K0_pos
  have hM : 0 < M := hK0.trans_le hKM
  have hm' : 0 < min m0 W.P.K0 := lt_min hm hK0
  have hc' : 0 < min cT (capTot W.P) := lt_min hcT (capTot_pos b.reg)
  have hw : 0 < W.prod.ω - (1 - W.tlo) * lbar := sub_pos.2 b.wage_ok
  have hY : 0 < W.prod.Y (min cT (capTot W.P)) (min m0 W.P.K0) := b.mreg.Y_pos hc' hm'
  have hω : 0 < W.prod.ω := b.mreg.ω_pos
  have htop : 0 < W.prod.top M := (b.mreg.Y_pos hc' hM).trans_le (b.mreg.Y_le_top hc' hM)
  refine ⟨(W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y (min cT (capTot W.P)) (min m0 W.P.K0), W.prod.ω * W.prod.top M,
    m0, M, cT, mul_pos hw hY, mul_pos hω htop, hm, hcT, fun {lq lab} hN => ?_⟩
  have hok : InfOK (pathOf W x hN) lbar k := ⟨ho.lam_nonneg, ho.lam_le, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩
  have hb : VoteBase (pathOf W x hN).toVData lbar := b
  obtain ⟨z, a, hv, h3, h4, hfull, hzB⟩ := vote_equilibrium_in_band hb hok hj B
  have hl := fun n => links_of_vote hb hok.lam_nonneg hok.lam_le hv hm hcT h3 (fun n => (h4 n).1) hfull hzB n
  refine ⟨z, a, hv, h3, fun n => (h4 n).1, fun n => (hl n).1, fun n => ?_⟩
  have hτ : z n 2 ∈ Set.Icc W.tlo W.thi := hv.split_mem n
  have hK := (hl n).1.owned.1
  have hC := (hl n).1.room
  have h5 : min m0 W.P.K0 ≤ kN ((pathOf W x hN).full cT) plain z n := by
    unfold kN
    rcases ((pathOf W x hN).full cT).tr.par n with _ | i
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h3 i).1
  have h6 : min cT (capTot W.P) ≤ cap ((pathOf W x hN).full cT) z n := by
    unfold cap
    rcases ((pathOf W x hN).full cT).tr.par n with _ | i
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h4 i).1
  have e1 : W.tlo ≤ W.thi := b.tlo_le
  have e2 : W.thi ≤ 1 := b.thi_le_one
  have h7 : (1 - z n 2) * W.lam n ≤ (1 - W.tlo) * lbar :=
    mul_le_mul (by linarith [hτ.1]) (ho.lam_le n) (ho.lam_nonneg n)
      (by linarith)
  have h8 : 0 ≤ (1 - z n 2) * W.lam n :=
    mul_nonneg (by linarith [hτ.2]) (ho.lam_nonneg n)
  constructor
  · show _ ≤ (W.prod.ω - (1 - z n 2) * W.lam n) * W.prod.Y (cap ((pathOf W x hN).full cT) z n)
      (kN ((pathOf W x hN).full cT) plain z n)
    exact mul_le_mul (by linarith) (b.mreg.Y_mono hc' h6 hm' h5) hY.le (by linarith)
  · show (W.prod.ω - (1 - z n 2) * W.lam n) * W.prod.Y (cap ((pathOf W x hN).full cT) z n)
      (kN ((pathOf W x hN).full cT) plain z n) ≤ _
    exact mul_le_mul (by linarith) ((b.mreg.Y_le_top hC hK).trans (b.mreg.top_mono hK (hl n).2))
      (b.mreg.Y_pos hC hK).le hω.le

/-- **What holds on the path.** `c` are the parts of wages and `T` is the date up to which they are due. -/
structure OnPath (W : VInf S I κ J) (face : I → I → ℝ) (g : I → ℝ) (T k : ℕ) (pay c : I → ℝ) (W' : VInf S I κ J)
    (cT : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) : Prop where
  /-- Pledged claims are handed over at the first date. -/
  settles : Settles face g W.x0 W.P.K0 pay
  /-- Parts are below one. A debtor pays out of wages exactly when it misses something. -/
  parts : ∀ i, 0 ≤ c i ∧ c i < 1 ∧ (0 < c i ↔ 0 < missed face pay i)
  /-- The levy, the gate and the chances are those of `W`, and the first capital is owned in the shares after the settlement. -/
  same : W'.toVData = (shared W (after face W.x0 W.P.K0 pay)).toVData ∧ W'.lam = W.lam ∧ W'.kap = W.kap ∧ W'.pr = W.pr
  /-- Incomes from labour: the household's own part of the wage bill, less what it gives, and what it gets. -/
  income : ∀ j n, W'.y cT z j n = labPath W face c T j n * bill W' cT z n
  votes : W'.VoteEq cT z a
  /-- Every use of output is named at every node. -/
  nodes : ∀ n, NodeLinks (W'.full cT) z a n
  /-- What debtors pay at a node is what lenders get there. -/
  passed : ∀ n, ∑ j, still W T n * (received face (fun i => c i * W.ℓ i) j * bill W' cT z n)
    = ∑ i, still W T n * (c i * W.ℓ i * bill W' cT z n)
  /-- Nobody ever pays more than it owes, so what is written off is not below zero. -/
  never_over : ∀ i s N, paid W T c (bill W' cT z) i s N ≤ missed face pay i
  /-- Whoever pays, pays at least a fixed amount a date up to date `T`. -/
  at_least : ∃ w0 > 0, ∀ i s N, T < N → (T + 1 : ℕ) * (c i * W.ℓ i * w0) ≤ paid W T c (bill W' cT z) i s N
  /-- After date `T + k` the payments are over. Incomes, rules and ballots are the core's own. -/
  ended : ∀ n, T + k < n.1 → still W T n = 0 ∧ (∀ j, W'.lab j n = W.ℓ j) ∧ W'.rl n = W.rule ∧
    W'.lo n = W.tlo ∧ W'.hi n = W.thi

omit [Fintype S] in
/-- Capital and capacity stay above a floor along the whole tree. -/
def Floors (cT : ℝ) (z : Plan (IHist S)) : Prop := 0 < cT ∧ (∃ m0 > 0, ∀ n, m0 ≤ z n 0) ∧ ∀ n, cT ≤ z n 1

omit [Fintype S] in
/-- What is paid over a history has a ceiling and a floor. -/
theorem paid_bounds (hℓ : ∀ j, 0 ≤ W.ℓ j) (hc : ∀ i, 0 ≤ c i) (ho : ∀ n, row (itree S) W.kap n ≤ k) {w : IHist S → ℝ}
    {w0 w1 : ℝ} (h0 : 0 < w0) (hw : ∀ n, w0 ≤ w n ∧ w n ≤ w1) (i : I) (s : ℕ → S) (N : ℕ) :
    paid W T c w i s N ≤ (T + k + 1 : ℕ) * (c i * W.ℓ i * w1) ∧
      (T < N → (T + 1 : ℕ) * (c i * W.ℓ i * w0) ≤ paid W T c w i s N) := by
  have hcl : 0 ≤ c i * W.ℓ i := mul_nonneg (hc i) (hℓ i)
  have hw1 : 0 < w1 := h0.trans_le ((hw (at_ s 0)).1.trans (hw _).2)
  have hterm : ∀ t, 0 ≤ still W T (at_ s t) * (c i * W.ℓ i * w (at_ s t)) := fun t =>
    mul_nonneg (still_mem W T _).1 (mul_nonneg hcl (h0.le.trans (hw _).1))
  constructor
  · have h1 : paid W T c w i s N ≤ ∑ t ∈ range N, if t < T + k + 1 then c i * W.ℓ i * w1 else 0 := by
      refine sum_le_sum fun t _ => ?_
      split_ifs with ht
      · exact (mul_le_of_le_one_left (mul_nonneg hcl (h0.le.trans (hw _).1)) (still_mem W T _).2).trans
          (mul_le_mul_of_nonneg_left (hw _).2 hcl)
      · rw [still_over ho (show T + k < (at_ s t).1 by show T + k < t; omega), zero_mul]
    refine h1.trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hcl hw1.le)
    have h2 : ((range N).filter fun t => t < T + k + 1).card ≤ T + k + 1 := by
      refine (card_le_card (t := range (T + k + 1)) fun t ht => mem_range.2 (mem_filter.1 ht).2).trans ?_
      rw [card_range]
    exact_mod_cast h2
  · intro hN
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (show T + 1 ≤ N from hN)) fun t _ _ => hterm t)
    have h3 : ∑ _t ∈ range (T + 1), c i * W.ℓ i * w0 = (T + 1 : ℕ) * (c i * W.ℓ i * w0) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [← h3]
    refine sum_le_sum fun t ht => ?_
    rw [still_on (show (at_ s t).1 ≤ T from Nat.lt_succ_iff.1 (mem_range.1 ht)), one_mul]
    exact mul_le_mul_of_nonneg_left (hw _).1 hcl

/-- **From debt to the loop (PROVED).** Loans of any size, frozen at the first date. Everybody keeps some part of its claims, and wages are
paid up to any date `T`. Then there are parts of wages, above zero for every debtor that misses something, and a vote
equilibrium with no last date with all of `OnPath`: claims first, then a part of wages, never more than is owed, and after
date `T + k` incomes and rules are the core's own on every history. -/
theorem path_loop [DecidableEq S] [Nonempty S] [Nonempty I] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (hf : ∀ i j, 0 ≤ face i j)
    (h0 : ∀ i, 0 ≤ g i) (h1 : ∀ i, g i < 1) (T : ℕ) :
    ∃ (pay c : I → ℝ) (W' : VInf S I κ J) (cT : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ),
      OnPath W face g T k pay c W' cT z a ∧ Floors cT z := by
  obtain ⟨pay, hp, -⟩ := settles_unique (x := W.x0) (K := W.P.K0) hf h0 h1
  have hK := b.reg.K0_pos
  obtain ⟨hm0, -, -, -, x1, x2, x3⟩ := who_bears hf h0 h1 b.x0_nonneg hK hp b.x0_sum
  have hpay := pay_nonneg hf h0 h1 b.x0_nonneg hK hp
  set x := after face W.x0 W.P.K0 pay with hx
  have hb : VoteBase (shared W x).toVData lbar := shared_base b x2 x1 fun j => (b.able j).imp_right (x3 j)
  obtain ⟨w0, w1, m0, M, cT, hw0, hw1, hmp, hcT, hall⟩ := path_any (x := x) hb ho hj
  -- parts so small that nobody can pay too much
  have hTk : (0 : ℝ) < ((T + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hden : 0 < ((T + k + 1 : ℕ) : ℝ) * w1 := mul_pos hTk hw1
  set c : I → ℝ := fun i => min (1 / 2) (missed face pay i / (((T + k + 1 : ℕ) : ℝ) * w1)) with hc
  have c0 : ∀ i, 0 ≤ c i := fun i => le_min (by norm_num) (div_nonneg (hm0 i) hden.le)
  have c1 : ∀ i, c i ≤ 1 / 2 := fun i => min_le_left _ _
  have c2 : ∀ i, 0 < c i ↔ 0 < missed face pay i := fun i =>
    ⟨fun h => (div_pos_iff_of_pos_right hden).1 (h.trans_le (min_le_right _ _)),
      fun h => lt_min (by norm_num) (div_pos h hden)⟩
  have hz : ∀ i, due face i = 0 → c i = 0 := fun i h => by
    refine le_antisymm (not_lt.1 fun h' => due_ne_zero hpay ((c2 i).1 h') h) (c0 i)
  have hN := path_data (W := W) b.ℓ_nonneg hf c0 hz (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) c1 T
  obtain ⟨z, a, hv, hz0, hz1, hl, hbill⟩ := hall hN
  have hpb := fun i s N => paid_bounds (T := T) (c := c) b.ℓ_nonneg c0 ho.rows hw0 hbill i s N
  refine ⟨pay, c, pathOf W x hN, cT, z, a,
    { settles := hp
      parts := fun i => ⟨c0 i, (c1 i).trans_lt (by norm_num), c2 i⟩
      same := ⟨rfl, rfl, rfl, rfl⟩
      income := fun _ _ => rfl
      votes := hv
      nodes := hl
      passed := fun n => ?_
      never_over := fun i s N => (hpb i s N).1.trans ?_
      at_least := ⟨w0, hw0, fun i s N => (hpb i s N).2⟩
      ended := fun n hn => ⟨still_over ho.rows hn, fun j => ?_, rfl, rfl, rfl⟩ }, hcT, ⟨m0, hmp, fun n => (hz0 n).1⟩, hz1⟩
  · rw [← mul_sum, ← mul_sum, ← sum_mul, ← sum_mul, passes hz]
  · have hℓ1 : W.ℓ i ≤ 1 := by
      rw [← b.ℓ_sum]; exact single_le_sum (fun j _ => b.ℓ_nonneg j) (mem_univ i)
    have h3 : c i * W.ℓ i ≤ c i := mul_le_of_le_one_right (c0 i) hℓ1
    have h4 : c i * (((T + k + 1 : ℕ) : ℝ) * w1) ≤ missed face pay i :=
      (le_div_iff₀ hden).1 (min_le_right _ _)
    have h5 := mul_le_mul_of_nonneg_right h3 hden.le
    linarith
  · show labPath W face c T j n = _
    unfold labPath; rw [still_over ho.rows hn, zero_mul, add_zero]

/-- **The loop goes on after the last payment (PROVED).** Take a path and any node `n` after date `T + k`. From there on nothing is due, every household's part of all wages is
that of `W`, and so are the ballot and the voting rule. Nobody can do better from `n` on with another plan that starts from the claims it has there. No decisive
group gains from another split of the levy or another investment. -/
theorem loop_from {W' : VInf S I κ J} {z : Plan (IHist S)} {a : I → IHist S → ℝ} (h : OnPath W face g T k pay c W' cT z a)
    {n : IHist S} (hn : T + k < n.1) :
    (∀ m, Below (itree S) n m → still W T m = 0 ∧ (∀ j, W'.y cT z j m = W.ℓ j * bill W' cT z m) ∧
      W'.rl m = W.rule ∧ W'.lo m = W.tlo ∧ W'.hi m = W.thi) ∧
    (∀ j, ¬ W'.Gains cT z a j n (W'.y cT z)) ∧
    (∀ τ ∈ Set.Icc W.tlo W.thi, ¬ W'.Moves cT z a n (ySplit (W'.full cT) plain z a n τ)) ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ W'.Moves cT z a n (yInv (W'.full cT) plain z a n θ) := by
  refine ⟨fun m hm => ?_, fun j hg => ?_, fun τ hτ => h.votes.split_unbeaten n τ ?_, h.votes.invest_unbeaten n⟩
  · have h1 : n.1 ≤ m.1 := by
      induction hm with
      | refl => exact le_rfl
      | step _ hp ih =>
        have h3 : _ = _ + 1 := (itree S).rank_par _ _ hp
        exact ih.trans (h3 ▸ Nat.le_succ _ : _ ≤ (itree S).rank _)
    obtain ⟨h2, -, h4⟩ := h.ended m (hn.trans_le h1)
    refine ⟨h2, fun j => ?_, h4⟩
    rw [h.income, labPath, h2, zero_mul, add_zero]
  · obtain ⟨b, hb, -, hp, η, hη, hf⟩ := hg
    obtain ⟨N, h1, h2⟩ := (hf.and_eventually (h.votes.best j b hb hp (η / 2) (half_pos hη))).exists
    linarith
  · obtain ⟨-, -, -, h4, h5⟩ := h.ended n hn
    rw [h4, h5]; exact hτ

omit [DecidableEq I] [Fintype S] in
/-- **Each loan, split (PROVED).** What `i` owes `j` is what `j` gets of the claims handed over, its share of any amount `p` paid out of wages,
and its share of what is written off. -/
theorem face_split (hf : ∀ i j, 0 ≤ face i j) (i j : I) (p : ℝ) :
    face i j = pay i * part face i j + p * part face i j + (missed face pay i - p) * part face i j := by
  have h1 : pay i * part face i j + p * part face i j + (missed face pay i - p) * part face i j
      = due face i * part face i j := by unfold missed; ring
  rw [h1]
  unfold part
  by_cases h : due face i = 0
  · have := (sum_eq_zero_iff_of_nonneg fun k _ => hf i k).1 h j (mem_univ j)
    rw [this, h]; simp
  · exact (mul_div_cancel₀ _ h).symm

/-! ## An institution out of order too -/

section Both

open CompleteLoopOutOfOrder CompleteLoopRepairInfinite CompleteLoopRepairLedger

/-- **Old loans and an institution out of order (PROVED).** The institution starts at `y`, with the charter of `x0`, and the levy has the cap
`L`. Shocks take no money and raise no cost. The loans may have any size. Then the path of `path_loop` runs
with financing shut until the institution is in order. After date `T'` it is in order for good, and after date `T + T' + 1` the
payments are over, on every history. -/
theorem both_starts {St : Type u} [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    {e : St → Disturbance} {x0 y : InstitutionalState} {P : List St → St → ℝ} {D : VData I κ J} {u : ℝ}
    (b : VoteBase D lbar) (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hy : SameCharter x0 y)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hs : ∀ s, e s ≠ Disturbance.budgetCut ∧ e s ≠ Disturbance.costSurge) {L T' : ℕ}
    (hL : adminCost y ≤ L) (hT : 2 * adminCost y ≤ y.budget + L + T' * (L - adminCost y))
    (hlev : (L : ℝ) * u ≤ lbar) (hf : ∀ i j, 0 ≤ face i j) (h0 : ∀ i, 0 ≤ g i) (h1 : ∀ i, g i < 1) (T : ℕ) :
    (∃ (pay c : I → ℝ) (W' : VInf St I κ J) (cT : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ),
      OnPath (fromStart e x0 y (capped L) P D u) face g T (T' + 1) pay c W' cT z a ∧ Floors cT z) ∧
    ∀ n : IHist St, T' < n.1 → InstitutionalViability (startAt e x0 y (capped L) (ihl n)) := by
  classical
  have hin : ∀ n : IHist St, T' < n.1 → InstitutionalViability (startAt e x0 y (capped L) (ihl n)) :=
    fun n hn => capped_in_order hx0 hy hs hL hT (by rw [ihl_length]; exact hn)
  have ho : InfOK (fromStart e x0 y (capped L) P D u) lbar (T' + 1) := fromStart_ok hu hP hP1
    (fun n => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (min_le_left _ _)) hu).trans hlev)
    (row_early fun n hn => ite_eq_left (hin n hn))
  exact ⟨path_loop (W := fromStart e x0 y (capped L) P D u) b ho hj hf h0 h1 T, hin⟩

end Both

/-! ## What fails -/

/-- **NEGATIVE: interest on the rest (PROVED).** The path of one debt. It gathers interest at the rate `r`, and what is paid each date stays
below the interest of the first date by `m` or more. Then the debt passes every bound. -/
theorem rate_NEGATIVE {R p : ℕ → ℝ} {r m : ℝ} (hr : 0 ≤ r) (hm : 0 < m) (hR : ∀ t, R (t + 1) = (1 + r) * R t - p t)
    (hp : ∀ t, p t ≤ r * R 0 - m) (B : ℝ) : ∃ t, B < R t := by
  have key : ∀ t : ℕ, R 0 + t * m ≤ R t := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hR]
      have h1 : R 0 ≤ R t := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hm.le]
      have h2 := mul_le_mul_of_nonneg_left h1 hr
      push_cast
      linarith [hp t]
  obtain ⟨t, ht⟩ := exists_nat_gt ((B - R 0) / m)
  rw [div_lt_iff₀ hm] at ht
  exact ⟨t, by linarith [key t]⟩

/-- **NEGATIVE: all wages taken (PROVED).** A debtor has no claims left after the settlement. Nobody owes it anything, and all of its wages are
taken at the first date (`c j = 1`). Then no economy with these incomes at the first date has a vote equilibrium. -/
theorem all_wages_NEGATIVE {W' : VInf S I κ J} {j : I} (hx : W'.x0 j = 0) (hc : c j = 1) (hr : ∀ i, face i j = 0)
    (hl : W'.lab j ⟨0, Fin.elim0⟩ = labPath W face c T j ⟨0, Fin.elim0⟩) : ¬ ∃ c z a, W'.VoteEq c z a := by
  refine no_means_inf_NEGATIVE ?_ hx
  rw [hl]
  unfold labPath
  rw [still_on (Nat.zero_le T), hc, one_mul, one_mul, show received face (fun i => c i * W.ℓ i) j = 0 from
    sum_eq_zero fun i _ => by unfold part; rw [hr, zero_div, mul_zero]]
  ring

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopLongShare CompleteLoopLongShareRisk

/-- One worker who owns three tenths of the first capital, and three owners. Shocks are real: a cut comes with chance `1/4` after every
history, and shuts financing for a date. -/
noncomputable def debtorW : VInf Bool (Fin 4) (Fin 1) (Fin 1) := shared riskW ![3 / 10, 1 / 10, 5 / 10, 1 / 10]

/-- The worker owes `B` to the second owner. -/
def workersLoan (B : ℝ) (i j : Fin 4) : ℝ := if i = 0 ∧ j = 2 then B else 0

theorem debtorW_base : VoteBase debtorW.toVData (1 / 50) :=
  shared_base (W := riskW) fourD_base (fun j => by fin_cases j <;> norm_num) (by norm_num [Fin.sum_univ_four])
    fun j => by right; fin_cases j <;> norm_num

theorem debtorW_ok : InfOK debtorW (1 / 50) 1 := by
  have h := riskW_ok
  exact ⟨h.lam_nonneg, h.lam_le, h.open_or, h.rows, h.pr_pos, h.pr_root, h.pr_sum⟩

/-- **Witness (PROVED).** Yearly numbers and real shocks. The worker owes `B` goods to the second owner. For some `B` no returns clear if
that is paid in full. By the bound used here `B` is some hundreds of years of output. Nine tenths of claims are pledged, and wages are paid up to
date 10. The worker hands over 27% of the first capital and misses more than all of the first capital. Then it pays a part of its wages, above
zero, at each date up to date 10 or the first after it that does not follow a shut date. It never pays too much, and from date 12 on every history has the
core's own incomes. -/
theorem path_witness : ∃ B : ℝ, 0 < B ∧ (∀ c, ¬ ∃ r y s, Clears debtorW c (net (workersLoan B)) r y s) ∧
    ∃ (pay c : Fin 4 → ℝ) (W' : VInf Bool (Fin 4) (Fin 1) (Fin 1)) (cT : ℝ) (z : Plan (IHist Bool))
      (a : Fin 4 → IHist Bool → ℝ),
      OnPath debtorW (workersLoan B) (fun _ => 9 / 10) 10 1 pay c W' cT z a ∧ Floors cT z ∧
      pay 0 = 27 / 100 * debtorW.P.K0 ∧ debtorW.P.K0 < missed (workersLoan B) pay 0 ∧ 0 < c 0 ∧ debtorW.ℓ 0 = 1 := by
  have hK : 0 < fourD.P.K0 := fourD_base.reg.K0_pos
  have hm : fourD.P.β 2 * (1 - fourD.P.δ) ^ (1 - fourD.σ 2) < 1 :=
    (four_means 2).resolve_left (by norm_num [fourD])
  have hp0 := mul_pos (fourD_base.reg.β_pos 2)
    (Real.rpow_pos_of_pos (by linarith [fourD_base.δ_lt_one] : 0 < 1 - fourD.P.δ) (1 - fourD.σ 2))
  have hq : thrift fourD 2 < 1 := Real.rpow_lt_one hp0.le hm (one_div_pos.2 (by linarith [fourD_base.σ_gt_one 2]))
  have hq0 : 0 < thrift fourD 2 := Real.rpow_pos_of_pos hp0 _
  have h1 : 0 < 1 - thrift fourD 2 := by linarith
  have hY : 0 < fourD.prod.Y (capTot fourD.P) fourD.P.K0 :=
    fourD_base.mreg.Y_pos (capTot_pos fourD_base.reg) hK
  have hd : (1 : ℝ) - fourD.P.δ = 23 / 25 := by
    norm_num [fourD, fourP, CompleteLoopTreeRangeWitness.scarceP, CompleteLoopCapitalRange.ordP]
  have hG : 23 / 25 * fourD.P.K0 < firstGoods fourD := by unfold firstGoods; rw [hd]; linarith
  set B := 2 * firstGoods fourD / (1 - thrift fourD 2) with hB
  have hbig : firstGoods fourD < (1 - thrift fourD 2) * B := by
    rw [hB, mul_div_cancel₀ _ h1.ne']; linarith
  have hBK : 46 / 25 * fourD.P.K0 < B := by
    rw [hB, lt_div_iff₀ h1]; nlinarith [mul_pos hK hq0]
  have hB0 : 0 < B := by linarith
  have hnet : net (workersLoan B) = ![-B, 0, B, 0] := by
    funext j
    fin_cases j <;> simp [net, due, workersLoan]
  have hfil : (univ.filter fun j : Fin 4 => 0 < net (workersLoan B) j) = {2} := by
    rw [hnet]; ext j
    fin_cases j <;> simp [hB0, hB0.le]
  have hf : ∀ i j, 0 ≤ workersLoan B i j := fun i j => by
    unfold workersLoan; split_ifs; exacts [hB0.le, le_rfl]
  obtain ⟨pay, c, W', cT, z, a, hon, hz⟩ := path_loop (W := debtorW) (g := fun _ => 9 / 10)
    debtorW_base debtorW_ok four_means hf (fun _ => by norm_num) (fun _ => by norm_num) 10
  have d0 : due (workersLoan B) 0 = B := by simp [due, workersLoan]
  have r0 : received (workersLoan B) pay 0 = 0 := by simp [received, part, workersLoan]
  have p0 : pay 0 = 27 / 100 * fourD.P.K0 := by
    rw [hon.settles 0, d0, r0]
    show min B (9 / 10 * (3 / 10 * fourD.P.K0 + 0)) = _
    rw [min_eq_right (by linarith)]; ring
  have hmiss : fourD.P.K0 < missed (workersLoan B) pay 0 := by unfold missed; rw [d0, p0]; linarith
  refine ⟨B, hB0, fun c => full_payment_NEGATIVE (W := debtorW) debtorW_base debtorW_ok (fun j hj => ?_) ?_,
    pay, c, W', cT, z, a, hon, hz, p0, hmiss, (hon.parts 0).2.2.2 (hK.trans hmiss), rfl⟩
  · have : j ∈ (univ.filter fun j : Fin 4 => 0 < net (workersLoan B) j) := mem_filter.2 ⟨mem_univ _, hj⟩
    rw [hfil, mem_singleton] at this
    rw [this]; exact hm
  · rw [hfil, sum_singleton, hnet]; exact hbig

end Witness

end CompleteLoopDebtToOwnership

#print axioms CompleteLoopDebtToOwnership.still_over
#print axioms CompleteLoopDebtToOwnership.still_shut
#print axioms CompleteLoopDebtToOwnership.passes
#print axioms CompleteLoopDebtToOwnership.path_data
#print axioms CompleteLoopDebtToOwnership.path_any
#print axioms CompleteLoopDebtToOwnership.paid_bounds
#print axioms CompleteLoopDebtToOwnership.path_loop
#print axioms CompleteLoopDebtToOwnership.loop_from
#print axioms CompleteLoopDebtToOwnership.face_split
#print axioms CompleteLoopDebtToOwnership.both_starts
#print axioms CompleteLoopDebtToOwnership.rate_NEGATIVE
#print axioms CompleteLoopDebtToOwnership.all_wages_NEGATIVE
#print axioms CompleteLoopDebtToOwnership.debtorW_base
#print axioms CompleteLoopDebtToOwnership.debtorW_ok
#print axioms CompleteLoopDebtToOwnership.path_witness
