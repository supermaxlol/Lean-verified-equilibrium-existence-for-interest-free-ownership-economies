/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreOneWhenUnlike
import CoreBrokenPromise
import CompleteLoopLongShareRisk

/-!
# A voting rule that keeps itself

People vote on the split of the levy at every node, and on the voting rule too, again and again. A voting rule matters to people through the splits that
they expect it to bring. So a proposal for other rules is a proposal for another **path of splits**, from the node of the vote on. A rule **keeps
itself** when no coalition that is decisive under it gains from any such path, at any node. This holds for every belief about what another
rule would bring.

## PROVED

- `owners_keep`: if the rule in force always lets owners decide who never work, the levy falls on work as far as the ballot allows, and the rules
  keep themselves. Nothing is asked of anybody else's saving.
- `workers_keep`: if the rule in force always lets workers decide who start with nothing and do best never to save, the levy falls on claims as far
  as the ballot allows, and the rules keep themselves.
- `owner_no_gain`, `worker_no_gain`: the reason, for one person. The person may plan all claims anew under the other path, so it may sell
  before a levy falls on them.
- `idle_is_best`: when nobody would pay a unit for a claim, eating one's pay is the best plan. `Idles` is the condition, with a price for
  claims while financing is shut.

## How the pieces are used

- The vote on the split is the one in the core (`VInf.VoteEq`). `CoreBrokenPromise.gain_split` says who gains from a change of it at one node.
- Two decisive coalitions share a member (`VotingPower.quota_proper`), because the quota is at least a half.

## Limits

- People who gain are measured at the returns and the wages of the other path, given the capital in force. Capital under the other path is not
  solved for again. So this compares paths for one voter who takes prices as given, not whole new equilibria.
- The levy's size and the range of the ballot are the same under every path.
- A rule matters here **through the splits only**. Another voting rule would also change the vote on new compute. `withSplit` holds investment as in
  force, so that effect is not counted. Where nothing can be invested, as in the town of `CoreFirstCharter`, there is no such effect.
- Only owners who never work and workers who never save are covered. A worker who holds claims can sell them before the levy falls on them, and
  the test at one node does not settle that.
-/

namespace CoreRuleKeepsItself

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CrraGeneralSigma VotingRulesOnMenu
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par dat crraE crraE_eq)
open CoreOneWhenUnlike (Hasty eats_pay odds carried_loss)
open CorePriceWhenShut (inn)

universe u

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-! ## Another path of rules -/

/-- The decisions in force, with other splits of the levy. Capital, capacity and investment stay. -/
def withSplit (z : Plan (IHist S)) (t : IHist S → ℝ) : Plan (IHist S) := fun n => ![z n 0, z n 1, t n, z n 3]

omit [Fintype S] in
/-- The return on claims under other splits. -/
theorem ret_split (z : Plan (IHist S)) (t : IHist S → ℝ) (n : IHist S) :
    W.r c (withSplit z t) n = W.r c z n
      - (t n - z n 2) * W.lam n * yN (W.full c) plain z n / kN (W.full c) plain z n := by
  show ((W.prod.α - t n * W.lam n) * yN (W.full c) plain z n + (rnN (W.full c) plain z n - iN (W.full c) plain z n)
      + (1 - W.P.δ) * kN (W.full c) plain z n) / kN (W.full c) plain z n
    = ((W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n + (rnN (W.full c) plain z n - iN (W.full c) plain z n)
      + (1 - W.P.δ) * kN (W.full c) plain z n) / kN (W.full c) plain z n - _
  rw [← sub_div]
  congr 1
  ring

omit [Fintype S] in
/-- Pay under other splits. -/
theorem pay_split (z : Plan (IHist S)) (t : IHist S → ℝ) (j : I) (n : IHist S) :
    W.y c (withSplit z t) j n = W.y c z j n + W.lab j n * ((t n - z n 2) * W.lam n * yN (W.full c) plain z n) := by
  show W.lab j n * ((W.prod.ω - (1 - t n) * W.lam n) * yN (W.full c) plain z n)
    = W.lab j n * ((W.prod.ω - (1 - z n 2) * W.lam n) * yN (W.full c) plain z n) + _
  ring

variable (W c z a)

/-- **`j` gains from another path of splits, voted on at `n`.** The path changes returns and wages at `n` and after. The
household takes them as given and may plan all its claims anew from `n` on, so it may sell before a levy falls on it. -/
def PathGains (j : I) (n : IHist S) (t : IHist S → ℝ) : Prop :=
  ∃ b, Limits (W.house c) j b ∧ (∀ m, ¬ Below (itree S) n m → b m = a j m) ∧
    (∀ m, 0 < cN (W.house c) (W.r c (withSplit z t)) (W.y c (withSplit z t)) j b m) ∧
    ∃ η > 0, ∃ᶠ N in atTop, valN (W.at c z (W.y c z)) 0 j (a j) N + η
      ≤ valN (W.at c (withSplit z t) (W.y c (withSplit z t))) 0 j b N

/-- **A path of splits is carried at `n`**: a coalition is decisive under the rule in force there, and all its members gain. -/
def PathMoves (n : IHist S) (t : IHist S → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota G ∧
    ∀ i ∈ G, PathGains W c z a i n t

/-- A path that people may expect from `n` on: on the ballot everywhere, and as in force elsewhere. -/
def PathFrom (n : IHist S) (t : IHist S → ℝ) : Prop :=
  ∀ m, t m ∈ Set.Icc (W.lo m) (W.hi m) ∧ (¬ Below (itree S) n m → t m = z m 2)

/-- **The rules keep themselves, through the splits only.** `W.rl` is the rule in force at each node. Another path of rules matters to people through the splits
that they expect it to bring. At no node does a coalition that is decisive under the rule in force there gain from another path of rules after
it, whatever splits people expect from that path. -/
def KeepsItself : Prop := ∀ n t, PathFrom W z n t → ¬ PathMoves W c z a n t

variable {W c z a}

omit [Fintype S] in
/-- Two coalitions that are both decisive have a member in common. -/
theorem decisive_meet {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ} (hq : 1 / 2 ≤ q) {G H : Finset I}
    (hG : VotingPower.Decisive w q G) (hH : VotingPower.Decisive w q H) : ∃ i ∈ G, i ∈ H := by
  by_contra hno
  push Not at hno
  exact VotingPower.quota_proper hw hq (Finset.disjoint_left.2 hno) ⟨hG, hH⟩

/-- Parts of all claims are not negative. -/
theorem part_nonneg (b : VoteBase W.toVData lbar) (hv : W.VoteEq c z a) (hl : ∀ n, NodeLinks (W.full c) z a n) (n : IHist S)
    (j : I) : 0 ≤ xN (W.full c) plain z a n j := by
  refine div_nonneg ?_ (hl n).owned.1.le
  unfold ain
  split
  · exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
  · exact (hv.limits j _).1

/-! ## Owners who never work -/

/-- **An owner who never works doesn't gain from a path that puts more of the levy on claims (PROVED)**, however it plans its claims
anew. Whatever it holds then, it eats no more than it could have eaten with the same claims on the path in force. -/
theorem owner_no_gain (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hv : W.VoteEq c z a) (hl : ∀ n, NodeLinks (W.full c) z a n)
    {i : I} (hi : ∀ n, W.lab i n = 0) (hx : 0 ≤ W.x0 i * W.P.K0) {n : IHist S} {t : IHist S → ℝ}
    (ht : ∀ m, 0 < W.lam m → z m 2 ≤ t m) : ¬ PathGains W c z a i n t := by
  rintro ⟨p, h1, -, h3, η, hη, h4⟩
  have hπ : ∀ m, 0 < (W.house c).π i m := fun m => mul_pos (pow_pos (b.reg.β_pos i) _) (ho.pr_pos m)
  have hle : ∀ m, cN (W.house c) (W.r c (withSplit z t)) (W.y c (withSplit z t)) i p m
      ≤ cN (W.house c) (W.r c z) (W.y c z) i p m := fun m => by
    have e1 : 0 ≤ ain (W.house c) i p m := by
      unfold ain
      rcases (W.house c).tr.par m with _ | j
      · exact hx
      · exact (h1 j).1
    have hK := (hl m).owned.1
    have hY : 0 < yN (W.full c) plain z m := b.mreg.Y_pos (hl m).room hK
    have e2 : 0 ≤ (t m - z m 2) * W.lam m * yN (W.full c) plain z m / kN (W.full c) plain z m := by
      refine div_nonneg (mul_nonneg ?_ hY.le) hK.le
      rcases (ho.lam_nonneg m).eq_or_lt with h | h
      · rw [← h, mul_zero]
      · exact mul_nonneg (sub_nonneg.2 (ht m h)) h.le
    unfold cN
    rw [ret_split, pay_split, hi m]
    have := mul_nonneg e2 e1
    linarith
  have hp : ∀ m, 0 < cN (W.house c) (W.r c z) (W.y c z) i p m := fun m => (h3 m).trans_le (hle m)
  obtain ⟨N, h5, h6⟩ := (h4.and_eventually (hv.best i p h1 hp (η / 2) (half_pos hη))).exists
  have h7 : valN (W.at c (withSplit z t) (W.y c (withSplit z t))) 0 i p N ≤ valN (W.at c z (W.y c z)) 0 i p N := by
    unfold valN
    refine dsum_mono' (fun m => ?_) N
    show (W.house c).π i m * crraE (W.σ i) (cN (W.house c) (W.r c (withSplit z t)) (W.y c (withSplit z t)) i p m)
      ≤ (W.house c).π i m * crraE (W.σ i) (cN (W.house c) (W.r c z) (W.y c z) i p m)
    rw [crraE_eq (h3 m), crraE_eq (hp m)]
    exact mul_le_mul_of_nonneg_left (CompleteLoopTreeRange.crra_mono (by linarith [b.σ_gt_one i])
      (by linarith [b.σ_gt_one i]) (h3 m) (hle m)) (hπ m).le
  linarith

/-! ## Workers who never save -/

/-- **At given numbers `j` does best never to save.** `η` is what a claim is worth to `j` beyond what it eats, while financing is shut and claims can't be
bought. It is zero where financing is open. With it, a unit carried out of any node is worth no more than the unit, where `j` eats its pay everywhere. -/
def Idles (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (j : I) : Prop :=
  ∃ η : IHist S → ℝ, (∀ n, 0 ≤ η n) ∧ (∀ n, W.kap n ≠ 0 → η n = 0) ∧
    ∀ n, ∑ s, (odds W j (ich n s) * W.y c z j (ich n s) ^ (-W.σ j) * W.r c z (ich n s) + η (ich n s) * (1 - W.P.δ))
      ≤ odds W j n * W.y c z j n ^ (-W.σ j) + η n

/-- Whoever is too impatient to save does best not to. -/
theorem idles_of_hasty {j : I} {ε : ℝ} (hε : 0 ≤ ε) (ho : ∀ n, 0 ≤ odds W j n) (h : Hasty W c z j ε) : Idles W c z j :=
  ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, fun n => by
    have h1 := h n
    have h2 := mul_nonneg hε (ho n)
    simp only [zero_mul, add_zero]
    linarith⟩

/-- **Then no plan does better than eating one's pay (PROVED)**, from nothing and within the limits. -/
theorem idle_is_best (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {j : I} (hx : W.x0 j = 0)
    (hy : ∀ n, 0 < W.y c z j n) (hh : Idles W c z j) {f : IHist S → ℝ} (hf : Limits (W.house c) j f)
    (hfc : ∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j f n) (T : ℕ) :
    valN (W.at c z (W.y c z)) 0 j f (T + 1) ≤ valN (W.at c z (W.y c z)) 0 j (fun _ => 0) (T + 1) := by
  obtain ⟨η, h0, h1, h2⟩ := hh
  have hσ : 0 < W.σ j := by linarith [b.σ_gt_one j]
  have hσ1 : W.σ j ≠ 1 := by linarith [b.σ_gt_one j]
  have hπ : ∀ n, 0 < odds W j n := fun n => mul_pos (pow_pos (b.reg.β_pos j) _) (ho.pr_pos n)
  have hain : ∀ n, ain (W.house c) j f n = inn f n := fun n => by
    unfold ain inn
    rw [show (W.house c).tr.par n = ipar n from rfl]
    rcases ipar n with _ | m
    · show W.x0 j * W.P.K0 = 0; rw [hx, zero_mul]
    · rfl
  set u : IHist S → ℝ := fun n => odds W j n * W.y c z j n ^ (-W.σ j) with hu
  have hu0 : ∀ n, 0 < u n := fun n => mul_pos (hπ n) (Real.rpow_pos_of_pos (hy n) _)
  have hg0 : ∀ n, 0 < u n + η n := fun n => by linarith [hu0 n, h0 n]
  have key := carried_loss (g := fun n => u n + η n) (R := fun n => (u n * W.r c z n + η n * (1 - W.P.δ)) / (u n + η n))
    (w := fun _ => 0) (ε := 0) (fun n => (hf n).1) (fun n => by
      rw [mul_zero, add_zero]
      refine le_of_eq_of_le (sum_congr rfl fun s _ => ?_) (h2 n)
      rw [mul_div_cancel₀ _ (hg0 _).ne']) T
  have k1 : 0 ≤ dat T fun n => (u n + η n) * f n := sum_nonneg fun v _ => mul_nonneg (hg0 _).le (hf _).1
  rw [zero_mul, neg_zero] at key
  have k2 : valN (W.at c z (W.y c z)) 0 j f (T + 1) ≤ valN (W.at c z (W.y c z)) 0 j (fun _ => 0) (T + 1)
      + dsum (T + 1) (fun n => (u n + η n) * ((u n * W.r c z n + η n * (1 - W.P.δ)) / (u n + η n) * inn f n - f n)) := by
    unfold valN dsum
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    set n : IHist S := ⟨t, v⟩
    show odds W j n * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j f n)
      ≤ odds W j n * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (fun _ => 0) n) + _
    rw [eats_pay hx, crraE_eq (hfc n), crraE_eq (hy n)]
    have h3 := (crra_supergradient_general hσ hσ1 (hy n)).2 _ (hfc n)
    have h4 : cN (W.house c) (W.r c z) (W.y c z) j f n - W.y c z j n = W.r c z n * inn f n - f n := by
      unfold cN; rw [hain]; ring
    rw [h4] at h3
    have h5 := mul_le_mul_of_nonneg_left h3 (hπ n).le
    have h6 : (u n + η n) * ((u n * W.r c z n + η n * (1 - W.P.δ)) / (u n + η n) * inn f n - f n)
        = u n * (W.r c z n * inn f n - f n) + η n * ((1 - W.P.δ) * inn f n - f n) := by
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ (hg0 n).ne']; ring
    have h7 : 0 ≤ η n * ((1 - W.P.δ) * inn f n - f n) := by
      by_cases hk : W.kap n = 0
      · have := (hf n).2 hk
        rw [hain] at this
        exact mul_nonneg (h0 n) (sub_nonneg.2 this)
      · rw [h1 n hk, zero_mul]
    dsimp only
    rw [h6]
    have e : u n * (W.r c z n * inn f n - f n) = odds W j n * (W.y c z j n ^ (-W.σ j) * (W.r c z n * inn f n - f n)) := mul_assoc _ _ _
    rw [e]
    linarith
  linarith

/-- **A worker who would never save doesn't gain from a path that puts less of the levy on claims (PROVED)**, however it plans
anew. `hh`: at the numbers of the other path it does best never to save. -/
theorem worker_no_gain (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hl : ∀ n, NodeLinks (W.full c) z a n)
    {i : I} (hx : W.x0 i = 0) (hidle : ∀ n, a i n = 0) (hy : ∀ n, 0 < W.y c z i n) {n : IHist S} {t : IHist S → ℝ}
    (ht : ∀ m, 0 < W.lam m → t m ≤ z m 2) (hy' : ∀ m, 0 < W.y c (withSplit z t) i m)  (hh : Idles W c (withSplit z t) i) : ¬ PathGains W c z a i n t := by
  rintro ⟨p, h1, -, h3, η, hη, h4⟩
  have hπ : ∀ m, 0 < (W.house c).π i m := fun m => mul_pos (pow_pos (b.reg.β_pos i) _) (ho.pr_pos m)
  have ha : a i = fun _ => 0 := funext hidle
  have hle : ∀ m, W.y c (withSplit z t) i m ≤ W.y c z i m := fun m => by
    have hY : 0 < yN (W.full c) plain z m := b.mreg.Y_pos (hl m).room (hl m).owned.1
    have hlab : 0 ≤ W.lab i m := (mul_nonneg W.keep.lq_pos.le (b.ℓ_nonneg i)).trans (W.keep.lab_low i m)
    rw [pay_split]
    have : (t m - z m 2) * W.lam m ≤ 0 := by
      rcases (ho.lam_nonneg m).eq_or_lt with h | h
      · rw [← h, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (ht m h)) h.le
    have h7 := mul_nonpos_of_nonneg_of_nonpos hlab (mul_nonpos_of_nonpos_of_nonneg this hY.le)
    linarith
  obtain ⟨N, h5, h6⟩ := (h4.and_eventually (eventually_ge_atTop 1)).exists
  obtain ⟨T, rfl⟩ : ∃ T, N = T + 1 := ⟨N - 1, by omega⟩
  have h7 := idle_is_best b ho hx hy' hh h1 h3 T
  have h9 : valN (W.at c (withSplit z t) (W.y c (withSplit z t))) 0 i (fun _ => 0) (T + 1)
      ≤ valN (W.at c z (W.y c z)) 0 i (a i) (T + 1) := by
    rw [ha]
    unfold valN
    refine dsum_mono' (fun m => ?_) _
    show (W.house c).π i m * crraE (W.σ i) (cN (W.house c) (W.r c (withSplit z t)) (W.y c (withSplit z t)) i (fun _ => 0) m)
      ≤ (W.house c).π i m * crraE (W.σ i) (cN (W.house c) (W.r c z) (W.y c z) i (fun _ => 0) m)
    rw [eats_pay hx, eats_pay hx, crraE_eq (hy' m), crraE_eq (hy m)]
    exact mul_le_mul_of_nonneg_left (CompleteLoopTreeRange.crra_mono (by linarith [b.σ_gt_one i])
      (by linarith [b.σ_gt_one i]) (hy' m) (hle m)) (hπ m).le
  linarith

/-! ## The rule keeps itself -/

/-- **Votes that owners carry keep themselves (PROVED).** At every node the rule in force lets `G` decide. Nobody in `G` ever works. Then the levy
falls on work as far as the ballot allows, at every node where there is one, and the rules keep themselves. No condition on what the others do. -/
theorem owners_keep [Nonempty S] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hv : W.VoteEq c z a)
    (hl : ∀ n, NodeLinks (W.full c) z a n) {G : Finset I} (hG : ∀ i ∈ G, ∀ n, W.lab i n = 0)
    (hdec : ∀ n, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota G) :
    (∀ n, 0 < W.lam n → z n 2 = W.lo n) ∧ KeepsItself W c z a := by
  have hx : ∀ j, 0 ≤ W.x0 j * W.P.K0 := fun j => mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
  have h1 : ∀ n, 0 < W.lam n → z n 2 = W.lo n := fun n hn => by
    by_contra hne
    have h2 : W.lo n < z n 2 := lt_of_le_of_ne (hv.split_mem n).1 (Ne.symm hne)
    refine hv.split_unbeaten n (W.lo n) ⟨le_rfl, (hv.split_mem n).1.trans (hv.split_mem n).2⟩ ⟨G, hdec n, fun i hi => ?_⟩
    refine CoreBrokenPromise.gain_split b ho hv (hl n).owned.1 (hl n).room hn ?_
    have h3 := CoreBrokenPromise.idle_owns hv hx (hG i hi) (hl n).owned.1
    rw [hG i hi n]
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  refine ⟨h1, fun n t ht ⟨H, hH, hg⟩ => ?_⟩
  obtain ⟨i, hiG, hiH⟩ := decisive_meet ((W.rl n).weights_nonneg _ (part_nonneg b hv hl n)) (W.keep.quota b.quota n) (hdec n) hH
  exact owner_no_gain b ho hv hl (hG i hiG) (hx i) (fun m hm => by rw [h1 m hm]; exact (ht m).1.1) (hg i hiH)

/-- **Votes that workers carry keep themselves (PROVED).** At every node the rule in force lets `G` decide. Everybody in `G` works, starts with nothing
and never saves, and would not save under any other split on the ballot either. Then the levy falls on claims as far as the ballot allows, at every
node where there is one, and the rules keep themselves. -/
theorem workers_keep [Nonempty S] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hv : W.VoteEq c z a)
    (hl : ∀ n, NodeLinks (W.full c) z a n) {G : Finset I} (hx : ∀ i ∈ G, W.x0 i = 0) (hℓ : ∀ i ∈ G, 0 < W.ℓ i)
    (hidle : ∀ i ∈ G, ∀ n, a i n = 0)
    (hh : ∀ i ∈ G, ∀ t, (∀ m, t m ∈ Set.Icc (W.lo m) (W.hi m)) → Idles W c (withSplit z t) i)
    (hdec : ∀ n, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota G) :
    (∀ n, 0 < W.lam n → z n 2 = W.hi n) ∧ KeepsItself W c z a := by
  have hlab : ∀ i ∈ G, ∀ n, 0 < W.lab i n := fun i hi n =>
    (mul_pos W.keep.lq_pos (hℓ i hi)).trans_le (W.keep.lab_low i n)
  have h1 : ∀ n, 0 < W.lam n → z n 2 = W.hi n := fun n hn => by
    by_contra hne
    have h2 : z n 2 < W.hi n := lt_of_le_of_ne (hv.split_mem n).2 hne
    refine hv.split_unbeaten n (W.hi n) ⟨(hv.split_mem n).1.trans (hv.split_mem n).2, le_rfl⟩ ⟨G, hdec n, fun i hi => ?_⟩
    refine CoreBrokenPromise.gain_split b ho hv (hl n).owned.1 (hl n).room hn ?_
    have h3 : xN (W.full c) plain z a n i = 0 := by
      refine div_eq_zero_iff.2 (Or.inl ?_)
      unfold ain
      split
      · show W.x0 i * W.P.K0 = 0; rw [hx i hi, zero_mul]
      · exact hidle i hi _
    rw [h3, sub_zero]
    exact mul_pos (sub_pos.2 h2) (hlab i hi n)
  have hpay : ∀ i ∈ G, ∀ t, (∀ m, t m ∈ Set.Icc (W.lo m) (W.hi m)) → ∀ m, 0 < W.y c (withSplit z t) i m := fun i hi t ht m => by
    have hY : 0 < yN (W.full c) plain z m := b.mreg.Y_pos (hl m).room (hl m).owned.1
    refine mul_pos (hlab i hi m) (mul_pos ?_ hY)
    show 0 < W.prod.ω - (1 - t m) * W.lam m
    have h4 : W.tlo ≤ t m := (W.keep.lo_ge m).trans (ht m).1
    have h5 : (1 - t m) * W.lam m ≤ (1 - W.tlo) * lbar :=
      mul_le_mul (by linarith) (ho.lam_le m) (ho.lam_nonneg m) (by linarith [b.tlo_le, b.thi_le_one])
    linarith [b.wage_ok]
  refine ⟨h1, fun n t ht ⟨H, hH, hg⟩ => ?_⟩
  obtain ⟨i, hiG, hiH⟩ := decisive_meet ((W.rl n).weights_nonneg _ (part_nonneg b hv hl n)) (W.keep.quota b.quota n) (hdec n) hH
  refine worker_no_gain b ho hl (hx i hiG) (hidle i hiG) (fun m => mul_pos (hlab i hiG m) (hl m).covers.2)
    (fun m hm => by rw [h1 m hm]; exact (ht m).1.2) (hpay i hiG t fun m => (ht m).1) (hh i hiG t fun m => (ht m).1) (hg i hiH)

end CoreRuleKeepsItself

#print axioms CoreRuleKeepsItself.ret_split
#print axioms CoreRuleKeepsItself.pay_split
#print axioms CoreRuleKeepsItself.decisive_meet
#print axioms CoreRuleKeepsItself.owner_no_gain
#print axioms CoreRuleKeepsItself.idles_of_hasty
#print axioms CoreRuleKeepsItself.idle_is_best
#print axioms CoreRuleKeepsItself.worker_no_gain
#print axioms CoreRuleKeepsItself.owners_keep
#print axioms CoreRuleKeepsItself.workers_keep
