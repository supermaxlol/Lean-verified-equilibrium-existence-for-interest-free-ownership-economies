/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreRuleKeepsItself

/-!
# Sell first, then tax claims

`CoreRuleKeepsItself` shows that a rule keeps itself when owners who never work decide. This file shows why an owner who works is left out there.

## NEGATIVE

- `replan_NEGATIVE`: a yearly economy at rest. Two households do half of the work each. The first holds a part `s` of all claims, from a half to `0.50002`, and votes are by claims. In the core's vote no
  group gains from another split at any one node. And with the plan of claims in force, the first household never eats more under a later levy on claims. Still, the rule does
  **not** keep itself. At every node a group that is decisive gains from this path: the split stays now, and at the next date the whole levy falls on claims. Each member sells
  one ten thousandth of all capital now, before the levy falls on claims, and eats it.

So `x_i ≥ l_i`, a part of all claims at least as large as the part of all work, is not enough for a group to hold on to its own rule. The test at one node (`gain_split`) takes the claims coming in as given. Along a path they are
chosen.

## Why

The levy on claims lowers the return at the next date by the levy's size over capital. At rest patience times the return is one. So a claim carried to that date is worth less than a unit, and selling a little
gains in the first order. What the household loses because `s` is above a half is small when `s` is near a half.

## Limits

- The gain is measured at prices that the voter takes as given. If all sell, prices move, and that isn't counted.
- It is about parts of claims just above the part of work. `CoreGapHolds` shows how far above is enough.
-/

namespace CoreSellFirst

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CrraGeneralSigma CoreRuleKeepsItself CompleteLoopOneOutcome CompleteLoopLongShareWorkers
  CompleteLoopTreeRangeWitness CompleteLoopCapitalRange CompleteLoopVoteMarket
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq)
open CorePriceWhenShut (dsum_at)

/-- The split stays everywhere but at the date after `n`, where the whole levy falls on claims. -/
def laterOn (n m : IHist Unit) : ℝ := by classical exact if m = ich n () then 1 else 0

/-- Sell `e` at `n`, and hold the old claims again a date later. -/
def sellAt (n : IHist Unit) (A e : ℝ) (m : IHist Unit) : ℝ := by classical exact if m = n then A - e else A

theorem next_ne (n : IHist Unit) : ich n () ≠ n := fun h => by
  have h1 : n.1 + 1 = n.1 := congrArg Sigma.fst h
  omega

/-- The numbers: a little is gained now, less is lost at the next date. `x` is the part held, for one unit of capital. -/
theorem sums {x c0 c1 : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + 1 / 50000)) (h0 : c0 = x / 24 + 61 * 73 / 39600)
    (h1 : c1 = c0 + (1 / 2 - x) * (73 / 19800) - (25 / 24 - 73 / 19800) * (1 / 10000)) :
    0 < c1 ∧ 24 / 25 * (1 / c1 - 1 / c0) < 1 / c0 - 1 / (c0 + 1 / 10000) := by
  obtain ⟨a1, a2⟩ := hx
  have b0 : 0 < c0 := by rw [h0]; linarith
  have b1 : 0 < c1 := by rw [h1, h0]; linarith
  refine ⟨b1, ?_⟩
  rw [div_sub_div _ _ b1.ne' b0.ne', div_sub_div _ _ b0.ne' (by linarith), mul_div_assoc', div_lt_div_iff₀ (mul_pos b1 b0) (mul_pos b0 (by linarith))]
  have key : 24 / 25 * (c0 - c1) * (c0 + 1 / 10000) < 1 / 10000 * c1 := by
    have d1 : c0 - c1 ≤ 10388 / 100000000 := by rw [h1]; linarith
    have d2 : (1332 : ℝ) / 10000 ≤ c0 := by rw [h0]; linarith
    have d3 := mul_le_mul_of_nonneg_right d1 (show 0 ≤ 24 / 25 * (c0 + 1 / 10000) + 1 / 10000 by linarith)
    linarith
  have := mul_lt_mul_of_pos_left key b0
  linarith

/-- **Prices of the economy at rest with the levy on work (PROVED).** -/
theorem rest_prices {K q s : ℝ} (hK : 0 < K) (hD : (fixedL (restP K q)).D K = q)
    (hR : 24 / 25 * (33 / 100 * (fixedL (restP K q)).Y q K / K + 23 / 25) = 1)
    (hl : ∀ n, NodeLinks ((restW K q s).full q) (still K q 0) (fun j _ => (restW K q s).x0 j * K) n) :
    (∀ m, (restW K q s).r q (still K q 0) m = 25 / 24) ∧ (∀ m, wgN ((restW K q s).full q) plain (still K q 0) m = 61 * 73 / 19800 * K) ∧
      (∀ m, yN ((restW K q s).full q) plain (still K q 0) m = 73 / 198 * K) ∧ ∀ m, kN ((restW K q s).full q) plain (still K q 0) m = K := by
  set W := restW K q s with hW
  have hcq : capTot W.P = q := by show ∑ _j : Fin 1, q = q; simp
  have hkN : ∀ m, kN (W.full q) plain (still K q 0) m = K := fun m => by unfold kN; split <;> rfl
  have hC : ∀ m, CompleteLoopVoteTree.cap (W.full q) (still K q 0) m = q := fun m => by unfold CompleteLoopVoteTree.cap; split <;> [exact hcq; rfl]
  have eα : W.prod.α = 33 / 100 := by show (twinP q).α = _; norm_num [twinP, scarceP, ordP]
  have eω : W.prod.ω = 62 / 100 := by show 1 - (twinP q).α - (twinP q).γ = _; norm_num [twinP, scarceP, ordP]
  have eδ : W.P.δ = 2 / 25 := by show (twinP q).δ = _; norm_num [twinP, scarceP, ordP]
  have hY : (fixedL (restP K q)).Y q K = 73 / 198 * K := by
    have := hK.ne'
    field_simp at hR ⊢
    linarith
  have hyN : ∀ m, yN (W.full q) plain (still K q 0) m = 73 / 198 * K := fun m => by
    show W.prod.Y (CompleteLoopVoteTree.cap (W.full q) (still K q 0) m) (kN (W.full q) plain (still K q 0) m) = _
    rw [hC, hkN]; exact hY
  -- the return and pay in force
  have hr : ∀ m, W.r q (still K q 0) m = 25 / 24 := fun m => by
    have L := hl m
    have g1 : ¬ 0 < rnN (W.full q) plain (still K q 0) m := fun g => by
      have g2 := L.compute.2.1 g
      rw [hC, hkN] at g2
      exact absurd hD (ne_of_gt g2)
    have g2 := L.compute.1
    have g3 := L.capacity.1
    have g4 := L.capacity.2.1
    rw [topUpN_zero _ _ _ (show (W.full q).topUp = 0 from rfl), add_zero] at g4
    have g5 := CoreOneWhenUnlike.all_ret L
    have g6 : rnN (W.full q) plain (still K q 0) m = 0 := le_antisymm (not_lt.1 g1) g2
    rw [hkN, hyN, eα, eδ, g6, show iN (W.full q) plain (still K q 0) m = 0 by linarith, show still K q 0 m 2 = 0 from rfl] at g5
    refine mul_right_cancel₀ hK.ne' (g5.trans ?_)
    ring
  refine ⟨hr, fun m => ?_, hyN, hkN⟩
  show (W.prod.ω - (1 - 0) * (1 / 100)) * yN (W.full q) plain (still K q 0) m = _
  rw [eω, hyN]; ring

/-- **Where nothing moves, an owner of a little more than its part of the work gains by selling before the levy falls on claims (PROVED).** -/
theorem gains_by_selling {K q s : ℝ} (hK : 0 < K) (hD : (fixedL (restP K q)).D K = q)
    (hR : 24 / 25 * (33 / 100 * (fixedL (restP K q)).Y q K / K + 23 / 25) = 1)
    (hl : ∀ n, NodeLinks ((restW K q s).full q) (still K q 0) (fun j _ => (restW K q s).x0 j * K) n)
    {i : Fin 2} (hx : (restW K q s).x0 i ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + 1 / 50000)) (n : IHist Unit) :
    PathGains (restW K q s) q (still K q 0) (fun j _ => (restW K q s).x0 j * K) i n (laterOn n) ∧
      ∀ m, cN ((restW K q s).house q) ((restW K q s).r q (withSplit (still K q 0) (laterOn n))) ((restW K q s).y q (withSplit (still K q 0) (laterOn n))) i
          (fun _ => (restW K q s).x0 i * K) m
        ≤ cN ((restW K q s).house q) ((restW K q s).r q (still K q 0)) ((restW K q s).y q (still K q 0)) i (fun _ => (restW K q s).x0 i * K) m := by
  classical
  set W := restW K q s with hW
  set x := W.x0 i with hxd
  obtain ⟨hr, hw, hyN, hkN⟩ := rest_prices hK hD hR hl
  have hy : ∀ m, W.y q (still K q 0) i m = 61 * 73 / 39600 * K := fun m => by
    show 1 / 2 * wgN (W.full q) plain (still K q 0) m = _
    rw [hw]; ring
  have hr' : ∀ m, W.r q (withSplit (still K q 0) (laterOn n)) m = 25 / 24 - laterOn n m * (73 / 19800) := fun m => by
    rw [ret_split, hr, hkN, hyN]
    show _ - (laterOn n m - 0) * (1 / 100) * _ / _ = _
    field_simp
    ring
  have hy' : ∀ m, W.y q (withSplit (still K q 0) (laterOn n)) i m = 61 * 73 / 39600 * K + laterOn n m * (73 / 39600) * K := fun m => by
    rw [pay_split, hy, hyN]
    show _ + 1 / 2 * ((laterOn n m - 0) * (1 / 100) * _) = _
    ring
  have hain0 : ∀ m, ain (W.house q) i (fun _ => x * K) m = x * K := fun m => by unfold ain; split <;> rfl
  obtain ⟨a1, a2⟩ := hx
  have ht : ∀ m, laterOn n m = 0 ∨ laterOn n m = 1 := fun m => by unfold laterOn; split_ifs <;> simp
  constructor
  swap
  · intro m
    unfold cN
    rw [hain0, hr', hr, hy', hy]
    rcases ht m with e | e <;> rw [e]
    · linarith
    · have := mul_nonneg (show 0 ≤ x - 1 / 2 by linarith) hK.le
      linarith
  -- the claims that come in when `K / 10000` is sold at `n`
  have hain : ∀ m, ain (W.house q) i (sellAt n (x * K) (K / 10000)) m = if m = ich n () then x * K - K / 10000 else x * K := fun m => by
    unfold ain
    rcases hp : ipar m with _ | p
    · rw [show (W.house q).tr.par m = none from hp, ite_eq_right (by rintro rfl; rw [ipar_ich] at hp; cases hp)]; rfl
    · rw [show (W.house q).tr.par m = some p from hp]
      obtain ⟨⟨⟩, rfl⟩ := ich_of_par hp
      show sellAt n _ _ p = _
      unfold sellAt
      by_cases e : p = n
      · rw [ite_eq_left e, ite_eq_left (by rw [e])]
      · rw [ite_eq_right e, ite_eq_right fun e' => e (Option.some.inj ((ipar_ich p ()).symm.trans ((congrArg ipar e').trans (ipar_ich n ()))))]
  set c0 := x / 24 + 61 * 73 / 39600 with hc0
  set c1 := c0 + (1 / 2 - x) * (73 / 19800) - (25 / 24 - 73 / 19800) * (1 / 10000) with hc1
  obtain ⟨p1, p2⟩ := sums (x := x) ⟨a1, a2⟩ hc0 hc1
  have p0 : 0 < c0 := by rw [hc0]; linarith
  -- the meals
  have old : ∀ m, cN (W.house q) (W.r q (still K q 0)) (W.y q (still K q 0)) i (fun _ => x * K) m = c0 * K := fun m => by
    unfold cN; rw [hain0, hr, hy, hc0]; ring
  have new : ∀ m, cN (W.house q) (W.r q (withSplit (still K q 0) (laterOn n))) (W.y q (withSplit (still K q 0) (laterOn n))) i
      (sellAt n (x * K) (K / 10000)) m = if m = n then (c0 + 1 / 10000) * K else if m = ich n () then c1 * K else c0 * K := fun m => by
    unfold cN
    rw [hain, hr', hy']
    unfold laterOn sellAt
    by_cases e1 : m = n
    · have e2 : m ≠ ich n () := fun e => next_ne n (e.symm.trans e1)
      rw [ite_eq_left e1, ite_eq_left e1, ite_eq_right e2, ite_eq_right e2, hc0]; ring
    · by_cases e2 : m = ich n ()
      · rw [ite_eq_right e1, ite_eq_right e1, ite_eq_left e2, ite_eq_left e2, ite_eq_left e2, hc1, hc0]; ring
      · rw [ite_eq_right e1, ite_eq_right e1, ite_eq_right e2, ite_eq_right e2, ite_eq_right e2, hc0]; ring
  have npos : ∀ m, 0 < cN (W.house q) (W.r q (withSplit (still K q 0) (laterOn n))) (W.y q (withSplit (still K q 0) (laterOn n))) i
      (sellAt n (x * K) (K / 10000)) m := fun m => by
    rw [new]; split_ifs
    · exact mul_pos (by linarith) hK
    · exact mul_pos p1 hK
    · exact mul_pos p0 hK
  have hu : ∀ {c : ℝ}, 0 < c → crraE (W.σ i) (c * K) = 1 - 1 / c / K := fun {c} hc => by
    rw [crraE_eq (mul_pos hc hK)]
    show ((c * K) ^ (1 - (2 : ℝ)) - 1) / (1 - 2) = _
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
    ring
  have hπ : ∀ m, (W.house q).π i m = (24 / 25) ^ m.1 := fun m => by show (24 / 25 : ℝ) ^ m.1 * 1 = _; rw [mul_one]
  have hβn : (0 : ℝ) < (24 / 25) ^ n.1 := by positivity
  set g0 := (24 / 25 : ℝ) ^ n.1 * ((1 / c0 - 1 / (c0 + 1 / 10000)) / K) with hg0
  set g1 := (24 / 25 : ℝ) ^ n.1 * (24 / 25 * (1 / c1 - 1 / c0) / K) with hg1
  refine ⟨sellAt n (x * K) (K / 10000), fun m => ⟨?_, fun hk => absurd (show (1 : ℝ) = 0 from hk) one_ne_zero⟩, fun m hm => ?_, npos, g0 - g1, ?_, ?_⟩
  · unfold sellAt; split_ifs
    · have := mul_le_mul_of_nonneg_right a1 hK.le; linarith
    · exact mul_nonneg (by linarith) hK.le
  · unfold sellAt; rw [ite_eq_right (by rintro rfl; exact hm .refl)]
  · rw [hg0, hg1, ← mul_sub, ← sub_div]
    exact mul_pos hβn (div_pos (by linarith) hK)
  refine (eventually_gt_atTop (n.1 + 1)).frequently.mono fun N hN => le_of_eq ?_
  have e : valN (W.at q (withSplit (still K q 0) (laterOn n)) (W.y q (withSplit (still K q 0) (laterOn n)))) 0 i (sellAt n (x * K) (K / 10000)) N
      = valN (W.at q (still K q 0) (W.y q (still K q 0))) 0 i (fun _ => x * K) N
        + (dsum N (fun m => if m = n then g0 else 0) + dsum N fun m => if m = ich n () then -g1 else 0) := by
    unfold valN dsum
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    set m : IHist Unit := ⟨t, v⟩
    show (W.house q).π i m * crraE (W.σ i) (cN (W.house q) (W.r q (withSplit (still K q 0) (laterOn n)))
        (W.y q (withSplit (still K q 0) (laterOn n))) i (sellAt n (x * K) (K / 10000)) m)
      = (W.house q).π i m * crraE (W.σ i) (cN (W.house q) (W.r q (still K q 0)) (W.y q (still K q 0)) i (fun _ => x * K) m)
        + ((if m = n then g0 else 0) + if m = ich n () then -g1 else 0)
    rw [old, new, hπ, hu p0]
    by_cases e1 : m = n
    · have e2 : m ≠ ich n () := fun e => next_ne n (e.symm.trans e1)
      rw [ite_eq_left e1, ite_eq_left e1, ite_eq_right e2, hu (by linarith), e1, hg0]; ring
    · by_cases e2 : m = ich n ()
      · rw [ite_eq_right e1, ite_eq_right e1, ite_eq_left e2, ite_eq_left e2, hu p1, e2, hg1, show (ich n ()).1 = n.1 + 1 from rfl, pow_succ]; ring
      · rw [ite_eq_right e1, ite_eq_right e1, ite_eq_right e2, ite_eq_right e2, hu p0]; ring
  rw [e, dsum_at (show n.1 < N by omega) _ fun m hm => ite_eq_right hm, dsum_at (n := ich n ()) (show n.1 + 1 < N by omega) _ fun m hm => ite_eq_right hm,
    ite_eq_left rfl, ite_eq_left rfl]
  ring

/-- **Any division from a half on lasts, with the levy on work (PROVED)**, and the core's links hold. -/
theorem rest_votes {K q s : ℝ} (hK : 0 < K) (hq : 0 < q) (hD : (fixedL (restP K q)).D K = q)
    (hR : 24 / 25 * (33 / 100 * (fixedL (restP K q)).Y q K / K + 23 / 25) = 1) (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) :
    VoteBase (restW K q s).toVData (1 / 50) ∧ InfOK (restW K q s) (1 / 50) 0 ∧
      (restW K q s).VoteEq q (still K q 0) (fun j _ => (restW K q s).x0 j * K) ∧
      (∀ n, NodeLinks ((restW K q s).full q) (still K q 0) (fun j _ => (restW K q s).x0 j * K) n) ∧
      ∀ n j, xN ((restW K q s).full q) plain (still K q 0) (fun j _ => (restW K q s).x0 j * K) n j = (restW K q s).x0 j := by
  have b := restW_base (s := s) hK hq ⟨by linarith [hs.1], hs.2⟩
  have ho : InfOK (restW K q s) (1 / 50) 0 := line_ok rfl rfl rfl
  have hcq : capTot (restW K q s).P = q := by show ∑ _j : Fin 1, q = q; simp
  have h := any_division_lasts (W := restW K q s) (c := q) b ho (fun _ => rfl) (l := 1 / 100)
    (fun _ => rfl) rfl (by rw [hcq]; exact hD.le) hcq.ge (fun hd => ?_) (fun j => ?_)
  · rw [hcq] at h
    have hv : (restW K q s).VoteEq q (still K q 0) fun j _ => (restW K q s).x0 j * K := h.1
    have hx : ∀ n j, xN ((restW K q s).full q) plain (still K q 0) (fun j _ => (restW K q s).x0 j * K) n j = (restW K q s).x0 j := h.2
    have hl := CoreOneWhenUnlike.links_when_kept b ho rfl hcq.ge hK hv (fun _ => le_rfl) fun _ => hcq.symm
    exact ⟨b, ho, hv, hl, hx⟩
  · have h1 : (univ.filter fun j => (restW K q s).x0 j < (restW K q s).ℓ j) ⊆ {1} := fun j hj => by
      have h2 := (mem_filter.1 hj).2
      fin_cases j
      · exact absurd h2 (not_lt.2 hs.1)
      · simp
    have h2 := VotingPower.decisive_mono (fun i => (b.x0_nonneg i)) h1 hd
    unfold VotingPower.Decisive VotingPower.weight at h2
    rw [sum_singleton] at h2
    have h3 : 1 / 2 * ∑ j, (![s, 1 - s] : Fin 2 → ℝ) j < (1 - s) := h2
    rw [Fin.sum_univ_two] at h3
    simp at h3
    linarith [hs.1]
  · rw [hcq]
    have eα : (restW K q s).prod.α = 33 / 100 := by
      show (twinP q).α = _; norm_num [twinP, scarceP, ordP]
    have eδ : (restW K q s).P.δ = 2 / 25 := by
      show (twinP q).δ = _; norm_num [twinP, scarceP, ordP]
    rw [eα, eδ]
    show 24 / 25 * ((33 / 100 - 0 * (1 / 100)) * (fixedL (restP K q)).Y q K / K + (1 - 2 / 25)) = 1
    linear_combination hR


/-- `replan_NEGATIVE` at given levels of capital and compute. -/
theorem replan_at {K q : ℝ} (hK : 0 < K) (hq : 0 < q) (hD : (fixedL (restP K q)).D K = q)
    (hR : 24 / 25 * (33 / 100 * (fixedL (restP K q)).Y q K / K + 23 / 25) = 1) : ∀ s ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + 1 / 50000), ∃ z a, (restW K q s).VoteEq q z a ∧
    (∀ n, z n 2 = 0 ∧ xN ((restW K q s).full q) plain z a n 0 = s ∧ (restW K q s).ℓ 0 ≤ s) ∧
    (∀ n m, cN ((restW K q s).house q) ((restW K q s).r q (withSplit z (laterOn n))) ((restW K q s).y q (withSplit z (laterOn n))) 0 (a 0) m
      ≤ cN ((restW K q s).house q) ((restW K q s).r q z) ((restW K q s).y q z) 0 (a 0) m) ∧
    (∀ n, PathFrom (restW K q s) z n (laterOn n) ∧ PathMoves (restW K q s) q z a n (laterOn n)) ∧ ¬ KeepsItself (restW K q s) q z a := by
  classical
  intro s hs
  obtain ⟨b, ho, hv, hl, hx⟩ := rest_votes hK hq hD hR (s := s) ⟨hs.1, by linarith [hs.2]⟩
  have hp : ∀ n, PathFrom (restW K q s) (still K q 0) n (laterOn n) := fun n m => ⟨by
    show laterOn n m ∈ Set.Icc (0 : ℝ) 1
    unfold laterOn; split_ifs <;> norm_num, fun hb => by
    unfold laterOn; rw [ite_eq_right (by rintro rfl; exact hb (.step .refl (ipar_ich n ())))]; rfl⟩
  have hm : ∀ n, PathMoves (restW K q s) q (still K q 0) (fun j _ => (restW K q s).x0 j * K) n (laterOn n) := fun n => by
    refine ⟨univ.filter fun i => 1 / 2 ≤ (restW K q s).x0 i, ?_, fun i hi => (gains_by_selling hK hD hR hl ⟨(mem_filter.1 hi).2, ?_⟩ n).1⟩
    · have e : xN ((restW K q s).full q) plain (still K q 0) (fun j _ => (restW K q s).x0 j * K) n = ![s, 1 - s] := funext (hx n)
      show 1 / 2 * ∑ i, xN ((restW K q s).full q) plain (still K q 0) (fun j _ => (restW K q s).x0 j * K) n i
        < ∑ i ∈ univ.filter fun i => 1 / 2 ≤ (![s, 1 - s] : Fin 2 → ℝ) i, xN ((restW K q s).full q) plain (still K q 0) (fun j _ => (restW K q s).x0 j * K) n i
      rw [e, sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
      show 1 / 2 * (s + (1 - s)) < (if 1 / 2 ≤ s then s else 0) + if 1 / 2 ≤ 1 - s then 1 - s else 0
      rw [ite_eq_left hs.1]
      split_ifs with h1
      · linarith
      · linarith
    · have h1 : (![s, 1 - s] : Fin 2 → ℝ) i ≤ 1 / 2 + 1 / 50000 := by
        fin_cases i
        · exact hs.2
        · show 1 - s ≤ _; linarith [hs.1]
      exact h1
  refine ⟨_, _, hv, fun n => ⟨rfl, hx n 0, hs.1⟩, fun n m => (gains_by_selling hK hD hR hl (i := 0) hs n).2 m, fun n => ⟨hp n, hm n⟩, fun hk => ?_⟩
  exact hk ⟨0, Fin.elim0⟩ _ (hp _) (hm _)

/-- **A rule that no vote at one node changes, and that does not keep itself (NEGATIVE).** Yearly numbers, a levy of 1%, and two households that do half of the work each. The first holds the
part `s` of all claims, from a half to `0.50002`. Votes are by claims and the whole split is on the ballot. The economy is at rest with the levy on work.

1. It is a vote equilibrium of the core: at no node does a decisive group gain from another split there.
2. The first household holds at least its part of the work at every node. With the claims it holds in force, it never eats more when the levy falls on claims at the next date.
3. Still a decisive group gains from that path at every node, because its members sell first. So the rule does not keep itself. -/
theorem replan_NEGATIVE : ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ ∀ s ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + 1 / 50000), ∃ z a, (restW K q s).VoteEq q z a ∧
    (∀ n, z n 2 = 0 ∧ xN ((restW K q s).full q) plain z a n 0 = s ∧ (restW K q s).ℓ 0 ≤ s) ∧
    (∀ n m, cN ((restW K q s).house q) ((restW K q s).r q (withSplit z (laterOn n))) ((restW K q s).y q (withSplit z (laterOn n))) 0 (a 0) m
      ≤ cN ((restW K q s).house q) ((restW K q s).r q z) ((restW K q s).y q z) 0 (a 0) m) ∧
    (∀ n, PathFrom (restW K q s) z n (laterOn n) ∧ PathMoves (restW K q s) q z a n (laterOn n)) ∧ ¬ KeepsItself (restW K q s) q z a := by
  obtain ⟨K, q, hK, hq, hD, hR⟩ := rest_level
  exact ⟨K, q, hK, hq, replan_at hK hq hD hR⟩

end CoreSellFirst

#print axioms CoreSellFirst.next_ne
#print axioms CoreSellFirst.sums
#print axioms CoreSellFirst.rest_prices
#print axioms CoreSellFirst.gains_by_selling
#print axioms CoreSellFirst.rest_votes
#print axioms CoreSellFirst.replan_at
#print axioms CoreSellFirst.replan_NEGATIVE
