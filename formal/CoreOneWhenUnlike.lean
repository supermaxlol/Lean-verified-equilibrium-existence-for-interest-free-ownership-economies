/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreForgetsStart

/-!
# One outcome when people differ
-/

namespace CoreOneWhenUnlike

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopVoteMarket CompleteLoopOneOutcome CompleteLoopOutcomes CrraGeneralSigma CorePriceWhenShut
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par dat dat_succ dat_mono dat_add dat_mul dsum_eq crraE crraE_eq)
open CorePartPrices (eatN)
open CoreForgetsStart (kN_ich)

universe u

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## Who never saves -/

/-- **What saving costs somebody whose pay falls in worth.** `g` is what a unit is worth to them where they eat their pay. If a unit
carried on is worth less by `ε w`, a plan `f` loses that much on every unit it carries. -/
theorem carried_loss {g R w f : IHist S → ℝ} {ε : ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n, ∑ s, g (ich n s) * R (ich n s) + ε * w n ≤ g n) (T : ℕ) :
    dsum (T + 1) (fun n => g n * (R n * inn f n - f n)) + dat T (fun n => g n * f n)
      ≤ -(ε * dsum T fun n => w n * f n) := by
  induction T with
  | zero =>
    rw [dsum_eq, sum_range_one]
    have e : dsum 0 (fun n => w n * f n) = 0 := by rw [dsum_eq, sum_range_zero]
    rw [e, ← dat_add]
    refine le_of_eq ?_
    simp only [mul_zero, neg_zero]
    exact sum_eq_zero fun v _ => by
      have h0 : inn f (⟨0, v⟩ : IHist S) = 0 := by unfold inn ipar; simp
      dsimp only; rw [h0]; ring
  | succ T ih =>
    have e1 : dsum (T + 1 + 1) (fun n => g n * (R n * inn f n - f n))
        = dsum (T + 1) (fun n => g n * (R n * inn f n - f n)) + dat (T + 1) fun n => g n * (R n * inn f n - f n) := by
      rw [dsum_eq, sum_range_succ, ← dsum_eq]
    have e2 : dsum (T + 1) (fun n => w n * f n) = dsum T (fun n => w n * f n) + dat T fun n => w n * f n := by
      rw [dsum_eq, sum_range_succ, ← dsum_eq]
    have e3 : dat (T + 1) (fun n => g n * (R n * inn f n - f n)) + dat (T + 1) (fun n => g n * f n)
        = dat T fun n => (∑ s, g (ich n s) * R (ich n s)) * f n := by
      rw [← dat_add, dat_succ]
      refine sum_congr rfl fun v _ => ?_
      dsimp only
      rw [sum_mul]
      exact sum_congr rfl fun s _ => by rw [inn_ich]; ring
    have e4 : dat T (fun n => (∑ s, g (ich n s) * R (ich n s)) * f n)
        ≤ dat T (fun n => g n * f n) + dat T fun n => -ε * (w n * f n) := by
      rw [← dat_add]
      refine dat_mono fun n _ => ?_
      have := mul_le_mul_of_nonneg_right (h n) (hf n)
      linarith
    rw [dat_mul] at e4
    rw [e1, e2]
    linarith

section Idle

variable {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- The chance of a node, times patience to its date. -/
noncomputable def odds (W : VInf S I κ J) (j : I) (n : IHist S) : ℝ := W.P.β j ^ n.1 * W.pr n

/-- **Too impatient to save**, at the numbers of an outcome: where `j` eats its pay everywhere, a unit carried out of any node is worth
less than the unit, by at least `ε`. -/
def Hasty (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (j : I) (ε : ℝ) : Prop :=
  ∀ n, ∑ s, odds W j (ich n s) * W.y c z j (ich n s) ^ (-W.σ j) * W.r c z (ich n s) + ε * odds W j n
    ≤ odds W j n * W.y c z j n ^ (-W.σ j)

omit [Fintype S] in
/-- Whoever starts with nothing and carries nothing eats its pay. -/
theorem eats_pay {j : I} (hx : W.x0 j = 0) (n : IHist S) :
    cN (W.house c) (W.r c z) (W.y c z) j (fun _ => 0) n = W.y c z j n := by
  have e : ain (W.house c) j (fun _ => 0) n = 0 := by
    unfold ain
    rcases (W.house c).tr.par n with _ | m
    · show W.x0 j * W.P.K0 = 0; rw [hx, zero_mul]
    · rfl
  unfold cN; rw [e]; ring

/-- **Every plan loses to eating one's pay (PROVED)**, by `ε` for each unit it carries. -/
theorem saving_loses (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {j : I} (hx : W.x0 j = 0) {ε : ℝ}
    (hy : ∀ n, 0 < W.y c z j n) (hh : Hasty W c z j ε) {f : IHist S → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hfc : ∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j f n) (T : ℕ) :
    valN (W.at c z (W.y c z)) 0 j f (T + 1) + ε * dsum T (fun n => odds W j n * f n)
      ≤ valN (W.at c z (W.y c z)) 0 j (fun _ => 0) (T + 1) := by
  have hσ : 0 < W.σ j := by linarith [b.σ_gt_one j]
  have hσ1 : W.σ j ≠ 1 := by linarith [b.σ_gt_one j]
  have hπ : ∀ n, 0 < odds W j n := fun n => mul_pos (pow_pos (b.reg.β_pos j) _) (ho.pr_pos n)
  have hval : ∀ q, (∀ m, 0 < cN (W.house c) (W.r c z) (W.y c z) j q m) → ∀ N,
      valN (W.at c z (W.y c z)) 0 j q N = dsum N fun m => odds W j m
        * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j q m) := fun q hq N => dsum_congr fun m _ => by
    show odds W j m * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j q m) = _
    rw [crraE_eq (hq m)]
  have h0c : ∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (fun _ => 0) n := fun n => by rw [eats_pay hx]; exact hy n
  rw [hval f hfc, hval _ h0c]
  have key := carried_loss (g := fun n => odds W j n * W.y c z j n ^ (-W.σ j)) (R := W.r c z) (w := odds W j) hf hh T
  have h1 : 0 ≤ dat T fun n => odds W j n * W.y c z j n ^ (-W.σ j) * f n := sum_nonneg fun v _ =>
    mul_nonneg (mul_nonneg (hπ _).le (Real.rpow_nonneg (hy _).le _)) (hf _)
  have h2 : dsum (T + 1) (fun m => odds W j m * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j f m))
      ≤ dsum (T + 1) (fun m => odds W j m * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (fun _ => 0) m))
        + dsum (T + 1) (fun n => odds W j n * W.y c z j n ^ (-W.σ j) * (W.r c z n * inn f n - f n)) := by
    unfold dsum
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    set n : IHist S := ⟨t, v⟩
    dsimp only
    rw [eats_pay hx]
    have h3 := (crra_supergradient_general hσ hσ1 (hy n)).2 _ (hfc n)
    have h4 : cN (W.house c) (W.r c z) (W.y c z) j f n - W.y c z j n = W.r c z n * inn f n - f n := by
      have e : ain (W.house c) j f n = inn f n := by
        unfold ain inn
        rw [show (W.house c).tr.par n = ipar n from rfl]
        rcases ipar n with _ | m
        · show W.x0 j * W.P.K0 = 0; rw [hx, zero_mul]
        · rfl
      unfold cN; rw [e]; ring
    rw [h4] at h3
    have := mul_le_mul_of_nonneg_left h3 (hπ n).le
    linarith
  linarith

/-- **Who is too impatient and starts with nothing never saves (PROVED)**, in this outcome. -/
theorem never_saves (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a) {j : I} (hx : W.x0 j = 0)
    {ε : ℝ} (hε : 0 < ε) (hy : ∀ n, 0 < W.y c z j n) (hh : Hasty W c z j ε) (n : IHist S) : a j n = 0 := by
  by_contra hne
  have h0 : 0 < a j n := lt_of_le_of_ne (h.limits j n).1 (Ne.symm hne)
  have hπ : ∀ n, 0 < odds W j n := fun n => mul_pos (pow_pos (b.reg.β_pos j) _) (ho.pr_pos n)
  have hg := mul_pos hε (mul_pos (hπ n) h0)
  have hl : Limits (W.house c) j fun _ => 0 := fun m => ⟨le_rfl, fun _ => by
    have e : 0 ≤ ain (W.house c) j (fun _ => 0) m := by
      unfold ain
      rcases (W.house c).tr.par m with _ | i
      · show 0 ≤ W.x0 j * W.P.K0; rw [hx, zero_mul]
      · exact le_rfl
    exact mul_nonneg (show (0 : ℝ) ≤ 1 - W.P.δ by linarith [b.δ_lt_one]) e⟩
  obtain ⟨N, h1, h2⟩ := ((h.best j _ hl (fun m => by rw [eats_pay hx]; exact hy m) (ε * (odds W j n * a j n) / 2)
    (by linarith)).and (eventually_gt_atTop (n.1 + 1))).exists
  obtain ⟨T, rfl⟩ : ∃ T, N = T + 1 := ⟨N - 1, by omega⟩
  have h3 := saving_loses b ho hx hy hh (fun m => (h.limits j m).1) (h.pos j) T
  have h4 : odds W j n * a j n ≤ dsum T fun m => odds W j m * a j m := by
    have hnn : ∀ m, 0 ≤ odds W j m * a j m := fun m => mul_nonneg (hπ m).le (h.limits j m).1
    unfold dsum
    have h5 : ∑ v : Fin n.1 → S, odds W j ⟨n.1, v⟩ * a j ⟨n.1, v⟩
        ≤ ∑ t ∈ range T, ∑ v : Fin t → S, odds W j ⟨t, v⟩ * a j ⟨t, v⟩ :=
      single_le_sum (f := fun t => ∑ v : Fin t → S, odds W j ⟨t, v⟩ * a j ⟨t, v⟩)
        (fun t _ => sum_nonneg fun v _ => hnn _) (mem_range.2 (by omega))
    exact (single_le_sum (f := fun v : Fin n.1 → S => odds W j ⟨n.1, v⟩ * a j ⟨n.1, v⟩)
      (fun v _ => hnn _) (mem_univ n.2)).trans h5
  have h5 := mul_le_mul_of_nonneg_left h4 hε.le
  linarith

/-- **The condition, from bounds on pay and return (PROVED).** Pay stays between `w` and `v`, a claim returns at most `R`, and
patience times `R` times `(v / w) ^ σ` is below one. -/
theorem hasty_of_bounds (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {j : I} {w v R : ℝ} (hw : 0 < w)
    (hy : ∀ n, w ≤ W.y c z j n ∧ W.y c z j n ≤ v) (hR : ∀ n, 0 ≤ W.r c z n ∧ W.r c z n ≤ R) :
    Hasty W c z j (v ^ (-W.σ j) - W.P.β j * R * w ^ (-W.σ j)) := by
  intro n
  have hσ : 0 < W.σ j := by linarith [b.σ_gt_one j]
  have hβ := b.reg.β_pos j
  have hπ : ∀ n, 0 < odds W j n := fun n => mul_pos (pow_pos hβ _) (ho.pr_pos n)
  have h1 : v ^ (-W.σ j) ≤ W.y c z j n ^ (-W.σ j) :=
    Real.rpow_le_rpow_of_nonpos (hw.trans_le (hy n).1) (hy n).2 (by linarith)
  have h2 : ∀ s, odds W j (ich n s) * W.y c z j (ich n s) ^ (-W.σ j) * W.r c z (ich n s)
      ≤ odds W j (ich n s) * (w ^ (-W.σ j) * R) := fun s => by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hπ _).le
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hw (hy _).1 (by linarith)) (hR _).2 (hR _).1
      (Real.rpow_nonneg hw.le _)
  have h3 : ∑ s, odds W j (ich n s) = W.P.β j * odds W j n := by
    unfold odds
    rw [← ho.pr_sum n, mul_sum, mul_sum]
    exact sum_congr rfl fun s _ => by rw [show (ich n s).1 = n.1 + 1 from rfl, pow_succ]; ring
  have h4 := sum_le_sum fun s (_ : s ∈ univ) => h2 s
  rw [← sum_mul, h3] at h4
  have h5 := mul_le_mul_of_nonneg_left h1 (hπ n).le
  linarith

end Idle

/-! ## Two paths, each saved rightly at the margin -/

section Paths

/-- **One path of claims, saved rightly at the margin.** `A` comes into a node and `B` is carried out of it, `C` is eaten, `r` is what a claim pays
beside the part `d` that wear leaves, and `q` is what an old claim is worth to hold. -/
structure Side (σ β fl top d : ℝ) (k : ℕ) (row : IHist S → ℕ) (shut : IHist S → Prop) (p A B C q r : IHist S → ℝ) : Prop where
  next : ∀ n s, A (ich n s) = B n
  eat : ∀ n, fl ≤ C n ∧ C n ≤ top
  price : ∀ n, 1 ≤ q n
  pay : ∀ n, 0 < r n
  euler : ∀ n, p n * (C n ^ (-σ) * q n) = β * ∑ s, p (ich n s) * (C (ich n s) ^ (-σ) * (r (ich n s) + d * q (ich n s)))
  full : ∀ n, q n ≠ 1 → shut n ∧ B n = d * A n
  keep : ∀ n, shut n → B n ≤ d * A n

/-- **What a gap in claims does**: more claims leave more to eat or carry on, and pay less each. -/
structure Gap (κ d : ℝ) (A B C r A' B' C' r' : IHist S → ℝ) : Prop where
  more : ∀ n, A n ≤ A' n → B n + C n + d * (A' n - A n) ≤ B' n + C' n
  less : ∀ n, A n ≤ A' n → (1 + κ * (A' n - A n)) * r' n ≤ r n ∧ (1 + κ * (A' n - A n)) * (r' n + d) ≤ r n + d

variable [Nonempty S] {σ β fl top d κ : ℝ} {k : ℕ} {row : IHist S → ℕ} {shut : IHist S → Prop} {p : IHist S → ℝ}
  {A B C q r A' B' C' q' r' : IHist S → ℝ}

/-- Whoever holds more eats more. -/
theorem eat_le (hσ : 0 < σ) (hβ : 0 < β) (hd : 0 < d) (hd1 : d ≤ 1) (hκ : 0 < κ) (hfl : 0 < fl) (hrow : ∀ n, row n ≤ k)
    (hrs : ∀ n s, shut (ich n s) → row (ich n s) = row n + 1) (hp : ∀ n, 0 < p n)
    (h : Side σ β fl top d k row shut p A B C q r) (h' : Side σ β fl top d k row shut p A' B' C' q' r')
    (g : Gap κ d A B C r A' B' C' r') {n : IHist S} (hA : A n ≤ A' n) : C n ≤ C' n :=
  CoreForgetsStart.order_abs hσ hβ hd hd1 hκ hfl hrow hrs hp h'.pay (fun n => hfl.trans_le (h.eat n).1) (fun n => (h'.eat n).1)
    (fun n => (h.eat n).2) h.price h'.price h.euler h'.euler
    (fun n hn => ⟨by by_contra h2; exact hn (h.full n h2).1, by by_contra h2; exact hn (h'.full n h2).1⟩)
    (fun n s hA => by
      rw [h.next, h'.next]
      have h1 := g.more n hA
      have h2 := mul_nonneg hd.le (sub_nonneg.2 hA)
      linarith)
    (fun n h1 hA => by
      obtain ⟨h2, h3⟩ := h.full n h1
      have h4 := g.more n hA
      have h5 := h'.keep n h2
      linarith)
    (fun n s h1 hA => by
      obtain ⟨h2, h3⟩ := h'.full n h1
      rw [h.next, h'.next, h3]
      linarith [h.keep n h2])
    (fun n hA => (g.less n hA).1) (fun n hA => (g.less n hA).2) hA

/-- Whoever holds more values one more claim less, what an old claim is worth included. -/
theorem worth_le (hσ : 0 < σ) (hβ : 0 < β) (hd : 0 < d) (hd1 : d ≤ 1) (hκ : 0 < κ) (hfl : 0 < fl) (hrow : ∀ n, row n ≤ k)
    (hrs : ∀ n s, shut (ich n s) → row (ich n s) = row n + 1) (hp : ∀ n, 0 < p n)
    (h : Side σ β fl top d k row shut p A B C q r) (h' : Side σ β fl top d k row shut p A' B' C' q' r')
    (g : Gap κ d A B C r A' B' C' r') : ∀ (i : ℕ) (n : IHist S), k ≤ row n + i → A n ≤ A' n →
      C' n ^ (-σ) * q' n ≤ C n ^ (-σ) * q n := by
  have hC : ∀ n, 0 < C n := fun n => hfl.trans_le (h.eat n).1
  have u : ∀ n, 0 < C n ^ (-σ) := fun n => Real.rpow_pos_of_pos (hC n) _
  have hu : ∀ {n}, A n ≤ A' n → C' n ^ (-σ) ≤ C n ^ (-σ) := fun hA =>
    Real.rpow_le_rpow_of_nonpos (hC _) (eat_le hσ hβ hd hd1 hκ hfl hrow hrs hp h h' g hA) (by linarith)
  have easy : ∀ n, q' n = 1 → A n ≤ A' n → C' n ^ (-σ) * q' n ≤ C n ^ (-σ) * q n := fun n h1 hA => by
    rw [h1, mul_one]; exact (hu hA).trans (le_mul_of_one_le_right (u n).le (h.price n))
  -- one step back in time
  have back : ∀ n, q' n ≠ 1 → A n ≤ A' n → (∀ s, q' (ich n s) ≠ 1 → A (ich n s) ≤ A' (ich n s) →
      C' (ich n s) ^ (-σ) * q' (ich n s) ≤ C (ich n s) ^ (-σ) * q (ich n s)) → C' n ^ (-σ) * q' n ≤ C n ^ (-σ) * q n := by
    intro n h1 hA hs
    obtain ⟨h2, h3⟩ := h'.full n h1
    refine le_of_mul_le_mul_left ?_ (hp n)
    rw [h.euler n, h'.euler n]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hp _).le) hβ.le
    have h4 : A (ich n s) ≤ A' (ich n s) := by
      rw [h.next, h'.next, h3]
      exact (h.keep n h2).trans (mul_le_mul_of_nonneg_left hA hd.le)
    have h5 : C' (ich n s) ^ (-σ) * q' (ich n s) ≤ C (ich n s) ^ (-σ) * q (ich n s) := by
      by_cases h6 : q' (ich n s) = 1
      · exact easy _ h6 h4
      · exact hs s h6 h4
    have h6 : r' (ich n s) ≤ r (ich n s) := by
      have h7 := (g.less _ h4).1
      have h8 := mul_nonneg (mul_nonneg hκ.le (sub_nonneg.2 h4)) (h'.pay (ich n s)).le
      linarith
    have h7 := mul_le_mul (hu h4) h6 (h'.pay _).le (u _).le
    have h8 := mul_le_mul_of_nonneg_left h5 hd.le
    linarith
  intro i
  induction i with
  | zero =>
    intro n hi hA
    by_cases h1 : q' n = 1
    · exact easy n h1 hA
    · exact back n h1 hA fun s h2 _ => by
        have := hrs n s (h'.full _ h2).1
        have := hrow (ich n s)
        omega
  | succ i ih =>
    intro n hi hA
    by_cases h1 : q' n = 1
    · exact easy n h1 hA
    · exact back n h1 hA fun s h2 h3 => ih _ (by rw [hrs n s (h'.full _ h2).1]; omega) h3

/-- **Whoever holds more carries more on (PROVED).** -/
theorem next_le (hσ : 0 < σ) (hβ : 0 < β) (hd : 0 < d) (hd1 : d ≤ 1) (hκ : 0 < κ) (hfl : 0 < fl) (hrow : ∀ n, row n ≤ k)
    (hrs : ∀ n s, shut (ich n s) → row (ich n s) = row n + 1) (hp : ∀ n, 0 < p n)
    (h : Side σ β fl top d k row shut p A B C q r) (h' : Side σ β fl top d k row shut p A' B' C' q' r')
    (g : Gap κ d A B C r A' B' C' r') (g' : Gap κ d A' B' C' r' A B C r) {n : IHist S} (hA : A n ≤ A' n) : B n ≤ B' n := by
  by_contra hlt
  push Not at hlt
  have h1 := worth_le hσ hβ hd hd1 hκ hfl hrow hrs hp h h' g k n (Nat.le_add_left _ _) hA
  have h2 : ∀ s, C (ich n s) ^ (-σ) * (r (ich n s) + d * q (ich n s))
      < C' (ich n s) ^ (-σ) * (r' (ich n s) + d * q' (ich n s)) := fun s => by
    have k1 : A' (ich n s) < A (ich n s) := by rw [h.next, h'.next]; exact hlt
    have k2 := eat_le hσ hβ hd hd1 hκ hfl hrow hrs hp h' h g' k1.le
    have k3 := worth_le hσ hβ hd hd1 hκ hfl hrow hrs hp h' h g' k _ (Nat.le_add_left _ _) k1.le
    have hC' : 0 < C' (ich n s) := hfl.trans_le (h'.eat _).1
    have k4 : r (ich n s) < r' (ich n s) := by
      have k5 := (g'.less _ k1.le).1
      have k6 := mul_pos (mul_pos hκ (sub_pos.2 k1)) (h.pay (ich n s))
      linarith
    have k5 := mul_lt_mul_of_pos_left k4 (Real.rpow_pos_of_pos (hfl.trans_le (h.eat (ich n s)).1) (-σ))
    have k6 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hC' k2 (by linarith : -σ ≤ 0)) (h'.pay (ich n s)).le
    have k7 := mul_le_mul_of_nonneg_left k3 hd.le
    linarith
  have h3 := mul_lt_mul_of_pos_left (sum_lt_sum_of_nonempty (univ_nonempty (α := S)) fun s _ =>
    mul_lt_mul_of_pos_left (h2 s) (hp (ich n s))) hβ
  rw [← h.euler n, ← h'.euler n] at h3
  exact absurd (lt_of_mul_lt_mul_left h3 (hp n).le) (not_lt.2 h1)

/-- **Two such paths from one start are one path (PROVED).** -/
theorem one_path (hσ : 0 < σ) (hβ : 0 < β) (hd : 0 < d) (hd1 : d ≤ 1) (hκ : 0 < κ) (hfl : 0 < fl) (hrow : ∀ n, row n ≤ k)
    (hrs : ∀ n s, shut (ich n s) → row (ich n s) = row n + 1) (hp : ∀ n, 0 < p n)
    (h : Side σ β fl top d k row shut p A B C q r) (h' : Side σ β fl top d k row shut p A' B' C' q' r')
    (g : Gap κ d A B C r A' B' C' r') (g' : Gap κ d A' B' C' r' A B C r) (h0 : ∀ n, ipar n = none → A n = A' n) (n : IHist S) :
    A n = A' n ∧ B n = B' n ∧ C n = C' n := by
  have hB : ∀ {n}, A n = A' n → B n = B' n := fun e =>
    le_antisymm (next_le hσ hβ hd hd1 hκ hfl hrow hrs hp h h' g g' e.le) (next_le hσ hβ hd hd1 hκ hfl hrow hrs hp h' h g' g e.ge)
  have hA : A n = A' n := (itree S).induction (fun n => A n = A' n) (fun n hn => h0 n hn) (fun n m hn ih => by
    obtain ⟨s, rfl⟩ := ich_of_par hn
    rw [h.next, h'.next]; exact hB ih) n
  exact ⟨hA, hB hA, le_antisymm (eat_le hσ hβ hd hd1 hκ hfl hrow hrs hp h h' g hA.le)
    (eat_le hσ hβ hd hd1 hκ hfl hrow hrs hp h' h g' hA.ge)⟩

end Paths

/-! ## The economy -/

section Economy

variable {W : VInf S I κ J} {lbar c m0 M cT e : ℝ} {k : ℕ} {z z' : Plan (IHist S)} {a a' : I → IHist S → ℝ}

/-- **An outcome in a band**: a vote equilibrium of the core that keeps the accounts, with capital between `m0` and `M` and compute at least `cT`. -/
structure Out (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (m0 M cT : ℝ) : Prop where
  votes : W.VoteEq c z a
  links : ∀ n, NodeLinks (W.full c) z a n
  band : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M
  cap : ∀ n, cT ≤ z n 1

/-- **The setting**: the core's conditions, a band that holds the start, and a return that falls fast enough with capital. -/
structure Givens (W : VInf S I κ J) (lbar : ℝ) (k : ℕ) (m0 M cT e : ℝ) : Prop where
  base : VoteBase W.toVData lbar
  ok : InfOK W lbar k
  m0_pos : 0 < m0
  cT_pos : 0 < cT
  start : m0 ≤ W.P.K0 ∧ W.P.K0 ≤ M
  room : cT ≤ capTot W.P
  e_nonneg : 0 ≤ e
  falls : Falls W.prod e
  fast : W.prod.γ < (W.prod.α + W.prod.γ - W.thi * lbar) * e

omit [Fintype S] in
/-- What claims return together. -/
theorem all_ret {n : IHist S} (h : NodeLinks (W.full c) z a n) :
    W.r c z n * kN (W.full c) plain z n = (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n
      + (rnN (W.full c) plain z n - iN (W.full c) plain z n) + (1 - W.P.δ) * kN (W.full c) plain z n := by
  show capI (W.full c) plain z n / _ * _ = _
  rw [div_mul_cancel₀ _ h.owned.1.ne']; rfl

namespace Givens

variable (G : Givens W lbar k m0 M cT e)
include G

theorem K_in (h : Out W c z a m0 M cT) (n : IHist S) : m0 ≤ kN (W.full c) plain z n ∧ kN (W.full c) plain z n ≤ M := by
  unfold kN
  rcases (W.full c).tr.par n with _ | p
  · exact G.start
  · exact h.band p

theorem C_in (h : Out W c z a m0 M cT) (n : IHist S) : cT ≤ CompleteLoopVoteTree.cap (W.full c) z n := by
  unfold CompleteLoopVoteTree.cap
  rcases (W.full c).tr.par n with _ | p
  · exact G.room
  · exact h.cap p

/-- One top on what a claim returns. -/
theorem ret_le (h : Out W c z a m0 M cT) (n : IHist S) :
    0 ≤ W.r c z n - (1 - W.P.δ) ∧ W.r c z n ≤ (W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1 := by
  have H := G.base.mreg
  have hC := (h.links n).room
  have hK0 := (h.links n).owned.1
  have hKb := G.K_in h n
  have hY : 0 < yN (W.full c) plain z n := H.Y_pos hC hK0
  have hYt : yN (W.full c) plain z n ≤ W.prod.top M := (H.Y_le_top hC hK0).trans (H.top_mono hK0 hKb.2)
  have g1 : rnN (W.full c) plain z n ≤ W.prod.γ * yN (W.full c) plain z n := rn_le H hC hK0
  have g2 := (h.links n).capacity.1
  have g3 : 0 ≤ z n 2 * W.lam n := mul_nonneg (G.base.tlo_nonneg.trans
    ((W.full c).wide (h.votes.split_mem n)).1) (G.ok.lam_nonneg n)
  have g4 := mul_nonneg g3 hY.le
  have hαγ : 0 < W.prod.α + W.prod.γ := add_pos H.α_pos H.γ_pos
  refine ⟨sub_nonneg.2 (CompleteLoopGroupExit.return_left G.base (h.links n)), ?_⟩
  have g5 := all_ret (h.links n)
  have g6 := mul_le_mul_of_nonneg_left hYt hαγ.le
  have g7 : (W.r c z n - (1 - W.P.δ)) * kN (W.full c) plain z n ≤ (W.prod.α + W.prod.γ) * W.prod.top M := by linarith
  have g8 : W.r c z n - (1 - W.P.δ) ≤ (W.prod.α + W.prod.γ) * W.prod.top M / m0 := by
    rw [← div_le_div_iff_of_pos_right hK0, mul_div_assoc, div_self hK0.ne', mul_one] at g7
    exact g7.trans (div_le_div_of_nonneg_left (mul_nonneg hαγ.le (hY.le.trans hYt)) G.m0_pos hKb.1)
  linarith [G.base.δ_pos]

theorem pay_pos (h : Out W c z a m0 M cT) (n : IHist S) : 0 < W.r c z n - (1 - W.P.δ) := by
  have hK0 := (h.links n).owned.1
  have hY := mul_pos (h.links n).covers.1 (G.base.mreg.Y_pos (h.links n).room hK0)
  have g1 := (h.links n).capacity.2.1
  have g5 := all_ret (h.links n)
  have e1 : (W.prod.α - z n 2 * W.lam n) * W.prod.Y (CompleteLoopVoteTree.cap (W.full c) z n) (kN (W.full c) plain z n)
    = (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n := rfl
  refine pos_of_mul_pos_left (b := kN (W.full c) plain z n) ?_ hK0.le
  have : 0 < (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n := hY
  linarith

/-- Pay for all the work there is stays between two numbers. -/
theorem wage_in (h : Out W c z a m0 M cT) (n : IHist S) :
    (W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0 ≤ wgN (W.full c) plain z n ∧
      wgN (W.full c) plain z n ≤ W.prod.ω * W.prod.top M := by
  have H := G.base.mreg
  have hC := (h.links n).room
  have hK0 := (h.links n).owned.1
  have hKb := G.K_in h n
  have hY : 0 < yN (W.full c) plain z n := H.Y_pos hC hK0
  have hYt : yN (W.full c) plain z n ≤ W.prod.top M := (H.Y_le_top hC hK0).trans (H.top_mono hK0 hKb.2)
  have hYl : W.prod.Y cT m0 ≤ yN (W.full c) plain z n := H.Y_mono G.cT_pos (G.C_in h n) G.m0_pos hKb.1
  obtain ⟨s1, s2⟩ := (W.full c).wide (h.votes.split_mem n)
  have s3 : 0 ≤ 1 - z n 2 := by have := G.base.thi_le_one; have : z n 2 ≤ W.thi := s2; linarith
  have s4 : (1 - z n 2) * W.lam n ≤ (1 - W.tlo) * lbar :=
    mul_le_mul (by have : W.tlo ≤ z n 2 := s1; linarith) (G.ok.lam_le n) (G.ok.lam_nonneg n)
      (by have : W.tlo ≤ z n 2 := s1; linarith)
  have e1 : wgN (W.full c) plain z n = (W.prod.ω - (1 - z n 2) * W.lam n) * yN (W.full c) plain z n := rfl
  rw [e1]
  constructor
  · exact mul_le_mul (by linarith) hYl (H.Y_pos G.cT_pos G.m0_pos).le (by linarith [G.base.wage_ok])
  · have h1 := mul_nonneg (mul_nonneg s3 (G.ok.lam_nonneg n)) hY.le
    have h2 := mul_le_mul_of_nonneg_left hYt H.ω_pos.le
    linarith

/-- **Workers who start with nothing and are impatient enough never save (PROVED)**, in every outcome in the band. The condition is on the
givens: patience, times the highest return, times (highest pay over lowest pay) to the power of curvature, is below one. -/
theorem workers_never_save [W.Plain] (h : Out W c z a m0 M cT) {j : I} (hx : W.x0 j = 0)
    (hβ : W.P.β j * ((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1)
      * (W.prod.ω * W.prod.top M / ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0)) ^ W.σ j < 1) (n : IHist S) :
    a j n = 0 := by
  have hℓ : 0 < W.ℓ j := (G.base.able j).elim id fun h' => absurd h' (by rw [hx]; exact lt_irrefl 0)
  set lo := (W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0 with hlo
  set hi := W.prod.ω * W.prod.top M with hhi
  set R := (W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1 with hR
  have hσ : 0 < W.σ j := by linarith [G.base.σ_gt_one j]
  have hlo0 : 0 < lo := mul_pos (by linarith [G.base.wage_ok]) (G.base.mreg.Y_pos G.cT_pos G.m0_pos)
  have hhi0 : 0 < hi := hlo0.trans_le ((G.wage_in h n).1.trans (G.wage_in h n).2)
  have hy : ∀ n, W.ℓ j * lo ≤ W.y c z j n ∧ W.y c z j n ≤ W.ℓ j * hi := fun n => by
    rw [VInf.Plain.y]
    exact ⟨mul_le_mul_of_nonneg_left (G.wage_in h n).1 hℓ.le, mul_le_mul_of_nonneg_left (G.wage_in h n).2 hℓ.le⟩
  have hw := mul_pos hℓ hlo0
  refine never_saves G.base G.ok h.votes hx ?_ (fun n => hw.trans_le (hy n).1)
    (hasty_of_bounds G.base G.ok hw hy fun n => ⟨by linarith [(G.ret_le h n).1, G.base.δ_lt_one], (G.ret_le h n).2⟩) n
  have h1 : (W.ℓ j * hi) ^ (-W.σ j) * (hi / lo) ^ W.σ j = (W.ℓ j * lo) ^ (-W.σ j) := by
    rw [show W.ℓ j * hi = (W.ℓ j * lo) * (hi / lo) by field_simp, Real.mul_rpow hw.le (div_pos hhi0 hlo0).le, mul_assoc,
      ← Real.rpow_add (div_pos hhi0 hlo0), neg_add_cancel, Real.rpow_zero, mul_one]
  have h2 := mul_lt_mul_of_pos_left hβ (Real.rpow_pos_of_pos (mul_pos hℓ hhi0) (-W.σ j))
  rw [← h1]; linarith

end Givens

/-! ## Those who save -/

/-- **The savers are in proportion among themselves, and nobody else starts with claims.** `P` says who saves. They have one patience and one
curvature, and their labour is in proportion to their first claims. Pure owners are one case. Everybody else may differ in any way. -/
structure Savers (D : VData I κ J) (P : I → Prop) : Prop where
  β : ∀ i j, P i → P j → D.P.β i = D.P.β j
  σ : ∀ i j, P i → P j → D.σ i = D.σ j
  own : ∀ j, P j → 0 < D.x0 j
  ℓ : ∀ i j, P i → P j → D.ℓ i * D.x0 j = D.ℓ j * D.x0 i
  rest : ∀ j, ¬ P j → D.x0 j = 0

/-- **The savers hold everything, each the part they started with (PROVED)**, when nobody else saves. -/
theorem hold_all [W.Plain] {P : I → Prop} (hP : Savers W.toVData P) (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : W.VoteEq c z a) (hidle : ∀ j, ¬ P j → ∀ n, a j n = 0) (j : I) (n : IHist S) : a j n = W.x0 j * z n 0 := by
  classical
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf S I κ J := { D with lam := lam, kap := kap, pr := pr }
  by_cases hj : P j
  · have hx := hP.own j hj
    have h1 : ∀ i, a i n = W.x0 i / W.x0 j * a j n := fun i => by
      by_cases hi : P i
      · refine CompleteLoopLongShare.scaled_ratio b ho h (div_pos (hP.own i hi) hx) ?_ (div_mul_cancel₀ _ hx.ne').symm
          (hP.β i j hi hj) (hP.σ i j hi hj) n
        have := hP.ℓ i j hi hj
        show W.ℓ i = _ * W.ℓ j
        field_simp; linarith
      · rw [hidle i hi n, hP.rest i hi, zero_div, zero_mul]
    have h2 : z n 0 = a j n / W.x0 j := by
      rw [h.clear n, sum_congr rfl fun i _ => h1 i, ← sum_mul, ← sum_div, b.x0_sum]; ring
    rw [h2, mul_div_cancel₀ _ hx.ne']
  · rw [hidle j hj n, hP.rest j hj, zero_mul]

theorem bring_all [W.Plain] {P : I → Prop} (hP : Savers W.toVData P) (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : W.VoteEq c z a) (hidle : ∀ j, ¬ P j → ∀ n, a j n = 0) (j : I) (n : IHist S) :
    ain (W.house c) j (a j) n = W.x0 j * kN (W.full c) plain z n := by
  unfold ain kN
  rcases e0 : ipar n with _ | m
  · rw [show (W.house c).tr.par n = none from e0, show (W.full c).tr.par n = none from e0]; rfl
  · rw [show (W.house c).tr.par n = some m from e0, show (W.full c).tr.par n = some m from e0]
    exact hold_all hP b ho h hidle j m

/-! ### Two outcomes side by side -/

/-- **Two outcomes of one economy** in one band, with the same split of the levy and the same path of compute. -/
structure Pair (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (z' : Plan (IHist S)) (a' : I → IHist S → ℝ)
    (m0 M cT : ℝ) : Prop where
  one : Out W c z a m0 M cT
  two : Out W c z' a' m0 M cT
  split : ∀ n, z n 2 = z' n 2
  path : ∀ n, z n 1 = z' n 1

theorem Pair.swap (h : Pair W c z a z' a' m0 M cT) : Pair W c z' a' z a m0 M cT :=
  ⟨h.two, h.one, fun n => (h.split n).symm, fun n => (h.path n).symm⟩

theorem Pair.cap_same (h : Pair W c z a z' a' m0 M cT) (n : IHist S) :
    CompleteLoopVoteTree.cap (W.full c) z' n = CompleteLoopVoteTree.cap (W.full c) z n := by
  unfold CompleteLoopVoteTree.cap
  rcases (W.full c).tr.par n with _ | p
  · rfl
  · exact (h.path p).symm

theorem Pair.inv_same [Nonempty S] (G : Givens W lbar k m0 M cT e) (h : Pair W c z a z' a' m0 M cT) (n : IHist S) :
    iN (W.full c) plain z' n = iN (W.full c) plain z n := by
  have g1 := h.one.votes.build n
  have g2 := h.two.votes.build n
  unfold capOut at g1 g2
  rw [ite_eq_left (inner_full n)] at g1 g2
  rw [← h.path, g1, h.cap_same] at g2
  have g3 := add_left_cancel g2
  exact ((div_left_inj' (show (W.full c).bc ≠ 0 from G.base.bc_pos.ne')).1 g3).symm

/-- How much the return falls for each unit of capital more, as a part of the return. -/
noncomputable def fall (W : VInf S I κ J) (lbar m0 M cT e : ℝ) : ℝ :=
  W.prod.Y cT m0 / M / M * ((W.prod.α + W.prod.γ - W.thi * lbar) * e - W.prod.γ)
    / ((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1)

theorem Givens.top_ret (G : Givens W lbar k m0 M cT e) :
    0 < M ∧ 0 < (W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1 ∧ 0 < fall W lbar m0 M cT e := by
  have H := G.base.mreg
  have hM : 0 < M := G.m0_pos.trans_le (G.start.1.trans G.start.2)
  have hT : 0 < W.prod.top M := (H.Y_pos G.cT_pos hM).trans_le (H.Y_le_top G.cT_pos hM)
  have hR : 0 < (W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1 := by
    linarith [div_pos (mul_pos (add_pos H.α_pos H.γ_pos) hT) G.m0_pos]
  exact ⟨hM, hR, div_pos (mul_pos (div_pos (div_pos (H.Y_pos G.cT_pos G.m0_pos) hM) hM) (by linarith [G.fast])) hR⟩

variable [Nonempty S]

/-- **More capital, a lower return (PROVED)**, by a named part for each unit. -/
theorem Pair.ret_falls (G : Givens W lbar k m0 M cT e) (h : Pair W c z a z' a' m0 M cT) {n : IHist S}
    (hK : kN (W.full c) plain z n ≤ kN (W.full c) plain z' n) :
    (1 + fall W lbar m0 M cT e * (kN (W.full c) plain z' n - kN (W.full c) plain z n)) * W.r c z' n ≤ W.r c z n := by
  have H := G.base.mreg
  have hC := (h.one.links n).room
  have hK0 := (h.one.links n).owned.1
  have hK1 := (h.two.links n).owned.1
  have hKb := G.K_in h.one n
  have hKb' := G.K_in h.two n
  obtain ⟨hM, hR, hf⟩ := G.top_ret
  have hY1 : 0 < W.prod.Y cT m0 := H.Y_pos G.cT_pos G.m0_pos
  have hlev : z n 2 * W.lam n ≤ W.thi * lbar :=
    mul_le_mul ((W.full c).wide (h.one.votes.split_mem n)).2 (G.ok.lam_le n) (G.ok.lam_nonneg n)
      (G.base.tlo_nonneg.trans G.base.tlo_le)
  set d := (W.prod.α + W.prod.γ - W.thi * lbar) * e - W.prod.γ with hd
  have hd0 : 0 < d := by linarith [G.fast]
  have g1 := return_falls H G.falls (t := z n 2 * W.lam n) (i := iN (W.full c) plain z n) hC hK0 hK
    (by linarith [G.base.cap_ok]) (h.one.links n).capacity.2.1
  have r1 : W.r c z n = ((W.prod.α - z n 2 * W.lam n) * W.prod.Y (CompleteLoopVoteTree.cap (W.full c) z n) (kN (W.full c) plain z n)
      + (W.prod.rn (CompleteLoopVoteTree.cap (W.full c) z n) (kN (W.full c) plain z n) - iN (W.full c) plain z n))
        / kN (W.full c) plain z n + (1 - W.P.δ) := by
    rw [eq_comm, ← mul_left_inj' hK0.ne', all_ret (h.one.links n), add_mul, div_mul_cancel₀ _ hK0.ne']; rfl
  have r2 : W.r c z' n = ((W.prod.α - z n 2 * W.lam n) * W.prod.Y (CompleteLoopVoteTree.cap (W.full c) z n) (kN (W.full c) plain z' n)
      + (W.prod.rn (CompleteLoopVoteTree.cap (W.full c) z n) (kN (W.full c) plain z' n) - iN (W.full c) plain z n))
        / kN (W.full c) plain z' n + (1 - W.P.δ) := by
    rw [eq_comm, ← mul_left_inj' hK1.ne', all_ret (h.two.links n), add_mul, div_mul_cancel₀ _ hK1.ne', ← h.split, h.inv_same G,
      ← h.cap_same]; rfl
  have x1 : W.prod.Y cT m0 / M ≤ W.prod.Y (CompleteLoopVoteTree.cap (W.full c) z n) (kN (W.full c) plain z n) / kN (W.full c) plain z n :=
    div_le_div₀ (H.Y_pos hC hK0).le (H.Y_mono G.cT_pos (G.C_in h.one n) G.m0_pos hKb.1) hK0 hKb.2
  have x2 : (kN (W.full c) plain z' n - kN (W.full c) plain z n) / M
      ≤ 1 - kN (W.full c) plain z n / kN (W.full c) plain z' n := by
    have e1 : 1 - kN (W.full c) plain z n / kN (W.full c) plain z' n
        = (kN (W.full c) plain z' n - kN (W.full c) plain z n) / kN (W.full c) plain z' n := by field_simp
    rw [e1]; exact div_le_div₀ (sub_nonneg.2 hK) le_rfl hK1 hKb'.2
  have x3 : d ≤ (W.prod.α + W.prod.γ - z n 2 * W.lam n) * e - W.prod.γ := by
    have := mul_le_mul_of_nonneg_right (show W.prod.α + W.prod.γ - W.thi * lbar
      ≤ W.prod.α + W.prod.γ - z n 2 * W.lam n by linarith) G.e_nonneg
    linarith
  have y1 := div_pos hY1 hM
  have y2 : 0 ≤ (kN (W.full c) plain z' n - kN (W.full c) plain z n) / M := div_nonneg (sub_nonneg.2 hK) hM.le
  have g2 := mul_le_mul (mul_le_mul x1 x2 y2 (y1.le.trans x1)) x3 hd0.le (mul_nonneg (y1.le.trans x1) (y2.trans x2))
  set R := (W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1 with hRd
  have e5 : fall W lbar m0 M cT e * R = W.prod.Y cT m0 / M / M * d := div_mul_cancel₀ _ hR.ne'
  have e3 : fall W lbar m0 M cT e * (kN (W.full c) plain z' n - kN (W.full c) plain z n) * R
      = W.prod.Y cT m0 / M * ((kN (W.full c) plain z' n - kN (W.full c) plain z n) / M) * d := by
    rw [mul_right_comm, e5]; ring
  have h4 := mul_le_mul_of_nonneg_left (G.ret_le h.two n).2 (mul_nonneg hf.le (sub_nonneg.2 hK))
  rw [← hRd, e3] at h4
  have h5 : W.r c z' n + W.prod.Y cT m0 / M * ((kN (W.full c) plain z' n - kN (W.full c) plain z n) / M) * d ≤ W.r c z n := by
    rw [r1, r2]; linarith
  linarith

/-- More capital makes more, earns compute more and pays work more. -/
theorem Pair.more_made (G : Givens W lbar k m0 M cT e) (h : Pair W c z a z' a' m0 M cT) {n : IHist S}
    (hK : kN (W.full c) plain z n ≤ kN (W.full c) plain z' n) :
    W.r c z n * kN (W.full c) plain z n + (1 - W.P.δ) * (kN (W.full c) plain z' n - kN (W.full c) plain z n)
      ≤ W.r c z' n * kN (W.full c) plain z' n ∧
    wgN (W.full c) plain z n ≤ wgN (W.full c) plain z' n := by
  have H := G.base.mreg
  have hC := (h.one.links n).room
  have hK0 := (h.one.links n).owned.1
  have hY : 0 < W.prod.Y (CompleteLoopVoteTree.cap (W.full c) z n) (kN (W.full c) plain z n) := H.Y_pos hC hK0
  have h1 : W.prod.Y (CompleteLoopVoteTree.cap (W.full c) z n) (kN (W.full c) plain z n)
    ≤ W.prod.Y (CompleteLoopVoteTree.cap (W.full c) z n) (kN (W.full c) plain z' n) := H.Y_mono hC le_rfl hK0 hK
  have h2 := rent_mono H hC hK0 hK
  have e1 : yN (W.full c) plain z' n = W.prod.Y (CompleteLoopVoteTree.cap (W.full c) z n) (kN (W.full c) plain z' n) := by
    rw [← h.cap_same]; rfl
  have e2 : rnN (W.full c) plain z' n = W.prod.rn (CompleteLoopVoteTree.cap (W.full c) z n) (kN (W.full c) plain z' n) := by
    rw [← h.cap_same]; rfl
  have e3 : yN (W.full c) plain z n = W.prod.Y (CompleteLoopVoteTree.cap (W.full c) z n) (kN (W.full c) plain z n) := rfl
  have e4 : rnN (W.full c) plain z n = W.prod.rn (CompleteLoopVoteTree.cap (W.full c) z n) (kN (W.full c) plain z n) := rfl
  have c1 : 0 < W.prod.α - z n 2 * W.lam n := (h.one.links n).covers.1
  constructor
  · rw [all_ret (h.one.links n), all_ret (h.two.links n), ← h.split, h.inv_same G, e1, e2, e3, e4]
    have := mul_le_mul_of_nonneg_left h1 c1.le
    linarith
  · have c2 : 0 < (W.prod.ω - (1 - z n 2) * W.lam n) * yN (W.full c) plain z n := (h.one.links n).covers.2
    rw [e3] at c2
    show (W.prod.ω - (1 - z n 2) * W.lam n) * yN (W.full c) plain z n ≤ (W.prod.ω - (1 - z' n 2) * W.lam n) * yN (W.full c) plain z' n
    rw [← h.split, e1, e3]
    exact mul_le_mul_of_nonneg_left h1 (pos_of_mul_pos_left c2 hY.le).le

omit [Nonempty S] in
/-- One top on what one person eats. -/
theorem Givens.eat_top [W.Plain] (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT) (j : I) (n : IHist S)
    (hain : ain (W.house c) j (a j) n ≤ M) :
    eatN W c z a j n ≤ ((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1) * M + W.prod.ω * W.prod.top M := by
  have h1 := (h.votes.limits j n).1
  have h2 := G.ret_le h n
  have h3 := G.wage_in h n
  have h4 : W.ℓ j ≤ 1 := by
    rw [← G.base.ℓ_sum]; exact single_le_sum (fun i _ => G.base.ℓ_nonneg i) (mem_univ j)
  have h5 := (h.links n).covers.2.le
  have h6 : W.y c z j n ≤ W.prod.ω * W.prod.top M := by
    rw [VInf.Plain.y]
    exact (mul_le_of_le_one_left h5 h4).trans h3.2
  have h7 := mul_le_mul_of_nonneg_left hain (show 0 ≤ W.r c z n by linarith [h2.1, G.base.δ_lt_one])
  have h8 := mul_le_mul_of_nonneg_right h2.2 (show 0 ≤ M from G.top_ret.1.le)
  show W.r c z n * ain (W.house c) j (a j) n + W.y c z j n - a j n ≤ _
  linarith

omit [Nonempty S] in
/-- **Somebody who holds claims all the time saves rightly at the margin (PROVED)**, through closures, in the form of `Side`. -/
theorem side_of_holder [W.Plain] (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT) {j : I} (ha : ∀ n, 0 < a j n)
    {fl : ℝ} (hfl : ∀ n, fl ≤ eatN W c z a j n) (hain : ∀ n, ain (W.house c) j (a j) n ≤ M) :
    Side (W.σ j) (W.P.β j) fl (((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1) * M + W.prod.ω * W.prod.top M) (1 - W.P.δ) k
      (row (itree S) W.kap) (fun n => W.kap n = 0) W.pr (ain (W.house c) j (a j)) (a j) (eatN W c z a j)
      (claimPrice W c z a k j) (fun n => W.r c z n - (1 - W.P.δ)) where
  next := fun n s => CoreReads.ain_next (ipar_ich n s) j (a j)
  eat := fun n => ⟨hfl n, G.eat_top h j n (hain n)⟩
  price := fun n => (price_is_mean G.base G.ok h.votes ha n).2
  pay := G.pay_pos h
  euler := fun n => by
    have h1 := wt_mean G.ok h.votes j (claimPrice W c z a k j) n
    rw [← (price_is_mean G.base G.ok h.votes ha n).1] at h1
    have hβ := pow_pos (G.base.reg.β_pos j) n.1
    unfold wt paysAt at h1
    refine mul_left_cancel₀ hβ.ne' ?_
    rw [mul_sum, mul_sum]
    calc _ = _ := by ring
      _ = _ := h1
      _ = _ := sum_congr rfl fun s _ => by rw [show (ich n s).1 = n.1 + 1 from rfl, pow_succ]; ring
  full := fun n h1 => by
    have h2 : Full W c a j n := by by_contra h2; exact h1 ((claim_fix G.ok j n).2 h2)
    exact h2
  keep := fun n hs => (h.votes.limits j n).2 hs

omit [Fintype S] [Nonempty S] in
theorem row_shut (kap : IHist S → ℝ) (n : IHist S) (s : S) (hs : kap (ich n s) = 0) :
    row (itree S) kap (ich n s) = row (itree S) kap n + 1 := by
  rw [row_eq, ite_eq_right (by rw [hs]; exact zero_ne_one)]
  unfold rowBefore; rw [show (itree S).par (ich n s) = some n from ipar_ich n s]

/-- **One outcome when only the savers save (PROVED).** Two outcomes with the same split and the same path of compute, in one band. The savers are in
proportion among themselves, and nobody else carries claims in either. Then claims, capital and what everybody eats are the same at every node. -/
theorem one_outcome_savers [W.Plain] {P : I → Prop} (hP : Savers W.toVData P) (G : Givens W lbar k m0 M cT e)
    (h : Pair W c z a z' a' m0 M cT) (hi : ∀ j, ¬ P j → ∀ n, a j n = 0) (hi' : ∀ j, ¬ P j → ∀ n, a' j n = 0)
    {i : I} (hPi : P i) {fl : ℝ} (hfl0 : 0 < fl) (hfl : ∀ n, fl ≤ eatN W c z a i n) (hfl' : ∀ n, fl ≤ eatN W c z' a' i n) :
    a = a' ∧ (∀ n, z n 0 = z' n 0) ∧ ∀ j n, eatN W c z a j n = eatN W c z' a' j n := by
  have hx := hP.own i hPi
  have hx1 : W.x0 i ≤ 1 := by
    rw [← G.base.x0_sum]; exact single_le_sum (fun j _ => G.base.x0_nonneg j) (mem_univ i)
  obtain ⟨hM, -, hf⟩ := G.top_ret
  have b1 := hold_all hP G.base G.ok h.one.votes hi
  have b2 := hold_all hP G.base G.ok h.two.votes hi'
  have d1 := bring_all hP G.base G.ok h.one.votes hi
  have d2 := bring_all hP G.base G.ok h.two.votes hi'
  have mk : ∀ {z : Plan (IHist S)} {a : I → IHist S → ℝ}, Out W c z a m0 M cT → (∀ j n, a j n = W.x0 j * z n 0) →
      (∀ j n, ain (W.house c) j (a j) n = W.x0 j * kN (W.full c) plain z n) → (∀ n, fl ≤ eatN W c z a i n) → _ :=
    fun {z a} o b d f => side_of_holder G o (j := i) (fun n => by rw [b]; exact mul_pos hx (G.m0_pos.trans_le (o.band n).1)) f
      (fun n => by rw [d]; exact (mul_le_of_le_one_left (o.links n).owned.1.le hx1).trans (G.K_in o n).2)
  have s1 := mk h.one b1 d1 hfl
  have s2 := mk h.two b2 d2 hfl'
  have gap : ∀ {z z' : Plan (IHist S)} {a a' : I → IHist S → ℝ}, Pair W c z a z' a' m0 M cT →
      (∀ j n, ain (W.house c) j (a j) n = W.x0 j * kN (W.full c) plain z n) →
      (∀ j n, ain (W.house c) j (a' j) n = W.x0 j * kN (W.full c) plain z' n) →
      Gap (fall W lbar m0 M cT e / W.x0 i) (1 - W.P.δ) (ain (W.house c) i (a i)) (a i) (eatN W c z a i)
        (fun n => W.r c z n - (1 - W.P.δ)) (ain (W.house c) i (a' i)) (a' i) (eatN W c z' a' i)
        (fun n => W.r c z' n - (1 - W.P.δ)) := fun {z z' a a'} h d d' => by
    have hd0 : 0 < 1 - W.P.δ := by linarith [G.base.δ_lt_one]
    refine ⟨fun n hA => ?_, fun n hA => ?_⟩
    · rw [d, d'] at hA ⊢
      obtain ⟨k1, k2⟩ := h.more_made G (le_of_mul_le_mul_left hA hx)
      have k3 := mul_le_mul_of_nonneg_left k1 hx.le
      have k4 := mul_le_mul_of_nonneg_left k2 (G.base.ℓ_nonneg i)
      show a i n + (W.r c z n * ain (W.house c) i (a i) n + W.y c z i n - a i n) + _
        ≤ a' i n + (W.r c z' n * ain (W.house c) i (a' i) n + W.y c z' i n - a' i n)
      rw [d, d', VInf.Plain.y, VInf.Plain.y]
      linarith
    · rw [d, d'] at hA ⊢
      have hK := le_of_mul_le_mul_left hA hx
      have k1 := h.ret_falls G hK
      have e1 : fall W lbar m0 M cT e / W.x0 i * (W.x0 i * kN (W.full c) plain z' n - W.x0 i * kN (W.full c) plain z n)
          = fall W lbar m0 M cT e * (kN (W.full c) plain z' n - kN (W.full c) plain z n) := by field_simp
      rw [e1]
      have k2 := mul_nonneg (mul_nonneg hf.le (sub_nonneg.2 hK)) hd0.le
      constructor
      · linarith
      · simp only [sub_add_cancel]; exact k1
  have key := one_path (row := row (itree S) W.kap) (shut := fun n => W.kap n = 0) (by linarith [G.base.σ_gt_one i])
    (G.base.reg.β_pos i) (by linarith [G.base.δ_lt_one]) (by linarith [G.base.δ_pos]) (div_pos hf hx) hfl0 G.ok.rows
    (row_shut W.kap) G.ok.pr_pos s1 s2 (gap h d1 d2) (gap h.swap d2 d1)
    (fun n hn => by rw [CoreReads.ain_root hn, CoreReads.ain_root hn])
  have hz : ∀ n, z n 0 = z' n 0 := fun n => by
    have := (key n).2.1
    rw [b1, b2] at this
    exact mul_left_cancel₀ hx.ne' this
  have hKs : ∀ n, kN (W.full c) plain z n = kN (W.full c) plain z' n := fun n => by
    have := (key n).1
    rw [d1, d2] at this
    exact mul_left_cancel₀ hx.ne' this
  refine ⟨funext fun j => funext fun n => by rw [b1, b2, hz], hz, fun j n => ?_⟩
  have k1 := (h.more_made G (hKs n).le).2
  have k2 := (h.swap.more_made G (hKs n).ge).2
  have k3 : W.r c z n = W.r c z' n := by
    have j1 := (h.more_made G (hKs n).le).1
    have j2 := (h.swap.more_made G (hKs n).ge).1
    rw [hKs n] at j1 j2
    exact mul_right_cancel₀ (h.two.links n).owned.1.ne' (by linarith)
  show W.r c z n * ain (W.house c) j (a j) n + W.y c z j n - a j n = W.r c z' n * ain (W.house c) j (a' j) n + W.y c z' j n - a' j n
  rw [d1, d2, b1, b2, hz, hKs, k3, VInf.Plain.y, VInf.Plain.y, le_antisymm k1 k2]

end Economy

end CoreOneWhenUnlike
