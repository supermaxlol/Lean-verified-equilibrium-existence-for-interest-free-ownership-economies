/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreForgetsStart
import CompleteLoopLongShareWorkers

/-!
# One outcome when people differ

`CompleteLoopOneOutcome` and `CoreForgetsStart` prove one outcome when everybody is in proportion: one patience, one curvature, and claims in
proportion to labour. Here people differ. Some own and some work, or claims are divided in any way.

## PROVED

- `one_outcome_owners_workers`, the main result. Real risk, votes, and cuts that shut financing. The owners are in proportion among themselves.
  Everybody else starts with no claims and is impatient enough: patience, times the highest return, times (highest pay over lowest pay) to the power
  of curvature, is below one. Then two outcomes in one band of capital, with the same split of the levy and the same path of compute, are the same
  outcome. Claims, capital and what everybody eats agree at every node, and the workers never save. The conditions on people and technology are
  all on what is given.
- `never_saves`, `Givens.workers_never_save`: the reason the workers hold nothing. It is derived, not assumed.
- `one_outcome_savers`: the same when it is only known that nobody but the savers carries claims.
- `exactly_one`: one owner who also works, workers, compute that is never short and does not wear out, and a fixed split. There is a floor
  under capital that does not depend on how patient the workers are. If they meet the condition at that floor, an outcome above it **exists** and is
  the **only** one.
- `one_outcome_any_division`: a certain future, open financing, one patience and one curvature, and any division of claims and labour. Of the outcomes
  in which **everybody holds claims at every date**, there is at most one for each split and path of compute in a band.
- `owner_worker_witness`, `any_division_witness`: examples that meet every condition, and the outcome itself. The numbers are yearly, except the
  worker's patience in the first, which is some number above zero.

## How

`one_path` compares two paths of capital by one saver's worth of a claim. If one path has less capital at some date, that gap can only grow, and it
passes every bound. `side_of_holder` gives that saver when owners save, and `side_of_all` when all hold claims. Workers who never save are compared
with the plan of never saving, over all dates at once (`carried_loss`), so nothing is assumed about the date at which they would stop.

## Limits

- "Everybody holds claims at every date" is asked of **both** outcomes in `one_outcome_any_division`. A second outcome in which somebody runs out of
  claims is **not** ruled out.
- The split of the levy and the path of compute are the same in both outcomes by hypothesis. Different splits give different outcomes
  (`CompleteLoopOneOutcome`). In `exactly_one` both follow from the givens.
- `exactly_one` counts the outcomes that keep capital above the floor. The floor comes from the existence proof and has no formula here. An outcome
  that falls below it is not ruled out.
- The condition on the workers is enough, not needed. In the witness their patience is some number above zero, and it can be very small.
- The return has to fall fast enough with capital, as in `CoreForgetsStart`.

## OPEN

- Real risk where some people hold claims at some nodes and none at others, as patient workers do who save against bad years.
- Whether people who differ can give two outcomes **with the same path of compute**. No example is known here. When the vote settles the path they can (`CoreTwoAnswersForever`).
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
  /-- only the rent pays for compute here -/
  rent_only : W.topUp = 0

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

omit G in
theorem pay_pos (h : Out W c z a m0 M cT) (n : IHist S) : 0 < W.r c z n - (1 - W.P.δ) := by
  have hK0 := (h.links n).owned.1
  have g1 : 0 < (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n + (rnN (W.full c) plain z n - iN (W.full c) plain z n) := (h.links n).pays
  have g5 := all_ret (h.links n)
  refine pos_of_mul_pos_left (b := kN (W.full c) plain z n) ?_ hK0.le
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

omit G in
/-- **The condition on patience, from the two bounds (PROVED).** -/
theorem impatient (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {j : I} {lo hi R : ℝ} (hℓ : 0 < W.ℓ j) (hlo0 : 0 < lo)
    (hhi0 : 0 < hi) (hy : ∀ n, W.ℓ j * lo ≤ W.y c z j n ∧ W.y c z j n ≤ W.ℓ j * hi)
    (hr : ∀ n, 0 ≤ W.r c z n - (1 - W.P.δ) ∧ W.r c z n ≤ R) (hβ : W.P.β j * R * (hi / lo) ^ W.σ j < 1) :
    (∀ n, 0 < W.y c z j n) ∧ ∃ ε > 0, Hasty W c z j ε := by
  have hw := mul_pos hℓ hlo0
  refine ⟨fun n => hw.trans_le (hy n).1, _, ?_,
    hasty_of_bounds b ho hw hy fun n => ⟨by linarith [(hr n).1, b.δ_lt_one], (hr n).2⟩⟩
  have h1 : (W.ℓ j * hi) ^ (-W.σ j) * (hi / lo) ^ W.σ j = (W.ℓ j * lo) ^ (-W.σ j) := by
    rw [show W.ℓ j * hi = (W.ℓ j * lo) * (hi / lo) by field_simp, Real.mul_rpow hw.le (div_pos hhi0 hlo0).le, mul_assoc,
      ← Real.rpow_add (div_pos hhi0 hlo0), neg_add_cancel, Real.rpow_zero, mul_one]
  have h2 := mul_lt_mul_of_pos_left hβ (Real.rpow_pos_of_pos (mul_pos hℓ hhi0) (-W.σ j))
  rw [← h1]; linarith

/-- The lowest and the highest pay are positive. -/
theorem pay_bounds : 0 < (W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0 ∧ 0 < W.prod.ω * W.prod.top M := by
  have H := G.base.mreg
  have h1 := H.Y_pos G.cT_pos G.m0_pos
  exact ⟨mul_pos (by linarith [G.base.wage_ok]) h1, mul_pos H.ω_pos (h1.trans_le
    ((H.Y_le_top G.cT_pos G.m0_pos).trans (H.top_mono G.m0_pos (G.start.1.trans G.start.2))))⟩

/-- **Workers who start with nothing and are impatient enough never save (PROVED)**, in every outcome in the band. The condition is on the
givens: patience, times the highest return, times (highest pay over lowest pay) to the power of curvature, is below one. -/
theorem workers_never_save [W.Plain] (h : Out W c z a m0 M cT) {j : I} (hx : W.x0 j = 0)
    (hβ : W.P.β j * ((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1)
      * (W.prod.ω * W.prod.top M / ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0)) ^ W.σ j < 1) (n : IHist S) :
    a j n = 0 := by
  have hℓ : 0 < W.ℓ j := (G.base.able j).elim id fun h' => absurd h' (by rw [hx]; exact lt_irrefl 0)
  obtain ⟨h1, ε, h2, h3⟩ := impatient (c := c) (z := z) G.base G.ok hℓ G.pay_bounds.1 G.pay_bounds.2 (fun n => by
    rw [VInf.Plain.y]
    exact ⟨mul_le_mul_of_nonneg_left (G.wage_in h n).1 hℓ.le, mul_le_mul_of_nonneg_left (G.wage_in h n).2 hℓ.le⟩) (G.ret_le h) hβ
  exact never_saves G.base G.ok h.votes hx h2 h1 h3 n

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
    (by linarith [G.base.cap_ok]) ((h.one.links n).capacity.2.1.trans_eq (by rw [topUpN_zero _ _ _ G.rent_only, add_zero]; rfl))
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

/-- The same capital pays the same. -/
theorem Pair.same_nums (G : Givens W lbar k m0 M cT e) (h : Pair W c z a z' a' m0 M cT) {n : IHist S}
    (hK : kN (W.full c) plain z n = kN (W.full c) plain z' n) :
    W.r c z n = W.r c z' n ∧ wgN (W.full c) plain z n = wgN (W.full c) plain z' n := by
  obtain ⟨j1, k1⟩ := h.more_made G hK.le
  obtain ⟨j2, k2⟩ := h.swap.more_made G hK.ge
  rw [hK] at j1 j2
  exact ⟨mul_right_cancel₀ (h.two.links n).owned.1.ne' (by linarith), le_antisymm k1 k2⟩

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
  pay := Givens.pay_pos h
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
  obtain ⟨k3, k4⟩ := h.same_nums G (hKs n)
  show W.r c z n * ain (W.house c) j (a j) n + W.y c z j n - a j n = W.r c z' n * ain (W.house c) j (a' j) n + W.y c z' j n - a' j n
  rw [d1, d2, b1, b2, hz, hKs, k3, VInf.Plain.y, VInf.Plain.y, k4]

/-! ### A floor under what a saver eats -/

omit [Nonempty S] in
/-- **A floor from any other plan (PROVED).** If from `n` on another plan costs at most `X` in the units of `x ^ (1 - σ)`, the plan in force eats
at `n` at least what `X` allows. -/
theorem floor_by_plan (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a) {j : I} {n : IHist S}
    {p : IHist S → ℝ} (hl : Limits (W.house c) j p) (hp : ∀ m, 0 < cN (W.house c) (W.r c z) (W.y c z) j p m)
    (hout : ∀ m, ¬ Below (itree S) n m → cN (W.house c) (W.r c z) (W.y c z) j p m = eatN W c z a j m) {X : ℝ}
    (hX : ∀ N, CompleteLoopAmendForever.subsum n N (fun m => odds W j m * cN (W.house c) (W.r c z) (W.y c z) j p m ^ (1 - W.σ j))
      ≤ odds W j n * X) : eatN W c z a j n ^ (1 - W.σ j) ≤ X := by
  classical
  set σ := W.σ j with hσd
  have hs : 0 < σ - 1 := by linarith [b.σ_gt_one j]
  have hπ : ∀ m, 0 < odds W j m := fun m => mul_pos (pow_pos (b.reg.β_pos j) _) (ho.pr_pos m)
  set ca := eatN W c z a j with hca
  have hcap : ∀ m, 0 < ca m := h.pos j
  set cp := cN (W.house c) (W.r c z) (W.y c z) j p with hcp
  have hcr : ∀ x, (σ - 1) * crraUtility σ x = 1 - x ^ (1 - σ) := fun x => by
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub, mul_div_cancel₀ _ hs.ne']
  have hval : ∀ q, (∀ m, 0 < cN (W.house c) (W.r c z) (W.y c z) j q m) → ∀ N,
      valN (W.at c z (W.y c z)) 0 j q N = dsum N fun m => odds W j m
        * crraUtility σ (cN (W.house c) (W.r c z) (W.y c z) j q m) := fun q hq N => dsum_congr fun m _ => by
    show odds W j m * crraE σ (cN (W.house c) (W.r c z) (W.y c z) j q m) = _
    rw [crraE_eq (hq m)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, h1, h2⟩ := ((h.best j p hl hp (ε * odds W j n / (σ - 1))
    (div_pos (mul_pos hε (hπ n)) hs)).and (eventually_gt_atTop n.1)).exists
  rw [hval p hp, hval (a j) hcap] at h1
  have h1 : dsum N (fun m => odds W j m * crraUtility σ (cp m))
      ≤ dsum N (fun m => odds W j m * crraUtility σ (ca m)) + ε * odds W j n / (σ - 1) := h1
  have h3 : dsum N (fun m => if m = n then odds W j n * ca n ^ (1 - σ) else 0)
      ≤ dsum N (fun m => if Below (itree S) n m then odds W j m * cp m ^ (1 - σ) else 0)
        + (σ - 1) * (dsum N (fun m => odds W j m * crraUtility σ (cp m)) - dsum N fun m => odds W j m * crraUtility σ (ca m)) := by
    have e : (σ - 1) * (dsum N (fun m => odds W j m * crraUtility σ (cp m)) - dsum N fun m => odds W j m * crraUtility σ (ca m))
        = dsum N fun m => odds W j m * (ca m ^ (1 - σ) - cp m ^ (1 - σ)) := by
      unfold dsum
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      have e1 := hcr (cp ⟨t, v⟩)
      have e2 := hcr (ca ⟨t, v⟩)
      calc _ = odds W j ⟨t, v⟩ * ((σ - 1) * crraUtility σ (cp ⟨t, v⟩) - (σ - 1) * crraUtility σ (ca ⟨t, v⟩)) := by ring
        _ = _ := by rw [e1, e2]; ring
    rw [e]
    unfold dsum
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    set m : IHist S := ⟨t, v⟩
    dsimp only
    have h6 := mul_pos (hπ m) (Real.rpow_pos_of_pos (hcap m) (1 - σ))
    by_cases hb : Below (itree S) n m
    · rw [ite_eq_left hb]
      split_ifs with hmn
      · rw [← hmn]; linarith
      · linarith
    · have hmn : m ≠ n := fun h => hb (h ▸ .refl)
      rw [ite_eq_right hb, ite_eq_right hmn, hout m hb]; simp [hca]
  have e : dsum N (fun m => if m = n then odds W j n * ca n ^ (1 - σ) else 0) = odds W j n * ca n ^ (1 - σ) := by
    rw [dsum_at h2 _ fun m hm => ite_eq_right hm, ite_eq_left rfl]
  rw [e] at h3
  have h4 := hX N
  unfold CompleteLoopAmendForever.subsum at h4
  have h5 : (σ - 1) * (dsum N (fun m => odds W j m * crraUtility σ (cp m)) - dsum N fun m => odds W j m * crraUtility σ (ca m))
      ≤ ε * odds W j n := by
    have h10 : dsum N (fun m => odds W j m * crraUtility σ (cp m)) - dsum N (fun m => odds W j m * crraUtility σ (ca m))
        ≤ ε * odds W j n / (σ - 1) := by linarith [h1]
    have h11 := mul_le_mul_of_nonneg_left h10 hs.le
    rwa [mul_div_cancel₀ _ hs.ne'] at h11
  refine le_of_mul_le_mul_left ?_ (hπ n)
  linarith

omit [Fintype S] [Nonempty S] in
theorem below_up {n m i : IHist S} (h : Below (itree S) n m) (hne : m ≠ n) (hi : ipar m = some i) : Below (itree S) n i := by
  cases h with
  | refl => exact absurd rfl hne
  | step h1 h2 => rw [show ipar m = some _ from h2] at hi; cases hi; exact h1

omit [Nonempty S] in
/-- **An owner who never works eats at least a fixed part of what it holds (PROVED)**, in every outcome, when `β (1 - δ) ^ (1 - σ) < 1`. Otherwise it
would do better to eat a small part of its claims at each date, whatever comes, closures included. -/
theorem owner_floor [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {j : I}
    (hj : W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) : ∃ g > 0, ∀ {z : Plan (IHist S)} {a : I → IHist S → ℝ}, W.VoteEq c z a →
      (∀ n, 1 - W.P.δ ≤ W.r c z n) → (∀ n, 0 ≤ W.y c z j n) → (∀ n, 0 < ain (W.house c) j (a j) n) → ∀ n,
      g * ain (W.house c) j (a j) n ≤ eatN W c z a j n := by
  classical
  set σ := W.σ j with hσd
  set β := W.P.β j with hβd
  set d := 1 - W.P.δ with hdd
  have hσ1 : 1 < σ := b.σ_gt_one j
  have hβ : 0 < β := b.reg.β_pos j
  have hd : 0 < d := by linarith [b.δ_lt_one]
  -- a part small enough
  obtain ⟨s, hs0, hsd, hθ⟩ : ∃ s, 0 < s ∧ s < d ∧ β * s ^ (1 - σ) < 1 := by
    have hc : ContinuousAt (fun s : ℝ => β * s ^ (1 - σ)) d :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hd.ne'))
    have h1 : ∀ᶠ s in 𝓝[<] d, β * s ^ (1 - σ) < 1 := nhdsWithin_le_nhds (hc.eventually_lt_const hj)
    obtain ⟨s, h2, h3, h4⟩ := (h1.and ((eventually_gt_nhds hd).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
    exact ⟨s, h3, h4, h2⟩
  set θ := β * s ^ (1 - σ) with hθd
  have hθ0 : 0 < θ := mul_pos hβ (Real.rpow_pos_of_pos hs0 _)
  have h1θ : 0 < 1 - θ := by linarith
  refine ⟨(d - s) * (1 - θ) ^ (1 / (σ - 1)), mul_pos (by linarith) (Real.rpow_pos_of_pos h1θ _), fun {z a} h hr hy hx n => ?_⟩
  set A := ain (W.house c) j (a j) n with hA
  have hA0 : 0 < A := hx n
  set p : IHist S → ℝ := fun m => if Below (itree S) n m then s ^ (m.1 - n.1 + 1) * A else a j m with hp
  have hrank : ∀ {m}, Below (itree S) n m → n.1 ≤ m.1 := fun {m} hm =>
    (CompleteLoopAmendForever.below_rank hm).elim (fun e => by rw [e]) le_of_lt
  have hin : ∀ {m}, Below (itree S) n m → ain (W.house c) j p m = s ^ (m.1 - n.1) * A := fun {m} hm => by
    by_cases hne : m = n
    · subst hne
      rw [Nat.sub_self, pow_zero, one_mul, hA]
      unfold ain
      rcases h0 : ipar m with _ | i
      · rw [show (W.house c).tr.par m = none from h0]
      · rw [show (W.house c).tr.par m = some i from h0]
        refine ite_eq_right fun hb => ?_
        have h1 := hrank hb
        have h2 : m.1 = i.1 + 1 := (itree S).rank_par _ _ h0
        omega
    · rcases h0 : ipar m with _ | i
      · exfalso
        cases hm with
        | refl => exact hne rfl
        | step h1 h2 => rw [show ipar m = some _ from h2] at h0; cases h0
      · have h1 := below_up hm hne h0
        have h2 : m.1 = i.1 + 1 := (itree S).rank_par _ _ h0
        unfold ain
        rw [show (W.house c).tr.par m = some i from h0]
        show (if Below (itree S) n i then _ else _) = _
        rw [ite_eq_left h1, h2, Nat.succ_sub (hrank h1)]
  have hout : ∀ {m}, ¬ Below (itree S) n m → ain (W.house c) j p m = ain (W.house c) j (a j) m := fun {m} hb => by
    unfold ain
    rcases hm : (W.house c).tr.par m with _ | i
    · rfl
    · exact ite_eq_right fun hi => hb (hi.step hm)
  have hcin : ∀ {m}, Below (itree S) n m → s ^ (m.1 - n.1) * ((d - s) * A) ≤ cN (W.house c) (W.r c z) (W.y c z) j p m := fun {m} hm => by
    have e : p m = s ^ (m.1 - n.1 + 1) * A := ite_eq_left hm
    show _ ≤ W.r c z m * ain (W.house c) j p m + W.y c z j m - p m
    rw [e, hin hm, pow_succ]
    have := mul_le_mul_of_nonneg_right (hr m) (mul_pos (pow_pos hs0 (m.1 - n.1)) hA0).le
    linarith [hy m]
  have hpos : ∀ m : IHist S, 0 < s ^ (m.1 - n.1) * ((d - s) * A) := fun m => mul_pos (pow_pos hs0 _) (mul_pos (by linarith) hA0)
  have hcout : ∀ m, ¬ Below (itree S) n m → cN (W.house c) (W.r c z) (W.y c z) j p m = eatN W c z a j m := fun m hb => by
    show W.r c z m * ain (W.house c) j p m + W.y c z j m - p m = W.r c z m * ain (W.house c) j (a j) m + W.y c z j m - a j m
    rw [hout hb, show p m = a j m from ite_eq_right hb]
  have key := floor_by_plan b ho h (j := j) (n := n) (p := p) (X := ((d - s) * A) ^ (1 - σ) / (1 - θ))
    (fun m => by
      by_cases hb : Below (itree S) n m
      · rw [show p m = s ^ (m.1 - n.1 + 1) * A from ite_eq_left hb, hin hb]
        refine ⟨(mul_pos (pow_pos hs0 _) hA0).le, fun _ => ?_⟩
        rw [pow_succ]
        have := mul_le_mul_of_nonneg_right hsd.le (mul_pos (pow_pos hs0 (m.1 - n.1)) hA0).le
        show _ ≤ d * _
        linarith
      · rw [show p m = a j m from ite_eq_right hb, hout hb]; exact h.limits j m)
    (fun m => by
      by_cases hb : Below (itree S) n m
      · exact (hpos m).trans_le (hcin hb)
      · rw [hcout m hb]; exact h.pos j m) hcout
    (fun N => by
      have h1 := subsum_sharp (chance_of ho) hθ n N
      have h2 : 0 ≤ θ ^ max N n.1 * W.pr n / (1 - θ) := div_nonneg (mul_nonneg (pow_nonneg hθ0.le _) (ho.pr_pos n).le) h1θ.le
      set L := ((d - s) * A) ^ (1 - σ) with hL
      have hL0 : 0 < L := Real.rpow_pos_of_pos (mul_pos (by linarith) hA0) _
      set t := s ^ (1 - σ) with ht
      have ht0 : 0 < t := Real.rpow_pos_of_pos hs0 _
      have et : ∀ i : ℕ, θ ^ i = β ^ i * t ^ i := fun i => mul_pow _ _ _
      have h3 : CompleteLoopAmendForever.subsum n N (fun m => odds W j m * cN (W.house c) (W.r c z) (W.y c z) j p m ^ (1 - σ))
          ≤ L / t ^ n.1 * CompleteLoopAmendForever.subsum n N fun m => θ ^ m.1 * W.pr m := by
        unfold CompleteLoopAmendForever.subsum
        rw [← dsum_cmul]
        refine dsum_mono' (fun m => ?_) N
        by_cases hb : Below (itree S) n m
        · rw [ite_eq_left hb, ite_eq_left hb]
          have h4 := Real.rpow_le_rpow_of_nonpos (hpos m) (hcin hb) (by linarith : 1 - σ ≤ 0)
          have h5 : (s ^ (m.1 - n.1) * ((d - s) * A)) ^ (1 - σ) = t ^ m.1 / t ^ n.1 * L := by
            rw [Real.mul_rpow (pow_nonneg hs0.le _) (mul_pos (by linarith) hA0).le, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le,
              mul_comm ((m.1 - n.1 : ℕ) : ℝ), Real.rpow_mul hs0.le, Real.rpow_natCast, ← ht, pow_sub₀ _ ht0.ne' (hrank hb),
              ← div_eq_mul_inv]
          rw [h5] at h4
          have h6 := mul_le_mul_of_nonneg_left h4 (mul_pos (pow_pos hβ m.1) (ho.pr_pos m)).le
          refine h6.trans (le_of_eq ?_)
          dsimp only
          rw [et]; ring
        · rw [ite_eq_right hb, ite_eq_right hb, mul_zero]
      refine h3.trans ((mul_le_mul_of_nonneg_left (show _ ≤ θ ^ n.1 * W.pr n / (1 - θ) by linarith)
        (div_pos hL0 (pow_pos ht0 _)).le).trans (le_of_eq ?_))
      unfold odds
      have := (pow_pos ht0 n.1).ne'
      rw [et]
      field_simp
      exact mul_comm _ _)
  by_contra hlt
  push Not at hlt
  have h5 := Real.rpow_lt_rpow_of_neg (h.pos j n) hlt (by linarith : 1 - σ < 0)
  have e1 : (d - s) * (1 - θ) ^ (1 / (σ - 1)) * A = ((d - s) * A) * (1 - θ) ^ (1 / (σ - 1)) := by ring
  rw [e1, Real.mul_rpow (mul_pos (by linarith) hA0).le (Real.rpow_nonneg h1θ.le _), ← Real.rpow_mul h1θ.le,
    show 1 / (σ - 1) * (1 - σ) = -1 by have : σ - 1 ≠ 0 := by linarith
                                       field_simp; ring, Real.rpow_neg_one, ← div_eq_mul_inv] at h5
  exact absurd key (not_le.2 h5)

omit [Nonempty S] in
/-- **One floor for a saver (PROVED)**, in every outcome in the band. -/
theorem saver_floor [W.Plain] {P : I → Prop} (hP : Savers W.toVData P) (G : Givens W lbar k m0 M cT e) {i : I} (hi : P i)
    (hs : 0 < W.ℓ i ∨ W.P.β i * (1 - W.P.δ) ^ (1 - W.σ i) < 1) (h : Out W c z a m0 M cT)
    (hidle : ∀ j, ¬ P j → ∀ n, a j n = 0) : ∃ fl > 0, ∀ n, fl ≤ eatN W c z a i n := by
  have hr : ∀ n, 1 - W.P.δ ≤ W.r c z n := fun n => CompleteLoopGroupExit.return_left G.base (h.links n)
  rcases hs with hs | hs
  · obtain ⟨yl, hyl, hyl'⟩ := CompleteLoopAmendForever.income_floor G.base G.ok G.m0_pos G.cT_pos
      h.votes.split_mem (fun n => (h.band n).1) h.cap i hs (c := c)
    exact ⟨_, mul_pos hyl (Real.rpow_pos_of_pos (by linarith [G.base.β_lt_one i] : 0 < 1 - W.P.β i) (1 / (W.σ i - 1))),
      even_floor G.base G.ok h.votes (fun n => (by linarith [G.base.δ_lt_one] : (0 : ℝ) ≤ 1 - W.P.δ).trans (hr n)) hyl hyl'⟩
  · obtain ⟨g, hg, hg'⟩ := owner_floor G.base G.ok hs
    have hx := hP.own i hi
    have d := bring_all hP G.base G.ok h.votes hidle i
    refine ⟨g * (W.x0 i * m0), mul_pos hg (mul_pos hx G.m0_pos), fun n => ?_⟩
    refine le_trans ?_ (hg' h.votes hr (fun n => ?_) (fun n => ?_) n)
    · rw [d]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (G.K_in h n).1 hx.le) hg.le
    · rw [VInf.Plain.y]; exact mul_nonneg (G.base.ℓ_nonneg i) (h.links n).covers.2.le
    · rw [d]; exact mul_pos hx (h.links n).owned.1

/-- **Owners and impatient workers have one outcome (PROVED).** The conditions are on the givens. The savers start with all claims, in proportion among
themselves. Everybody else works, starts with nothing, and is too impatient to save: patience, times the highest return in the band, times
(highest pay over lowest pay) to the power of their own curvature, is below one. Workers may differ from the owners and from each other in patience, curvature and
labour. Shocks are real and financing may shut. Then two outcomes in the band, with the same split and the same path of compute, have
the same claims, the same capital, and the same eaten by everybody, at every node. -/
theorem one_outcome_owners_workers [W.Plain] {P : I → Prop} (hP : Savers W.toVData P) (G : Givens W lbar k m0 M cT e)
    (hs : ∀ i, P i → 0 < W.ℓ i ∨ W.P.β i * (1 - W.P.δ) ^ (1 - W.σ i) < 1)
    (hw : ∀ j, ¬ P j → W.P.β j * ((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1)
      * (W.prod.ω * W.prod.top M / ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0)) ^ W.σ j < 1)
    (h : Pair W c z a z' a' m0 M cT) :
    a = a' ∧ (∀ n, z n 0 = z' n 0) ∧ (∀ j n, eatN W c z a j n = eatN W c z' a' j n) ∧ ∀ j, ¬ P j → ∀ n, a j n = 0 := by
  have hi : ∀ j, ¬ P j → ∀ n, a j n = 0 := fun j hj => G.workers_never_save h.one (hP.rest j hj) (hw j hj)
  have hi' : ∀ j, ¬ P j → ∀ n, a' j n = 0 := fun j hj => G.workers_never_save h.two (hP.rest j hj) (hw j hj)
  obtain ⟨i, hPi⟩ : ∃ i, P i := by
    by_contra hno
    push Not at hno
    have := G.base.x0_sum
    rw [sum_eq_zero fun j _ => hP.rest j (hno j)] at this
    exact zero_ne_one this
  obtain ⟨f1, p1, q1⟩ := saver_floor hP G hPi (hs i hPi) h.one hi
  obtain ⟨f2, p2, q2⟩ := saver_floor hP G hPi (hs i hPi) h.two hi'
  obtain ⟨r1, r2, r3⟩ := one_outcome_savers hP G h hi hi' hPi (lt_min p1 p2) (fun n => (min_le_left _ _).trans (q1 n))
    fun n => (min_le_right _ _).trans (q2 n)
  exact ⟨r1, r2, r3, hi⟩

end Economy

/-! ## Any division of claims and labour, in a certain future -/

section Certain

variable {W : VInf Unit I κ J} {lbar c m0 M cT e : ℝ} {k : ℕ} {z z' : Plan (IHist Unit)} {a a' : I → IHist Unit → ℝ}

/-- What everybody eats together. -/
theorem together [W.Plain] (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT) (n : IHist Unit) :
    ∑ j, eatN W c z a j n = W.r c z n * kN (W.full c) plain z n + wgN (W.full c) plain z n - z n 0 := by
  have h1 : ∑ j, ain (W.house c) j (a j) n = kN (W.full c) plain z n := CoreReads.ain_sum G.base h.votes.clear n
  have h2 : ∀ j, eatN W c z a j n = W.r c z n * ain (W.house c) j (a j) n + W.ℓ j * wgN (W.full c) plain z n - a j n := fun j => by
    rw [← VInf.Plain.y]; rfl
  simp only [h2]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, h1, G.base.ℓ_sum, one_mul, ← h.votes.clear]

/-- **When nobody runs out of claims, everybody together saves like one person (PROVED).** -/
theorem side_of_all [W.Plain] (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT) (hk : ∀ n, W.kap n = 1)
    (hβ : ∀ i j, W.P.β i = W.P.β j) (hσ : ∀ i j, W.σ i = W.σ j) (ha : ∀ j n, 0 < a j n) (i : I) :
    ∃ fl > 0, ∀ f, f ≤ fl → Side (W.σ i) (W.P.β i) f (((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1) * M + W.prod.ω * W.prod.top M)
      (1 - W.P.δ) 0 (fun _ => 0) (fun _ => False) W.pr (kN (W.full c) plain z) (fun n => z n 0) (fun n => ∑ j, eatN W c z a j n)
      (fun _ => 1) (fun n => W.r c z n - (1 - W.P.δ)) := by
  have hr : ∀ n, 1 - W.P.δ ≤ W.r c z n := fun n => CompleteLoopGroupExit.return_left G.base (h.links n)
  obtain ⟨w, hw⟩ : ∃ j, 0 < W.ℓ j := by
    by_contra hno
    push Not at hno
    have h1 := G.base.ℓ_sum
    have h2 := sum_nonpos fun j (_ : j ∈ univ) => hno j
    linarith
  obtain ⟨yl, hyl, hyl'⟩ := CompleteLoopAmendForever.income_floor G.base G.ok G.m0_pos G.cT_pos
    h.votes.split_mem (fun n => (h.band n).1) h.cap w hw (c := c)
  have hfl := even_floor G.base G.ok h.votes (fun n => (by linarith [G.base.δ_lt_one] : (0 : ℝ) ≤ 1 - W.P.δ).trans (hr n)) hyl hyl'
  refine ⟨_, mul_pos hyl (Real.rpow_pos_of_pos (by linarith [G.base.β_lt_one w] : 0 < 1 - W.P.β w) (1 / (W.σ w - 1))), fun f hf => ?_⟩
  have su : ∀ f : Unit → ℝ, ∑ s, f s = f () := fun f => Fintype.sum_unique f
  have hσ0 : 0 < W.σ i := by linarith [G.base.σ_gt_one i]
  have hcp : ∀ j n, 0 < eatN W c z a j n := fun j n => h.votes.pos j n
  -- each person's marginal condition, and so one growth for all
  have eu : ∀ j n, eatN W c z a j n ^ (-W.σ i)
      = W.P.β i * W.r c z (ich n ()) * eatN W c z a j (ich n ()) ^ (-W.σ i) := fun j n => by
    have h0 : ∀ m, claimPrice W c z a k j m = 1 := fun m =>
      (claim_fix G.ok j m).2 fun hF => zero_ne_one (hF.1.symm.trans (hk m))
    have h1 := wt_mean G.ok h.votes j (claimPrice W c z a k j) n
    rw [← (price_is_mean G.base G.ok h.votes (ha j) n).1, h0] at h1
    unfold wt paysAt at h1
    rw [su, h0, hβ j i, hσ j i,
      show (ich n ()).1 = n.1 + 1 from rfl, pow_succ] at h1
    have hp := G.ok.pr_sum n
    rw [su] at hp
    rw [hp] at h1
    refine mul_left_cancel₀ (mul_pos (pow_pos (G.base.reg.β_pos i) n.1) (G.ok.pr_pos n)).ne' ?_
    linarith
  have hR : ∀ n, 0 < W.P.β i * W.r c z n := fun n =>
    mul_pos (G.base.reg.β_pos i) ((by linarith [G.base.δ_lt_one] : (0 : ℝ) < 1 - W.P.δ).trans_le (hr n))
  have gr : ∀ j n, eatN W c z a j (ich n ()) = (W.P.β i * W.r c z (ich n ())) ^ (1 / W.σ i) * eatN W c z a j n := fun j n => by
    have h1 : (eatN W c z a j n ^ (-W.σ i)) ^ (-(1 / W.σ i)) = (W.P.β i * W.r c z (ich n ()) * eatN W c z a j (ich n ()) ^ (-W.σ i)) ^ (-(1 / W.σ i)) :=
      congrArg (fun x : ℝ => x ^ (-(1 / W.σ i))) (eu j n)
    have e1 : -W.σ i * -(1 / W.σ i) = 1 := by field_simp
    rw [Real.mul_rpow (hR _).le (Real.rpow_nonneg (hcp _ _).le _), ← Real.rpow_mul (hcp _ _).le, ← Real.rpow_mul (hcp _ _).le,
      e1, Real.rpow_one, Real.rpow_one, Real.rpow_neg (hR _).le] at h1
    rw [h1, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos (hR _) _).ne', one_mul]
  have hT : ∀ n, 0 < ∑ j, eatN W c z a j n := fun n => sum_pos (fun j _ => hcp j n) ⟨i, mem_univ i⟩
  exact
    { next := fun n s => by rw [kN_ich]
      eat := fun n => by
        refine ⟨hf.trans ((hfl n).trans (single_le_sum (f := fun j => eatN W c z a j n) (fun j _ => (hcp j n).le) (mem_univ w))), ?_⟩
        rw [together G h n]
        have h2 := G.ret_le h n
        have h3 := (G.wage_in h n).2
        have h4 := G.m0_pos.trans_le (h.band n).1
        have h5 := mul_le_mul h2.2 (G.K_in h n).2 (h.links n).owned.1.le G.top_ret.2.1.le
        linarith
      price := fun _ => le_rfl
      pay := Givens.pay_pos h
      euler := fun n => by
        rw [su]
        have hp := G.ok.pr_sum n
        rw [su] at hp
        have h1 : ∑ j, eatN W c z a j (ich n ()) = (W.P.β i * W.r c z (ich n ())) ^ (1 / W.σ i) * ∑ j, eatN W c z a j n := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => gr j n
        have e1 : 1 / W.σ i * -W.σ i = -1 := by field_simp
        rw [hp, h1, Real.mul_rpow (Real.rpow_nonneg (hR _).le _) (hT n).le, ← Real.rpow_mul (hR _).le, e1, Real.rpow_neg_one]
        have := (hR (ich n ())).ne'
        have hb := (G.base.reg.β_pos i).ne'
        have hrr : W.r c z (ich n ()) ≠ 0 := fun h0 => this (by rw [h0, mul_zero])
        field_simp
        ring
      full := fun n hn => absurd rfl hn
      keep := fun n hn => hn.elim }

/-- **One outcome among those in which nobody runs out of claims (PROVED).** A certain future with financing open. Everybody has one patience and one curvature. Claims
and labour are divided in any way. Take two outcomes in the band, with the same split and the same path of compute, and **in both** let everybody hold
some claims at every date. Then they are the same. An outcome in which somebody reaches zero is not ruled out here. -/
theorem one_outcome_any_division [W.Plain] (G : Givens W lbar k m0 M cT e) (hk : ∀ n, W.kap n = 1)
    (hβ : ∀ i j, W.P.β i = W.P.β j) (hσ : ∀ i j, W.σ i = W.σ j) (h : Pair W c z a z' a' m0 M cT)
    (ha : ∀ j n, 0 < a j n) (ha' : ∀ j n, 0 < a' j n) :
    a = a' ∧ (∀ n, z n 0 = z' n 0) ∧ ∀ j n, eatN W c z a j n = eatN W c z' a' j n := by
  obtain ⟨i⟩ : Nonempty I := by
    by_contra hno
    have := not_nonempty_iff.1 hno
    have h1 := G.base.ℓ_sum
    rw [Fintype.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨-, -, hf⟩ := G.top_ret
  obtain ⟨f1, p1, q1⟩ := side_of_all G h.one hk hβ hσ ha i
  obtain ⟨f2, p2, q2⟩ := side_of_all G h.two hk hβ hσ ha' i
  have gap : ∀ {z z' : Plan (IHist Unit)} {a a' : I → IHist Unit → ℝ}, Pair W c z a z' a' m0 M cT →
      Gap (fall W lbar m0 M cT e) (1 - W.P.δ) (kN (W.full c) plain z) (fun n => z n 0) (fun n => ∑ j, eatN W c z a j n)
        (fun n => W.r c z n - (1 - W.P.δ)) (kN (W.full c) plain z') (fun n => z' n 0) (fun n => ∑ j, eatN W c z' a' j n)
        (fun n => W.r c z' n - (1 - W.P.δ)) := fun {z z' a a'} h => by
    have hd0 : 0 < 1 - W.P.δ := by linarith [G.base.δ_lt_one]
    refine ⟨fun n hK => ?_, fun n hK => ?_⟩
    · obtain ⟨k1, k2⟩ := h.more_made G hK
      rw [together G h.one, together G h.two]
      linarith
    · have k1 := h.ret_falls G hK
      have k2 := mul_nonneg (mul_nonneg hf.le (sub_nonneg.2 hK)) hd0.le
      constructor
      · linarith
      · simp only [sub_add_cancel]; exact k1
  have key := one_path (by linarith [G.base.σ_gt_one i]) (G.base.reg.β_pos i) (by linarith [G.base.δ_lt_one])
    (by linarith [G.base.δ_pos]) hf (lt_min p1 p2) (fun _ => le_rfl) (fun _ _ hs => hs.elim) G.ok.pr_pos
    (q1 _ (min_le_left _ _)) (q2 _ (min_le_right _ _)) (gap h) (gap h.swap)
    (fun n hn => by rw [CoreReads.kN_root hn, CoreReads.kN_root hn])
  have hz : ∀ n, z n 0 = z' n 0 := fun n => (key n).2.1
  have hr : W.r c z' = W.r c z := funext fun n => ((h.same_nums G (key n).1).1).symm
  have hy : W.y c z' = W.y c z := funext fun j => funext fun n => by
    rw [VInf.Plain.y, VInf.Plain.y, (h.same_nums G (key n).1).2]
  have hv := h.two.votes
  have haa : a = a' := funext fun j => by
    have h1 := G.base.σ_gt_one j
    have p2 := hv.pos j
    have p3 := hv.best j
    unfold VInf.at at p3
    rw [hr, hy] at p2 p3
    exact CompleteLoopPlanUnique.plan_unique (E := W.house c) (σ := W.σ j) (by linarith) (by linarith) (j := j)
      (r := W.r c z) (y := W.y c z) rfl
      (fun n => mul_pos (pow_pos (G.base.reg.β_pos j) _) (G.ok.pr_pos n)) (h.one.votes.limits j) (hv.limits j)
      (h.one.votes.pos j) p2 (h.one.votes.best j) p3
  refine ⟨haa, hz, fun j n => ?_⟩
  unfold eatN
  rw [hr, hy, haa]

end Certain

/-! ## There is one: an owner and workers -/

section Exists

variable {W : VInf S I κ J} {lbar c m0 M cT e : ℝ} {k : ℕ}

/-- **The owner alone.** The economy with only household `i` in it. What work gets is `i`'s part of it, and what the others are paid counts as the cost
of work. The split `τ` and the levy are written again, so that claims bear the same as before and `i`'s pay bears the same. -/
noncomputable def soleD (D : VData I κ J) (i : I) (τ : ℝ) : VData Unit κ J where
  P := { β := fun _ => D.P.β i, A := D.P.A, α := D.P.α, γ := D.P.γ, δ := D.P.δ, lam := D.P.lam, Lbar := D.P.Lbar, K0 := D.P.K0
         x0 := fun _ => 1, q := D.P.q, a := D.P.a, cap := D.P.cap, retainedRate := D.P.retainedRate, floorRate := D.P.floorRate }
  x0 := fun _ => 1
  σ := fun _ => D.σ i
  ℓ := fun _ => 1
  prod := { D.prod with ω := D.ℓ i * D.prod.ω }
  work := fun _ C K => (1 - D.prod.α - D.prod.γ - D.ℓ i * D.prod.ω) * D.prod.Y C K
  dc := D.dc
  bc := D.bc
  tlo := τ / (τ + D.ℓ i * (1 - τ))
  thi := τ / (τ + D.ℓ i * (1 - τ))
  rule := VotingRulesOnMenu.majorityRule

/-- The owner alone, on the same tree. -/
noncomputable def soleW (W : VInf S I κ J) (i : I) (τ : ℝ) : VInf S Unit κ J :=
  { soleD W.toVData i τ with
    lam := fun n => (τ + W.ℓ i * (1 - τ)) * W.lam n
    kap := W.kap
    pr := W.pr }

instance (W : VInf S I κ J) (i : I) (τ : ℝ) : (soleW W i τ).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [Fintype S] in
/-- The two numbers written again. -/
theorem sole_nums {τ l : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1) :
    0 < τ + l * (1 - τ) ∧ τ + l * (1 - τ) ≤ 1 ∧ τ / (τ + l * (1 - τ)) * (τ + l * (1 - τ)) = τ ∧
      (1 - τ / (τ + l * (1 - τ))) * (τ + l * (1 - τ)) = l * (1 - τ) := by
  have hp : 0 < τ + l * (1 - τ) := by
    rcases h0.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg hl.le (by linarith))
    · rw [← h]; linarith
  have h2 := div_mul_cancel₀ τ hp.ne'
  refine ⟨hp, by nlinarith, h2, ?_⟩
  rw [sub_mul, h2]; ring

omit [Fintype S] in
theorem sole_base {D : VData I κ J} (b : VoteBase D lbar) (hfix : D.tlo = D.thi) {i : I} (hℓ : 0 < D.ℓ i) :
    VoteBase (soleD D i D.tlo) ((D.tlo + D.ℓ i * (1 - D.tlo)) * lbar) := by
  have hl1 : D.ℓ i ≤ 1 := by rw [← b.ℓ_sum]; exact single_le_sum (fun j _ => b.ℓ_nonneg j) (mem_univ i)
  have ht1 : D.tlo ≤ 1 := b.tlo_le.trans b.thi_le_one
  obtain ⟨p1, p2, p3, p4⟩ := sole_nums b.tlo_nonneg ht1 hℓ hl1
  have hω : D.ℓ i * D.prod.ω ≤ D.prod.ω := mul_le_of_le_one_left b.mreg.ω_pos.le hl1
  exact
    { reg := { b.reg with β_pos := fun _ => b.reg.β_pos i, x0_pos := fun _ => one_pos, x0_sum := by simp [soleD] }
      mreg := { b.mreg with
        ω_pos := mul_pos hℓ b.mreg.ω_pos
        shares := by show D.prod.α + D.prod.γ + D.ℓ i * D.prod.ω ≤ 1; linarith [b.mreg.shares] }
      top := ⟨b.top.full, b.top.zero, b.top.inf⟩
      β_lt_one := fun _ => b.β_lt_one i
      σ_gt_one := fun _ => b.σ_gt_one i
      ℓ_nonneg := fun _ => zero_le_one
      ℓ_sum := by simp [soleD]
      δ_pos := b.δ_pos
      δ_lt_one := b.δ_lt_one
      lbar_nonneg := mul_nonneg p1.le b.lbar_nonneg
      tlo_nonneg := div_nonneg b.tlo_nonneg p1.le
      tlo_le := le_rfl
      thi_le_one := by
        show D.tlo / _ ≤ 1
        rw [div_le_one p1]; linarith [mul_nonneg hℓ.le (sub_nonneg.2 ht1)]
      cap_ok := by
        show D.tlo / _ * (_ * lbar) < D.prod.α
        rw [← mul_assoc, p3]; have := b.cap_ok; rwa [← hfix] at this
      wage_ok := by
        show (1 - D.tlo / _) * (_ * lbar) < D.ℓ i * D.prod.ω
        rw [← mul_assoc, p4, mul_assoc]; exact mul_lt_mul_of_pos_left b.wage_ok hℓ
      x0_nonneg := fun _ => zero_le_one
      able := fun _ => Or.inl one_pos
      x0_sum := by simp [soleD]
      work_nonneg := fun _ C K hC hK => mul_nonneg (by linarith [b.mreg.shares]) (b.mreg.Y_pos hC hK).le
      work_sum := fun C K _ _ => by simp [soleD]
      dc_nonneg := b.dc_nonneg
      dc_lt_one := b.dc_lt_one
      bc_pos := b.bc_pos
      quota := le_rfl
      weights_cont := fun j => continuous_apply j }

/-- The owner's plan, with everybody else carrying nothing. -/
def liftA (i : I) (a0 : Unit → IHist S → ℝ) (j : I) (n : IHist S) : ℝ := if j = i then a0 () n else 0

/-- The owner's outcome, with the split as it was. -/
def liftZ (τ : ℝ) (z0 : Plan (IHist S)) : Plan (IHist S) := fun n => ![z0 n 0, z0 n 1, τ, z0 n 3]

theorem val_eq (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (j : I) (q : IHist S → ℝ) (N : ℕ) :
    valN (W.at c z (W.y c z)) 0 j q N
      = dsum N fun m => odds W j m * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j q m) := rfl

section Lift

variable {i : I} {z0 : Plan (IHist S)}

omit [Fintype S] in
theorem lift_K (n : IHist S) : kN (W.full c) plain (liftZ W.tlo z0) n = kN ((soleW W i W.tlo).full c) plain z0 n := by
  unfold kN
  rcases h : ipar n with _ | m
  · rw [show (W.full c).tr.par n = none from h, show ((soleW W i W.tlo).full c).tr.par n = none from h]; rfl
  · rw [show (W.full c).tr.par n = some m from h, show ((soleW W i W.tlo).full c).tr.par n = some m from h]; rfl

omit [Fintype S] in
theorem lift_C (n : IHist S) : CompleteLoopVoteTree.cap (W.full c) (liftZ W.tlo z0) n
    = CompleteLoopVoteTree.cap ((soleW W i W.tlo).full c) z0 n := by
  unfold CompleteLoopVoteTree.cap
  rcases h : ipar n with _ | m
  · rw [show (W.full c).tr.par n = none from h, show ((soleW W i W.tlo).full c).tr.par n = none from h]; rfl
  · rw [show (W.full c).tr.par n = some m from h, show ((soleW W i W.tlo).full c).tr.par n = some m from h]; rfl

omit [Fintype S] in
theorem lift_Y (n : IHist S) : yN (W.full c) plain (liftZ W.tlo z0) n = yN ((soleW W i W.tlo).full c) plain z0 n ∧
    rnN (W.full c) plain (liftZ W.tlo z0) n = rnN ((soleW W i W.tlo).full c) plain z0 n := by
  unfold yN rnN
  rw [lift_K (i := i), lift_C (i := i)]
  exact ⟨rfl, rfl⟩

omit [Fintype S] in
theorem lift_I (hu : W.topUp = 0) (n : IHist S) (θ : ℝ) : spN (W.full c) plain (liftZ W.tlo z0) n θ = spN ((soleW W i W.tlo).full c) plain z0 n θ := by
  unfold spN baseN topN
  rw [topUpN_zero _ _ _ hu, topUpN_zero ((soleW W i W.tlo).full c) _ _ rfl, (lift_Y (i := i) n).2, lift_C (i := i)]
  rfl

omit [Fintype S] in
/-- What a claim returns is the same, and the owner's pay is the same. -/
theorem lift_nums [W.Plain] (b : VoteBase W.toVData lbar) (hu : W.topUp = 0) (hℓ : 0 < W.ℓ i) (hs : ∀ n, z0 n 2 = (soleW W i W.tlo).tlo) (n : IHist S) :
    W.r c (liftZ W.tlo z0) n = (soleW W i W.tlo).r c z0 n ∧
      W.ℓ i * wgN (W.full c) plain (liftZ W.tlo z0) n = wgN ((soleW W i W.tlo).full c) plain z0 n := by
  have hl1 : W.ℓ i ≤ 1 := by rw [← b.ℓ_sum]; exact single_le_sum (fun j _ => b.ℓ_nonneg j) (mem_univ i)
  obtain ⟨p1, p2, p3, p4⟩ := sole_nums b.tlo_nonneg (b.tlo_le.trans b.thi_le_one) hℓ hl1
  have hs' : z0 n 2 = W.tlo / (W.tlo + W.ℓ i * (1 - W.tlo)) := hs n
  constructor
  · show capI (W.full c) plain _ n / kN (W.full c) plain _ n = capI ((soleW W i W.tlo).full c) plain _ n / kN ((soleW W i W.tlo).full c) plain _ n
    rw [lift_K (i := i)]
    congr 1
    show (W.prod.α - W.tlo * W.lam n) * yN (W.full c) plain _ n + (rnN (W.full c) plain _ n - spN (W.full c) plain _ n (z0 n 3))
        + (1 - W.P.δ) * kN (W.full c) plain _ n
      = (W.prod.α - z0 n 2 * ((W.tlo + W.ℓ i * (1 - W.tlo)) * W.lam n)) * yN ((soleW W i W.tlo).full c) plain z0 n
        + (rnN ((soleW W i W.tlo).full c) plain z0 n - spN ((soleW W i W.tlo).full c) plain z0 n (z0 n 3))
        + (1 - W.P.δ) * kN ((soleW W i W.tlo).full c) plain z0 n
    rw [(lift_Y (i := i) n).1, (lift_Y (i := i) n).2, lift_K (i := i), lift_I (i := i) hu, hs', ← mul_assoc, p3]
  · show W.ℓ i * ((W.prod.ω - (1 - W.tlo) * W.lam n) * yN (W.full c) plain _ n)
      = (W.ℓ i * W.prod.ω - (1 - z0 n 2) * ((W.tlo + W.ℓ i * (1 - W.tlo)) * W.lam n)) * yN ((soleW W i W.tlo).full c) plain z0 n
    rw [(lift_Y (i := i) n).1, hs', ← mul_assoc (1 - _), p4]; ring

/-- **The owner alone is in the same setting.** -/
theorem sole_givens (G : Givens W lbar k m0 M cT e) (hfix : W.tlo = W.thi) (hℓ : 0 < W.ℓ i) :
    Givens (soleW W i W.tlo) ((W.tlo + W.ℓ i * (1 - W.tlo)) * lbar) k m0 M cT e := by
  have b := G.base
  have hl1 : W.ℓ i ≤ 1 := by rw [← b.ℓ_sum]; exact single_le_sum (fun j _ => b.ℓ_nonneg j) (mem_univ i)
  obtain ⟨p1, p2, p3, p4⟩ := sole_nums b.tlo_nonneg (b.tlo_le.trans b.thi_le_one) hℓ hl1
  exact
    { base := sole_base b hfix hℓ
      ok := ⟨fun n => mul_nonneg p1.le (G.ok.lam_nonneg n), fun n => mul_le_mul_of_nonneg_left (G.ok.lam_le n) p1.le,
        G.ok.open_or, G.ok.rows, G.ok.pr_pos, G.ok.pr_root, G.ok.pr_sum⟩
      m0_pos := G.m0_pos
      cT_pos := G.cT_pos
      start := G.start
      room := G.room
      e_nonneg := G.e_nonneg
      falls := G.falls
      fast := by
        show W.prod.γ < (W.prod.α + W.prod.γ - W.tlo / (W.tlo + W.ℓ i * (1 - W.tlo)) * ((W.tlo + W.ℓ i * (1 - W.tlo)) * lbar)) * e
        rw [← mul_assoc, p3, hfix]; exact G.fast
      rent_only := rfl }

/-- **The outcome of the owner alone is an outcome with the workers in it (PROVED)**, when the split is fixed, nothing is ever invested in compute, and
the workers are impatient enough. The workers eat their pay. -/
theorem lift_votes [W.Plain] (G : Givens W lbar k m0 M cT e) (hfix : W.tlo = W.thi) (hℓ : 0 < W.ℓ i)
    (hx : ∀ j, j ≠ i → W.x0 j = 0)
    (hw : ∀ j, j ≠ i → W.P.β j * ((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1)
      * (W.prod.ω * W.prod.top M / ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0)) ^ W.σ j < 1)
    {a0 : Unit → IHist S → ℝ} (h : Out (soleW W i W.tlo) c z0 a0 m0 M cT)
    (hI : ∀ n θ, spN ((soleW W i W.tlo).full c) plain z0 n θ = 0) :
    W.VoteEq c (liftZ W.tlo z0) (liftA i a0) := by
  have b := G.base
  have G' := sole_givens G hfix hℓ
  have hl1 : W.ℓ i ≤ 1 := by rw [← b.ℓ_sum]; exact single_le_sum (fun j _ => b.ℓ_nonneg j) (mem_univ i)
  obtain ⟨p1, p2, p3, p4⟩ := sole_nums b.tlo_nonneg (b.tlo_le.trans b.thi_le_one) hℓ hl1
  have hx1 : W.x0 i = 1 := by
    rw [← b.x0_sum]; exact (sum_eq_single i (fun j _ hj => hx j hj) fun h => absurd (mem_univ i) h).symm
  have hs : ∀ n, z0 n 2 = (soleW W i W.tlo).tlo := fun n =>
    le_antisymm (h.votes.split_mem n).2 (h.votes.split_mem n).1
  have hr : W.r c (liftZ W.tlo z0) = (soleW W i W.tlo).r c z0 := funext fun n => (lift_nums b G.rent_only hℓ hs n).1
  have hy : W.y c (liftZ W.tlo z0) i = (soleW W i W.tlo).y c z0 () := funext fun n => by
    rw [VInf.Plain.y, VInf.Plain.y, (lift_nums b G.rent_only hℓ hs n).2]; exact (one_mul _).symm
  have hai : ∀ q : IHist S → ℝ, ∀ n, ain (W.house c) i q n = ain ((soleW W i W.tlo).house c) () q n := fun q n => by
    unfold ain
    rcases hp : ipar n with _ | m
    · rw [show (W.house c).tr.par n = none from hp, show ((soleW W i W.tlo).house c).tr.par n = none from hp]
      show W.x0 i * W.P.K0 = 1 * W.P.K0
      rw [hx1]
    · rw [show (W.house c).tr.par n = some m from hp, show ((soleW W i W.tlo).house c).tr.par n = some m from hp]
  have hci : ∀ q : IHist S → ℝ, ∀ n, cN (W.house c) (W.r c (liftZ W.tlo z0)) (W.y c (liftZ W.tlo z0)) i q n
      = cN ((soleW W i W.tlo).house c) ((soleW W i W.tlo).r c z0) ((soleW W i W.tlo).y c z0) () q n := fun q n => by
    unfold cN; rw [hr, hy, hai]
  have hLi : ∀ q : IHist S → ℝ, Limits (W.house c) i q ↔ Limits ((soleW W i W.tlo).house c) () q := fun q => by
    unfold Limits; simp only [hai]; exact Iff.rfl
  have hAi : liftA i a0 i = a0 () := funext fun n => ite_eq_left rfl
  have hAj : ∀ j, j ≠ i → liftA i a0 j = fun _ => 0 := fun j hj => funext fun n => ite_eq_right hj
  -- the workers
  have hℓj : ∀ j, j ≠ i → 0 < W.ℓ j := fun j hj => (b.able j).elim id fun h' => absurd h' (by rw [hx j hj]; exact lt_irrefl 0)
  have hwg : ∀ n, (W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0 ≤ wgN (W.full c) plain (liftZ W.tlo z0) n ∧
      wgN (W.full c) plain (liftZ W.tlo z0) n ≤ W.prod.ω * W.prod.top M := fun n => by
    obtain ⟨u1, u2⟩ := G'.wage_in h n
    rw [← (lift_nums b G.rent_only hℓ hs n).2] at u1 u2
    have u3 : W.ℓ i * ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0) ≤ W.ℓ i * wgN (W.full c) plain (liftZ W.tlo z0) n := by
      refine le_of_eq_of_le ?_ u1
      show _ = (W.ℓ i * W.prod.ω - (1 - W.tlo / (W.tlo + W.ℓ i * (1 - W.tlo))) * ((W.tlo + W.ℓ i * (1 - W.tlo)) * lbar)) * W.prod.Y cT m0
      rw [← mul_assoc (1 - _), p4]; ring
    have u4 : W.ℓ i * wgN (W.full c) plain (liftZ W.tlo z0) n ≤ W.ℓ i * (W.prod.ω * W.prod.top M) :=
      u2.trans_eq (mul_assoc (W.ℓ i) W.prod.ω (W.prod.top M))
    exact ⟨le_of_mul_le_mul_left u3 hℓ, le_of_mul_le_mul_left u4 hℓ⟩
  have hwk := fun j (hj : j ≠ i) => Givens.impatient (c := c) (z := liftZ W.tlo z0) b G.ok (hℓj j hj) G.pay_bounds.1 G.pay_bounds.2
    (fun n => by
      rw [VInf.Plain.y]
      exact ⟨mul_le_mul_of_nonneg_left (hwg n).1 (hℓj j hj).le, mul_le_mul_of_nonneg_left (hwg n).2 (hℓj j hj).le⟩)
    (fun n => by rw [hr]; exact G'.ret_le h n) (hw j hj)
  have hL0 : ∀ j, j ≠ i → Limits (W.house c) j fun _ => 0 := fun j hj m => ⟨le_rfl, fun _ => by
    have e : 0 ≤ ain (W.house c) j (fun _ => 0) m := by
      unfold ain
      rcases (W.house c).tr.par m with _ | i
      · show 0 ≤ W.x0 j * W.P.K0; rw [hx j hj, zero_mul]
      · exact le_rfl
    exact mul_nonneg (show (0 : ℝ) ≤ 1 - W.P.δ by linarith [b.δ_lt_one]) e⟩
  have hbest : ∀ j q, Limits (W.house c) j q →
      (∀ n, 0 < cN (W.house c) (W.r c (liftZ W.tlo z0)) (W.y c (liftZ W.tlo z0)) j q n) → ∀ ε > 0, ∀ᶠ N in atTop,
        valN (W.at c (liftZ W.tlo z0) (W.y c (liftZ W.tlo z0))) 0 j q N
          ≤ valN (W.at c (liftZ W.tlo z0) (W.y c (liftZ W.tlo z0))) 0 j (liftA i a0 j) N + ε := fun j q hq hqc ε hε => by
    by_cases hj : j = i
    · subst hj
      have hv : ∀ q N, valN (W.at c (liftZ W.tlo z0) (W.y c (liftZ W.tlo z0))) 0 j q N
          = valN ((soleW W j W.tlo).at c z0 ((soleW W j W.tlo).y c z0)) 0 () q N := fun q N => by
        rw [val_eq, val_eq]
        refine dsum_congr fun m _ => ?_
        rw [hci]; rfl
      simp only [hv, hAi]
      exact h.votes.best () q ((hLi q).1 hq) (fun n => by rw [← hci]; exact hqc n) ε hε
    · obtain ⟨g1, ε', g2, g3⟩ := hwk j hj
      filter_upwards [eventually_gt_atTop 0] with N hN
      obtain ⟨T, rfl⟩ : ∃ T, N = T + 1 := ⟨N - 1, by omega⟩
      have g4 := saving_loses b G.ok (hx j hj) g1 g3 (fun m => (hq m).1) hqc T
      have g5 : 0 ≤ dsum T fun n => odds W j n * q n := sum_nonneg fun t _ => sum_nonneg fun v _ =>
        mul_nonneg (mul_pos (pow_pos (b.reg.β_pos j) _) (G.ok.pr_pos _)).le (hq _).1
      rw [hAj j hj]
      linarith [mul_nonneg g2.le g5]
  have hK : ∀ n, 0 < kN (W.full c) plain (liftZ W.tlo z0) n := fun n => by
    rw [lift_K (i := i)]; exact (h.links n).owned.1
  have hI' : ∀ n θ, spN (W.full c) plain (liftZ W.tlo z0) n θ = 0 := fun n θ => by rw [lift_I (i := i) G.rent_only]; exact hI n θ
  have ha0 : ∀ j n, 0 ≤ liftA i a0 j n := fun j n => by
    unfold liftA; split_ifs
    · exact (h.votes.limits () n).1
    · exact le_rfl
  have hain : ∀ n j, 0 ≤ ain (W.house c) j (liftA i a0 j) n := fun n j => by
    unfold ain
    rcases (W.house c).tr.par n with _ | m
    · exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
    · exact ha0 j m
  exact
    { limits := fun j => by
        by_cases hj : j = i
        · subst hj; rw [hAi]; exact (hLi _).2 (h.votes.limits ())
        · rw [hAj j hj]; exact hL0 j hj
      pos := fun j n => by
        by_cases hj : j = i
        · subst hj; rw [hAi, hci]; exact h.votes.pos () n
        · rw [hAj j hj, eats_pay (hx j hj)]; exact (hwk j hj).1 n
      best := hbest
      clear := fun n => by
        have e1 : z0 n 0 = a0 () n := by rw [h.votes.clear n]; simp
        show z0 n 0 = ∑ j, liftA i a0 j n
        rw [e1]; simp [liftA]
      build := fun n => by
        have e1 := h.votes.build n
        unfold capOut iN at e1 ⊢
        rw [lift_C (i := i), hI']
        rw [hI] at e1
        exact e1
      split_mem := fun n => by
        have e1 : W.lo n = W.tlo := congrFun VInf.Plain.lo n
        have e2 : W.hi n = W.thi := congrFun VInf.Plain.hi n
        rw [e1, e2]; exact ⟨le_rfl, b.tlo_le⟩
      share_mem := fun n => h.votes.share_mem n
      split_unbeaten := fun n t ht => by
        have e1 : W.lo n = W.tlo := congrFun VInf.Plain.lo n
        have e2 : W.hi n = W.thi := congrFun VInf.Plain.hi n
        rw [e1, e2, ← hfix] at ht
        refine same_incomes b G.ok (hK n) (hain n) hbest fun j => funext fun m => ?_
        have e3 : t - liftZ W.tlo z0 n 2 = 0 := sub_eq_zero.2 (le_antisymm ht.2 ht.1)
        unfold ySplit
        rw [e3, zero_mul, zero_mul, ite_self, add_zero]; rfl
      invest_unbeaten := fun n θ _ => by
        refine same_incomes b G.ok (hK n) (hain n) hbest fun j => funext fun m => ?_
        unfold yInv capTh iN
        rw [hI', hI', sub_self, mul_zero, ite_self, sub_self, ite_self, add_zero, add_zero]; rfl }

end Lift

variable [Nonempty S]

/-- **With plenty of compute that does not wear out, every outcome keeps its compute and stays under one level of capital (PROVED).** -/
theorem out_of_vote [W.Plain] {Kb : ℝ} (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hu : W.topUp = 0) (hdc : W.dc = 0)
    (hY0 : ∀ C, W.prod.Y C 0 = 0) (hKb : W.P.K0 ≤ Kb) (htop : W.prod.top Kb ≤ W.P.δ * Kb) (hD : W.prod.D Kb ≤ capTot W.P)
    {z : Plan (IHist S)} {a : I → IHist S → ℝ} (h : W.VoteEq (capTot W.P) z a) (hm : ∀ n, m0 ≤ z n 0) :
    Out W (capTot W.P) z a m0 Kb (capTot W.P) ∧ Good W (capTot W.P) z a ∧ ∀ n, z n 1 = capTot W.P := by
  have hg := good_of_vote b ho hu hdc hY0 hKb htop hD le_rfl h
  have hl := fun n => links_of_good b ho hg n
  obtain ⟨s⟩ := id ‹Nonempty S›
  have hz1 : ∀ n, z n 1 = capTot W.P := fun n => by
    have h5 := capacity_stays b hdc hg (ich n s)
    unfold CompleteLoopVoteTree.cap at h5
    rwa [show (W.full (capTot W.P)).tr.par (ich n s) = some n from ipar_ich n s] at h5
  have hup : ∀ n, kN (W.full (capTot W.P)) plain z n ≤ Kb → z n 0 ≤ Kb := fun n hn => by
    have hK := (hl n).owned.1
    have hC := (hl n).room
    have g1 := (hl n).goods
    have g2 : 0 ≤ ∑ j, CompleteLoopVoteTreeChain.eats (W.full (capTot W.P)) z a j n := sum_nonneg fun j _ =>
      add_nonneg ((hl n).saving j).2.le (b.work_nonneg j _ _ hC hK)
    have g3 : 0 ≤ (W.full (capTot W.P)).lam n * yN (W.full (capTot W.P)) plain z n :=
      mul_nonneg (ho.lam_nonneg n) (b.mreg.Y_pos hC hK).le
    have g4 : 0 ≤ (W.full (capTot W.P)).prod.uc * min ((W.full (capTot W.P)).prod.D
        (kN (W.full (capTot W.P)) plain z n)) (CompleteLoopVoteTree.cap (W.full (capTot W.P)) z n) :=
      mul_nonneg b.mreg.uc_pos.le (le_min (b.mreg.D_pos hK).le hC.le)
    have g5 := (hl n).capacity.1
    have g6 : yN (W.full (capTot W.P)) plain z n ≤ W.prod.top Kb :=
      (b.mreg.Y_le_top hC hK).trans (b.mreg.top_mono hK hn)
    have g8 : 0 ≤ 1 - W.P.δ := by linarith [b.δ_lt_one]
    have g7 : (1 - (W.full (capTot W.P)).P.δ) * kN (W.full (capTot W.P)) plain z n ≤ (1 - W.P.δ) * Kb :=
      mul_le_mul_of_nonneg_left hn g8
    linarith
  have hK : ∀ n, kN (W.full (capTot W.P)) plain z n ≤ Kb := by
    refine fun n => (itree S).induction (fun n => kN (W.full (capTot W.P)) plain z n ≤ Kb) (fun n hn => ?_)
      (fun n m hn ih => ?_) n
    · unfold kN; rw [show (W.full (capTot W.P)).tr.par n = none from hn]; exact hKb
    · obtain ⟨s, rfl⟩ := ich_of_par hn
      rw [kN_ich]; exact hup m ih
  exact ⟨⟨h, hl, fun n => ⟨hm n, hup n (hK n)⟩, fun n => (hz1 n).ge⟩, hg, hz1⟩

/-- The same economy with other patience. -/
noncomputable def patient (W : VInf S I κ J) (β : I → ℝ) : VInf S I κ J :=
  { { W.toVData with P := { W.P with β := β } } with lam := W.lam, kap := W.kap, pr := W.pr }

instance (W : VInf S I κ J) (β : I → ℝ) : (patient W β).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [Fintype S] [Nonempty S] in
theorem sole_patient (W : VInf S I κ J) {β : I → ℝ} {i : I} (h : β i = W.P.β i) (τ : ℝ) : soleW (patient W β) i τ = soleW W i τ := by
  unfold soleW soleD patient
  simp only [h]

/-- **An owner and impatient workers have exactly one outcome above a floor on capital (PROVED).** Household `i` owns everything at the start and
works too. The others start with nothing. Compute is never short and does not wear out, and the split of the levy is fixed. There is a floor `m0 > 0` on
capital that does not depend on how patient the workers are. If the workers meet the condition at that floor, an outcome with capital never below
the floor exists, and it is the only one. In it the workers never save. -/
theorem exactly_one [DecidableEq S] [W.Plain] {Kb e : ℝ} (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hfix : W.tlo = W.thi)
    (hu : W.topUp = 0) (hdc : W.dc = 0) (hY0 : ∀ C, W.prod.Y C 0 = 0) (hKb : W.P.K0 ≤ Kb) (htop : W.prod.top Kb ≤ W.P.δ * Kb)
    (hD : W.prod.D Kb ≤ capTot W.P) (he : 0 ≤ e) (hF : Falls W.prod e)
    (hfast : W.prod.γ < (W.prod.α + W.prod.γ - W.thi * lbar) * e) {i : I} (hℓ : 0 < W.ℓ i) (hx : ∀ j, j ≠ i → W.x0 j = 0) :
    ∃ m0, 0 < m0 ∧ m0 ≤ W.P.K0 ∧ ∀ β : I → ℝ, β i = W.P.β i → (∀ j, 0 < β j ∧ β j < 1) →
      (∀ j, j ≠ i → β j * ((W.prod.α + W.prod.γ) * W.prod.top Kb / m0 + 1)
        * (W.prod.ω * W.prod.top Kb / ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y (capTot W.P) m0)) ^ W.σ j < 1) →
      ∃ z a, (patient W β).VoteEq (capTot W.P) z a ∧ (∀ n, m0 ≤ z n 0) ∧ (∀ j, j ≠ i → ∀ n, a j n = 0) ∧
        ∀ z' a', (patient W β).VoteEq (capTot W.P) z' a' → (∀ n, m0 ≤ z' n 0) →
          a' = a ∧ (∀ n, z' n 0 = z n 0) ∧ ∀ j n, eatN (patient W β) (capTot W.P) z' a' j n = eatN (patient W β) (capTot W.P) z a j n := by
  have b1 := sole_base b hfix hℓ
  have hl1 : W.ℓ i ≤ 1 := by rw [← b.ℓ_sum]; exact single_le_sum (fun j _ => b.ℓ_nonneg j) (mem_univ i)
  obtain ⟨p1, -, -, -⟩ := sole_nums b.tlo_nonneg (b.tlo_le.trans b.thi_le_one) hℓ hl1
  have ho1 : InfOK (soleW W i W.tlo) ((W.tlo + W.ℓ i * (1 - W.tlo)) * lbar) k :=
    ⟨fun n => mul_nonneg p1.le (ho.lam_nonneg n), fun n => mul_le_mul_of_nonneg_left (ho.lam_le n) p1.le,
      ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩
  obtain ⟨m0, z0, a0, h1, h2, h3, h4, h5, h6⟩ := CoreForgetsStart.band_split (W := soleW W i W.tlo) (Kb := Kb) b1 ho1 (fun _ => Or.inl one_pos)
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ rfl hdc hY0 hKb htop hD ⟨le_rfl, le_rfl⟩
  have hI : ∀ n θ, spN ((soleW W i W.tlo).full (capTot W.P)) plain z0 n θ = 0 := fun n θ => by
    have g1 := (plenty_flat b1 h4.plenty h4.K_pos h4.C_pos h4.floor rfl n).1
    have g2 : baseN ((soleW W i W.tlo).full (capTot W.P)) z0 n = 0 := le_antisymm
      ((h4.floor n).trans ((min_le_left _ _).trans (by rw [topUpN_zero _ _ _ rfl, add_zero]; exact g1.le))) (mul_nonneg b.bc_pos.le (le_max_left _ _))
    have g3 : topN ((soleW W i W.tlo).full (capTot W.P)) plain z0 n = 0 :=
      le_antisymm ((min_le_left _ _).trans (by rw [topUpN_zero _ _ _ rfl, add_zero]; exact g1.le)) (g2 ▸ h4.floor n)
    unfold spN
    rw [g2, g3]; simp
  refine ⟨m0, h1, h2, fun β hβi hβ hw => ?_⟩
  have b2 : VoteBase (patient W β).toVData lbar :=
    { b with reg := { b.reg with β_pos := fun j => (hβ j).1 }, β_lt_one := fun j => (hβ j).2 }
  have ho2 : InfOK (patient W β) lbar k := ⟨ho.lam_nonneg, ho.lam_le, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩
  have G : Givens (patient W β) lbar k m0 Kb (capTot W.P) e := ⟨b2, ho2, h1, h3.cT_pos, ⟨h2, hKb⟩, le_rfl, he, hF, hfast, hu⟩
  have hO : Out (soleW (patient W β) i (patient W β).tlo) (capTot W.P) z0 a0 m0 Kb (capTot W.P) := by
    rw [show (patient W β).tlo = W.tlo from rfl, sole_patient W hβi]
    exact ⟨h3.votes, h3.links, h3.band, h3.cap⟩
  have hv := lift_votes (W := patient W β) G hfix hℓ hx hw hO (by
    rw [show (patient W β).tlo = W.tlo from rfl, sole_patient W hβi]; exact hI)
  obtain ⟨o1, -, o3⟩ := out_of_vote (W := patient W β) (m0 := m0) b2 ho2 hu hdc hY0 hKb htop hD hv fun n => (h3.band n).1
  refine ⟨_, _, hv, fun n => (h3.band n).1, fun j hj n => ite_eq_right hj, fun z' a' hv' hm' => ?_⟩
  obtain ⟨q1, -, q3⟩ := out_of_vote (W := patient W β) (m0 := m0) b2 ho2 hu hdc hY0 hKb htop hD hv' hm'
  have hP : Savers (patient W β).toVData fun j => j = i :=
    { β := by rintro _ _ rfl rfl; rfl
      σ := by rintro _ _ rfl rfl; rfl
      own := fun j' hj' => by
        rw [hj']
        by_contra hno
        have h0 : ∑ j, W.x0 j = 0 := sum_eq_zero fun j _ => by
          by_cases hj : j = i
          · rw [hj]; exact le_antisymm (not_lt.1 hno) (b.x0_nonneg i)
          · exact hx j hj
        exact one_ne_zero (b.x0_sum.symm.trans h0)
      ℓ := by rintro _ _ rfl rfl; rfl
      rest := hx }
  have sp : ∀ {z a}, (patient W β).VoteEq (capTot W.P) z a → ∀ n, z n 2 = W.tlo := fun {z a} h n =>
    le_antisymm ((h.split_mem n).2.trans hfix.ge) (h.split_mem n).1
  obtain ⟨r1, r2, r3, -⟩ := one_outcome_owners_workers hP G (fun j hj => Or.inl (by rw [hj]; exact hℓ)) hw
    ⟨q1, o1, fun n => (sp hv' n).trans (sp hv n).symm, fun n => (q3 n).trans (o3 n).symm⟩
  exact ⟨r1, r2, r3⟩

end Exists

/-! ## Witnesses at yearly numbers -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopCapitalRange CompleteLoopRepairInfinite CompleteLoopLongShareWorkers

/-- The yearly economy with the tight levy and cuts that shut financing. The first household owns everything at the start and does half of the work.
The second starts with nothing and does the other half. -/
noncomputable def ownW (q : ℝ) : VInf Bool (Fin 2) (Fin 1) (Fin 1) := { twinRisk q with x0 := ![1, 0] }

instance (q : ℝ) : (ownW q).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ownW_ok {q : ℝ} (hq : 0 < q) : VoteBase (ownW q).toVData (1 / 50) ∧ InfOK (ownW q) (1 / 50) 1 := by
  obtain ⟨b, ho⟩ := twinRisk_ok hq
  exact ⟨{ b with
    able := fun _ => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)
    x0_nonneg := fun j => by
      show 0 ≤ (![1, 0] : Fin 2 → ℝ) j
      fin_cases j <;> simp
    x0_sum := by show ∑ j, (![1, 0] : Fin 2 → ℝ) j = 1; rw [Fin.sum_univ_two]; simp },
    ⟨ho.lam_nonneg, ho.lam_le, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩⟩

/-- **Witness for the owner and the worker (PROVED, non-vacuity).** Yearly numbers except the worker's patience, real cuts, financing that
shuts. The owner has patience `0.96` and the worker some patience `b` above zero, which may be far below any yearly number. There is a floor under capital such that exactly one outcome keeps capital above it, and in it
the worker never saves. -/
theorem owner_worker_witness : ∃ q b m0 : ℝ, 0 < q ∧ 0 < b ∧ b < 1 ∧ 0 < m0 ∧
    ∃ z a, (patient (ownW q) ![24 / 25, b]).VoteEq q z a ∧ (∀ n, m0 ≤ z n 0) ∧ (∀ n, a 1 n = 0) ∧
      ∀ z' a', (patient (ownW q) ![24 / 25, b]).VoteEq q z' a' → (∀ n, m0 ≤ z' n 0) →
        a' = a ∧ (∀ n, z' n 0 = z n 0) ∧
          ∀ j n, eatN (patient (ownW q) ![24 / 25, b]) q z' a' j n = eatN (patient (ownW q) ![24 / 25, b]) q z a j n := by
  obtain ⟨Kb, hKb, hKb0, hKbp⟩ := twin_level
  set q := computeAt (twinP 1) Kb with hq
  have hq0 : 0 < q := computeAt_pos (twinP_regular one_pos) hKbp
  obtain ⟨f0, f1, f2⟩ := CoreForgetsStart.twin_falls hq0
  have hcq : capTot (twinP q) = q := by show ∑ _j : Fin 1, q = q; simp
  have hD : (fixedL (twinP q)).D Kb ≤ capTot (twinP q) := by rw [hcq]; exact le_rfl
  have hY0 : ∀ C, (fixedL (twinP q)).Y C 0 = 0 := fun C => CompleteLoopGroupExit.nothing_without_capital (twinP_regular hq0) C
  obtain ⟨b, ho⟩ := ownW_ok hq0
  obtain ⟨m0, h1, h2, h3⟩ := exactly_one (W := ownW q) (i := 0) b ho rfl rfl rfl hY0 hKb0 hKb hD f0 f1 (f2 (33 / 95) (by norm_num))
    (by show (0 : ℝ) < 1 / 2; norm_num) (fun j hj => by
      show (![1, 0] : Fin 2 → ℝ) j = 0
      fin_cases j
      · exact absurd rfl hj
      · rfl)
  rw [show capTot (ownW q).P = q from hcq] at h3
  -- the number that patience has to beat
  set X := (((ownW q).prod.α + (ownW q).prod.γ) * (ownW q).prod.top Kb / m0 + 1)
    * ((ownW q).prod.ω * (ownW q).prod.top Kb / (((ownW q).prod.ω - (1 - (ownW q).tlo) * (1 / 50)) * (ownW q).prod.Y q m0)) ^ (ownW q).σ 1 with hX
  have H := b.mreg
  have g1 := H.Y_pos hq0 h1
  have g2 : 0 < (ownW q).prod.top Kb := (H.Y_pos hq0 hKbp).trans_le (H.Y_le_top hq0 hKbp)
  have hX0 : 0 ≤ X := by
    have g3 := H.ω_pos
    have g4 := H.α_pos
    have g5 := H.γ_pos
    have g6 : 0 < (ownW q).prod.ω - (1 - (ownW q).tlo) * (1 / 50) := by linarith [b.wage_ok]
    positivity
  have hb0 : 0 < 1 / (X + 2) := by positivity
  have hb1 : 1 / (X + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨z, a, k1, k2, k3, k4⟩ := h3 ![24 / 25, 1 / (X + 2)] rfl (fun j => by
      fin_cases j
      · constructor <;> norm_num
      · exact ⟨hb0, hb1⟩) (fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · show 1 / (X + 2) * _ * _ < 1
        rw [mul_assoc]
        show 1 / (X + 2) * X < 1
        rw [one_div, inv_mul_lt_iff₀ (by linarith)]; linarith)
  exact ⟨q, _, m0, hq0, hb0, hb1, h1, z, a, k1, k2, k3 1 (by decide), k4⟩

/-- When compute stays what it was at the start and the floor asks for nothing, the links hold at every node. -/
theorem links_when_kept {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] {W : VInf S I κ J}
    {lbar c m0 : ℝ} {k : ℕ} (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hdc : W.dc = 0) (hc : c ≤ capTot W.P) (hm : 0 < m0)
    {z : Plan (IHist S)} {a : I → IHist S → ℝ} (h : W.VoteEq c z a) (h0 : ∀ n, m0 ≤ z n 0) (h1 : ∀ n, z n 1 = capTot W.P)
    (n : IHist S) : NodeLinks (W.full c) z a n := by
  have hK : ∀ n, 0 < kN (W.full c) plain z n := fun n => by
    unfold kN
    rcases (W.full c).tr.par n with _ | p
    · exact b.reg.K0_pos
    · exact hm.trans_le (h0 p)
  have hC : ∀ n, CompleteLoopVoteTree.cap (W.full c) z n = capTot W.P := fun n => by
    unfold CompleteLoopVoteTree.cap
    rcases (W.full c).tr.par n with _ | p
    · rfl
    · exact h1 p
  have hC0 : ∀ n, 0 < CompleteLoopVoteTree.cap (W.full c) z n := fun n => by rw [hC]; exact capTot_pos b.reg
  refine node_links (V := W.full c) b ho.lam_nonneg ho.lam_le ⟨h.limits, h.pos, h.clear, h.build, h.split_mem, h.share_mem⟩ hK hC0
    (fun n _ => ?_) n
  have e : baseN (W.full c) z n = 0 := by
    unfold baseN
    rw [hC, show (W.full c).dc = 0 from hdc, show (W.full c).cl n = c from rfl, max_eq_left (by linarith), mul_zero]
  rw [e]
  exact le_min (add_nonneg (b.mreg.rn_nonneg (hC0 n) (hK n)) (mul_nonneg W.topUp_ok.1 (mul_nonneg (le_max_left _ _) (b.mreg.Y_pos (hC0 n) (hK n)).le))) (mul_nonneg b.bc_pos.le (le_max_left _ _))

/-- **Witness for any division (PROVED, non-vacuity).** Yearly numbers, a certain levy of 1%, and two workers with the same labour and patience. The
first holds any part `s` of all claims from a half up to, but not including, one. The economy rests with the claims where they started. In any band that
holds the start, no other outcome with the same split and the same compute has both of them holding claims at every date. -/
theorem any_division_witness : ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1,
    ∃ z a, (restW K q s).VoteEq q z a ∧ (∀ n, z n 0 = K ∧ z n 1 = q ∧ z n 2 = 0) ∧ (∀ n, a 0 n = s * K ∧ a 1 n = (1 - s) * K) ∧
      ∀ m0 M, 0 < m0 → m0 ≤ K → K ≤ M → ∀ z' a', (restW K q s).VoteEq q z' a' → (∀ n, m0 ≤ z' n 0 ∧ z' n 0 ≤ M) →
        (∀ n, z' n 1 = q ∧ z' n 2 = 0) → (∀ j n, 0 < a' j n) → a' = a ∧ ∀ n, z' n 0 = K := by
  obtain ⟨K, q, hK, hq, hD, hR⟩ := rest_level
  refine ⟨K, q, hK, hq, fun s hs => ?_⟩
  have b := restW_base (s := s) hK hq ⟨by linarith [hs.1], hs.2.le⟩
  have ho : InfOK (restW K q s) (1 / 50) 0 := line_ok rfl rfl rfl
  have hcq : capTot (restW K q s).P = q := by show ∑ _j : Fin 1, q = q; simp
  have h := any_division_lasts (W := restW K q s) (c := q) b ho (fun _ => rfl) (l := 1 / 100)
    (fun _ => rfl) rfl (by rw [hcq]; exact hD.le) hcq.ge (fun hd => ?_) (fun j => ?_)
  · refine ⟨_, _, h.1, fun n => ⟨rfl, hcq, rfl⟩, fun n => ⟨rfl, rfl⟩, fun m0 M h1 h2 h3 z' a' hv hb hc ha' => ?_⟩
    obtain ⟨f0, f1, f2⟩ := CoreForgetsStart.twin_falls hq
    have G : Givens (restW K q s) (1 / 50) 0 m0 M q (1 - CompleteLoopJoins.theta (twinP q)) :=
      ⟨b, ho, h1, hq, ⟨h2, h3⟩, hcq.ge, f0, f1, f2 1 le_rfl, rfl⟩
    have o1 : Out (restW K q s) q z' a' m0 M q :=
      ⟨hv, links_when_kept b ho rfl hcq.ge h1 hv (fun n => (hb n).1) fun n => (hc n).1.trans hcq.symm, hb, fun n => (hc n).1.ge⟩
    have o2 := (⟨h.1, links_when_kept b ho rfl hcq.ge h1 h.1 (fun _ => h2) fun _ => rfl, fun _ => ⟨h2, h3⟩, fun _ => hcq.ge⟩ :
      Out (restW K q s) q _ _ m0 M q)
    obtain ⟨r1, r2, -⟩ := one_outcome_any_division G (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      ⟨o1, o2, fun n => (hc n).2, fun n => (hc n).1.trans hcq.symm⟩ ha' fun j n => by
        show 0 < (![s, 1 - s] : Fin 2 → ℝ) j * K
        refine mul_pos ?_ hK
        fin_cases j
        · show 0 < s; linarith [hs.1]
        · show 0 < 1 - s; linarith [hs.2]
    exact ⟨r1, r2⟩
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

end Witness

end CoreOneWhenUnlike

#print axioms CoreOneWhenUnlike.carried_loss
#print axioms CoreOneWhenUnlike.eats_pay
#print axioms CoreOneWhenUnlike.saving_loses
#print axioms CoreOneWhenUnlike.never_saves
#print axioms CoreOneWhenUnlike.hasty_of_bounds
#print axioms CoreOneWhenUnlike.eat_le
#print axioms CoreOneWhenUnlike.worth_le
#print axioms CoreOneWhenUnlike.next_le
#print axioms CoreOneWhenUnlike.one_path
#print axioms CoreOneWhenUnlike.all_ret
#print axioms CoreOneWhenUnlike.Givens.K_in
#print axioms CoreOneWhenUnlike.Givens.C_in
#print axioms CoreOneWhenUnlike.Givens.ret_le
#print axioms CoreOneWhenUnlike.Givens.pay_pos
#print axioms CoreOneWhenUnlike.Givens.wage_in
#print axioms CoreOneWhenUnlike.Givens.impatient
#print axioms CoreOneWhenUnlike.Givens.pay_bounds
#print axioms CoreOneWhenUnlike.Givens.workers_never_save
#print axioms CoreOneWhenUnlike.hold_all
#print axioms CoreOneWhenUnlike.bring_all
#print axioms CoreOneWhenUnlike.Pair.swap
#print axioms CoreOneWhenUnlike.Pair.cap_same
#print axioms CoreOneWhenUnlike.Pair.inv_same
#print axioms CoreOneWhenUnlike.Givens.top_ret
#print axioms CoreOneWhenUnlike.Pair.ret_falls
#print axioms CoreOneWhenUnlike.Pair.more_made
#print axioms CoreOneWhenUnlike.Pair.same_nums
#print axioms CoreOneWhenUnlike.Givens.eat_top
#print axioms CoreOneWhenUnlike.side_of_holder
#print axioms CoreOneWhenUnlike.row_shut
#print axioms CoreOneWhenUnlike.one_outcome_savers
#print axioms CoreOneWhenUnlike.floor_by_plan
#print axioms CoreOneWhenUnlike.below_up
#print axioms CoreOneWhenUnlike.owner_floor
#print axioms CoreOneWhenUnlike.saver_floor
#print axioms CoreOneWhenUnlike.one_outcome_owners_workers
#print axioms CoreOneWhenUnlike.together
#print axioms CoreOneWhenUnlike.side_of_all
#print axioms CoreOneWhenUnlike.one_outcome_any_division
#print axioms CoreOneWhenUnlike.sole_nums
#print axioms CoreOneWhenUnlike.sole_base
#print axioms CoreOneWhenUnlike.val_eq
#print axioms CoreOneWhenUnlike.lift_K
#print axioms CoreOneWhenUnlike.lift_C
#print axioms CoreOneWhenUnlike.lift_Y
#print axioms CoreOneWhenUnlike.lift_I
#print axioms CoreOneWhenUnlike.lift_nums
#print axioms CoreOneWhenUnlike.sole_givens
#print axioms CoreOneWhenUnlike.lift_votes
#print axioms CoreOneWhenUnlike.out_of_vote
#print axioms CoreOneWhenUnlike.sole_patient
#print axioms CoreOneWhenUnlike.exactly_one
#print axioms CoreOneWhenUnlike.ownW_ok
#print axioms CoreOneWhenUnlike.owner_worker_witness
#print axioms CoreOneWhenUnlike.links_when_kept
#print axioms CoreOneWhenUnlike.any_division_witness
