/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CorePriceWhenShut

/-!
# The economy forgets its first capital, when both starts have the same path of compute

Two copies of one economy: the same people, rules, shocks and technology. They differ in first capital only. Do they
come together? Nothing else in the core compares two starts.

## The condition on compute

**Both have the same path of compute** (`Two.path`). That is a condition. Two first capitals give two rents where
compute is short, so two votes on investment, and two paths. It is met where compute is never short and does not wear
out (`two_starts`), along the whole path. People are alike in proportion, and the split is the same at every node.

## PROVED

- `order_kept`: the economy that starts with at least as much capital has at least as much capital, and eats at least as much, at every
  node. Shocks are real, and financing may shut, at most `k` times in a row. The price of an old claim (`CorePriceWhenShut`) carries the
  proof through the closures.
- `one_outcome_with_closures`: so two equilibria of one economy with the same split and the same path of compute are the same, also when
  financing may shut. `CompleteLoopOutcomes.same_compute_same_outcome` asks for financing that is open at every node.
- `gaps_add_up`: real risk, financing open. Under the odds at which claims are priced in the richer economy, the gap in capital summed
  over **all** dates is at most a named number. These are pricing odds and not the true chances.
- `start_forgotten`: a certain future, financing open. The gap in capital goes to zero, and so does the gap in what is eaten: it is at
  most a fixed multiple of the gap in capital (`eat_gap`), and never below zero.
- `two_starts`: such pairs exist, for any two first capitals up to a level that nobody can pass and any split on the ballot.
- `starts_witness` (non-vacuity): yearly numbers, first capitals 32 and 64. With the tight levy and real cuts, with a levy by the toss of
  a coin, and with a certain levy.

## NEGATIVE

- `split_remembered_NEGATIVE`: the split is not forgotten. Two outcomes of one economy from one first capital, with unlike splits held
  for good and a levy that stays above a number, differ in capital by at least `splitGap` after every date. `splitGap` is named in the gap between
  the splits, the levy and the band.
- Who owns is not forgotten either: `CompleteLoopLongShareWorkers.share_not_settled_NEGATIVE` has as many lasting divisions of claims as
  numbers in an interval.

So in the long run the total does not depend on where it started. The rule and the owners do matter.

## A condition used throughout

- Every result that rests on `order_kept` (`one_outcome_with_closures`, `gaps_add_up`, `start_forgotten`) also needs that what a claim
  returns falls fast enough with capital: `Falls` with `e`, and `γ < (α + γ - thi lbar) e`. `twin_falls` checks this at yearly numbers.

## Limits, each OPEN

- Real risk under the true chances. The pricing odds and the true chances can disagree on what happens for sure.
- One outcome when people differ: `CoreOneWhenUnlike` proves two cases, owners with impatient workers, and a certain future in which nobody
  runs out of claims. The rest is open.
- When the vote on new compute has only one answer. It can have two, on two dates (`CoreTwoAnswers`) and with no last date (`CoreTwoAnswersForever`). And two paths of
  compute from two starts.
- The long-run part of a less patient household that works, with real risk.
- `gaps_add_up` and `start_forgotten` with closures. The order holds there, and the sum is not shown.
-/

namespace CoreForgetsStart

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopVoteMarket CompleteLoopOneOutcome CompleteLoopOutcomes CrraGeneralSigma CorePriceWhenShut
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par dat dat_succ dat_mono dat_add dsum_eq)
open CorePartPrices (eatN)

universe u

/-! ## Two paths on the tree -/

section Abstract

variable {S : Type u} [Fintype S]

/-- **Less capital, less to eat, through closures too (PROVED).** Two paths of capital `K`, `K'`, consumption `C`, `C'`, prices of an
old claim `q`, `q'` and dividends `r`, `r'` (what a claim pays beside the part `d` that wear leaves). Both save rightly at the
margin, the price counted. Where the second has at least as much capital, it eats at least as much. -/
theorem order_abs [Nonempty S] {σ β fl top d κ : ℝ} {k : ℕ} (hσ : 0 < σ) (hβ : 0 < β) (hd : 0 < d) (hd1 : d ≤ 1)
    (hκ : 0 < κ) (hfl : 0 < fl) {row : IHist S → ℕ} {shut : IHist S → Prop} (hrow : ∀ n, row n ≤ k)
    (hrs : ∀ n s, shut (ich n s) → row (ich n s) = row n + 1)
    {p K K' C C' q q' r r' : IHist S → ℝ} (hp : ∀ n, 0 < p n) (hr' : ∀ n, 0 < r' n)
    (hC : ∀ n, 0 < C n) (hC' : ∀ n, fl ≤ C' n) (htop : ∀ n, C n ≤ top) (hq : ∀ n, 1 ≤ q n) (hq' : ∀ n, 1 ≤ q' n)
    (E1 : ∀ n, p n * (C n ^ (-σ) * q n) = β * ∑ s, p (ich n s) * (C (ich n s) ^ (-σ) * (r (ich n s) + d * q (ich n s))))
    (E2 : ∀ n, p n * (C' n ^ (-σ) * q' n)
      = β * ∑ s, p (ich n s) * (C' (ich n s) ^ (-σ) * (r' (ich n s) + d * q' (ich n s))))
    (hopen : ∀ n, ¬ shut n → q n = 1 ∧ q' n = 1)
    (hT : ∀ n s, K n ≤ K' n → K (ich n s) + (C n - C' n) ≤ K' (ich n s))
    (hb : ∀ n, q n ≠ 1 → K n ≤ K' n → C n ≤ C' n)
    (hb' : ∀ n s, q' n ≠ 1 → K n ≤ K' n → K (ich n s) + d * (K' n - K n) ≤ K' (ich n s))
    (hg1 : ∀ n, K n ≤ K' n → (1 + κ * (K' n - K n)) * r' n ≤ r n)
    (hg2 : ∀ n, K n ≤ K' n → (1 + κ * (K' n - K n)) * (r' n + d) ≤ r n + d)
    {n : IHist S} (hK : K n ≤ K' n) : C n ≤ C' n := by
  by_contra hlt
  push Not at hlt
  have hCp : ∀ n, 0 < C' n := fun n => hfl.trans_le (hC' n)
  have u1 : ∀ n, 0 < C n ^ (-σ) := fun n => Real.rpow_pos_of_pos (hC n) _
  have u2 : ∀ n, 0 < C' n ^ (-σ) := fun n => Real.rpow_pos_of_pos (hCp n) _
  -- the ratio in consumption, and what it is in worth
  set h0 := C n / C' n with hh0
  have hh1 : 1 < h0 := (one_lt_div (hCp n)).2 hlt
  set Q0 := h0 ^ σ with hQ0
  have hQ1 : 1 < Q0 := Real.one_lt_rpow hh1 hσ
  have ahead : ∀ {m : IHist S} {Q : ℝ}, Q0 ≤ Q → Q * C m ^ (-σ) ≤ C' m ^ (-σ) → h0 * C' m ≤ C m := fun {m Q} h1 h2 => by
    by_contra hno
    push Not at hno
    have h3 := Real.rpow_lt_rpow_of_neg (hC m) hno (by linarith : -σ < 0)
    rw [Real.mul_rpow (by linarith) (hCp m).le] at h3
    have h4 : Q0 * h0 ^ (-σ) = 1 := by
      rw [hQ0, ← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
    have h5 := mul_lt_mul_of_pos_left h3 (by linarith : 0 < Q0)
    rw [← mul_assoc, h4, one_mul] at h5
    have h6 := mul_le_mul_of_nonneg_right h1 (u1 m).le
    linarith
  set γ := (h0 - 1) * fl with hγ
  have hγ0 : 0 < γ := mul_pos (by linarith) hfl
  have far : ∀ {m : IHist S}, h0 * C' m ≤ C m → K m ≤ K' m → ∀ s, K (ich m s) + γ ≤ K' (ich m s) := fun {m} h1 h2 s => by
    have h3 := hT m s h2
    have h4 := mul_le_mul_of_nonneg_left (hC' m) (by linarith : 0 ≤ h0 - 1)
    linarith
  -- the state of things at a node on the way
  let Good : IHist S → ℝ → Prop := fun m Q => K m ≤ K' m ∧ Q * (C m ^ (-σ) * q m) ≤ C' m ^ (-σ) * q' m ∧
    ∀ s, K (ich m s) + d ^ row m * γ ≤ K' (ich m s)
  have hdpow : ∀ i : ℕ, 0 < d ^ i ∧ d ^ i ≤ 1 := fun i => ⟨pow_pos hd i, pow_le_one₀ hd.le hd1⟩
  set g := d ^ k * γ with hg
  have hg0 : 0 < g := mul_pos (hdpow k).1 hγ0
  set G := 1 + κ * g with hG
  have hG1 : 1 < G := by linarith [mul_pos hκ hg0]
  have start : Good n Q0 := by
    refine ⟨hK, ?_, fun s => ?_⟩
    · have h1 : q n = 1 := by
        by_contra h2; exact absurd (hb n h2 hK) (not_le.2 hlt)
      have h2 : Q0 * C n ^ (-σ) = C' n ^ (-σ) := by
        rw [show C n = h0 * C' n from (div_mul_cancel₀ _ (hCp n).ne').symm, Real.mul_rpow (by linarith) (hCp n).le,
          hQ0, ← mul_assoc, ← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero, one_mul]
      rw [h1, mul_one, h2]
      exact le_mul_of_one_le_right (u2 n).le (hq' n)
    · have h1 := far (m := n) (by rw [hh0, div_mul_cancel₀ _ (hCp n).ne']) hK s
      have h2 := mul_le_mul_of_nonneg_right (hdpow (row n)).2 hγ0.le
      linarith
  -- one step
  have step : ∀ {m : IHist S} {Q : ℝ}, Q0 ≤ Q → Good m Q → ∃ s, Good (ich m s) Q ∧
      (¬ shut (ich m s) → Good (ich m s) (Q * G)) := by
    intro m Q hQ ⟨i1, i2, i3⟩
    have hQp : 0 < Q := by linarith
    -- some next node where the worth of capital is as far apart
    obtain ⟨s, hs⟩ : ∃ s, Q * (C (ich m s) ^ (-σ) * (r (ich m s) + d * q (ich m s)))
        ≤ C' (ich m s) ^ (-σ) * (r' (ich m s) + d * q' (ich m s)) := by
      by_contra hno
      push Not at hno
      have h1 := sum_lt_sum_of_nonempty (univ_nonempty (α := S)) fun s _ =>
        mul_lt_mul_of_pos_left (hno s) (mul_pos hβ (hp (ich m s)))
      have e1 : ∑ s, β * p (ich m s) * (C' (ich m s) ^ (-σ) * (r' (ich m s) + d * q' (ich m s)))
          = p m * (C' m ^ (-σ) * q' m) := by
        rw [E2 m, mul_sum]; exact sum_congr rfl fun s _ => by ring
      have e2 : ∑ s, β * p (ich m s) * (Q * (C (ich m s) ^ (-σ) * (r (ich m s) + d * q (ich m s))))
          = p m * (Q * (C m ^ (-σ) * q m)) := by
        rw [mul_left_comm, E1 m, mul_sum, mul_sum]; exact sum_congr rfl fun s _ => by ring
      rw [e1, e2] at h1
      exact absurd (le_of_mul_le_mul_left (h1.le.trans (mul_le_mul_of_nonneg_left i2 (hp m).le)) (hp m))
        (not_le.2 (lt_of_mul_lt_mul_left h1 (hp m).le) |> fun h => absurd i2 h)
    set t := ich m s with ht
    have hgap : g ≤ K' t - K t := by
      have h1 := i3 s
      have h2 : d ^ k * γ ≤ d ^ row m * γ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd.le hd1 (hrow m)) hγ0.le
      linarith
    have hKt : K t ≤ K' t := by linarith
    have hfac : G ≤ 1 + κ * (K' t - K t) := by
      have := mul_le_mul_of_nonneg_left hgap hκ.le
      linarith
    -- the same distance, in what a claim costs
    have hx : Q * (C t ^ (-σ) * q t) ≤ C' t ^ (-σ) * q' t := by
      by_contra hno
      push Not at hno
      have h1 : Q * (C t ^ (-σ) * r t) < C' t ^ (-σ) * r' t := by
        have := mul_lt_mul_of_pos_left hno hd
        linarith
      have h2 : r' t ≤ r t := by
        have := hg1 t hKt
        have h3 := mul_nonneg (mul_nonneg hκ.le (sub_nonneg.2 hKt)) (hr' t).le
        linarith
      have h3 : Q * C t ^ (-σ) < C' t ^ (-σ) := by
        have h4 := mul_le_mul_of_nonneg_left h2 (mul_pos hQp (u1 t)).le
        exact lt_of_mul_lt_mul_right (by linarith) (hr' t).le
      have h5 := ahead hQ h3.le
      have h6 : C' t < C t := by
        have := mul_lt_mul_of_pos_right hh1 (hCp t)
        linarith
      have h7 : q t = 1 := by
        by_contra h8; exact absurd (hb t h8 hKt) (not_le.2 h6)
      rw [h7, mul_one] at hno
      have := le_mul_of_one_le_right (u2 t).le (hq' t)
      linarith
    -- and the capital stays apart
    have hsep : ∀ s', K (ich t s') + d ^ row t * γ ≤ K' (ich t s') := fun s' => by
      by_cases h1 : q' t = 1
      · rw [h1, mul_one] at hx
        have h2 : Q * C t ^ (-σ) ≤ C' t ^ (-σ) :=
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (u1 t).le (hq t)) hQp.le).trans hx
        have h3 := far (ahead hQ h2) hKt s'
        have h4 := mul_le_mul_of_nonneg_right (hdpow (row t)).2 hγ0.le
        linarith
      · have h2 : shut t := by
          by_contra h3; exact h1 (hopen t h3).2
        have h3 := hb' t s' h1 hKt
        have h4 := mul_le_mul_of_nonneg_left (show d ^ row m * γ ≤ K' t - K t by linarith [i3 s]) hd.le
        have h5 : d ^ row t * γ = d * (d ^ row m * γ) := by rw [ht, hrs m s h2, pow_succ]; ring
        linarith
    refine ⟨s, ⟨hKt, hx, hsep⟩, fun hop => ⟨hKt, ?_, hsep⟩⟩
    obtain ⟨o1, o2⟩ := hopen t hop
    rw [o1, o2] at hs ⊢
    simp only [mul_one] at hs ⊢
    have h1 := hg2 t hKt
    have h2 : G * (r' t + d) ≤ r t + d := (mul_le_mul_of_nonneg_right hfac (by linarith [hr' t])).trans h1
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos hQp (u1 t)).le
    refine le_of_mul_le_mul_right ?_ (show 0 < r' t + d by linarith [hr' t])
    linarith
  -- within `k + 1` steps there is an open node
  have reach : ∀ (i : ℕ) {m : IHist S} {Q : ℝ}, Q0 ≤ Q → k ≤ row m + i → Good m Q →
      ∃ m', ¬ shut m' ∧ Good m' (Q * G) := by
    intro i
    induction i with
    | zero =>
      intro m Q hQ hi hm
      obtain ⟨s, h1, h2⟩ := step hQ hm
      by_cases h3 : shut (ich m s)
      · have := hrs m s h3; have := hrow (ich m s); omega
      · exact ⟨_, h3, h2 h3⟩
    | succ i ih =>
      intro m Q hQ hi hm
      obtain ⟨s, h1, h2⟩ := step hQ hm
      by_cases h3 : shut (ich m s)
      · exact ih hQ (by have := hrs m s h3; omega) h1
      · exact ⟨_, h3, h2 h3⟩
  have key : ∀ t : ℕ, ∃ m, ¬ shut m ∧ Good m (Q0 * G ^ (t + 1)) := by
    intro t
    induction t with
    | zero =>
      obtain ⟨m, h1, h2⟩ := reach k le_rfl (by omega) start
      exact ⟨m, h1, by rwa [zero_add, pow_one]⟩
    | succ t ih =>
      obtain ⟨m, h1, h2⟩ := ih
      obtain ⟨m', h3, h4⟩ := reach k (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hG1.le)) (by omega) h2
      exact ⟨m', h3, by rwa [mul_assoc, ← pow_succ] at h4⟩
  have hlim : Tendsto (fun t : ℕ => Q0 * G ^ (t + 1) * top ^ (-σ)) atTop atTop :=
    (((tendsto_pow_atTop_atTop_of_one_lt hG1).comp (tendsto_add_atTop_nat 1)).const_mul_atTop
      (by linarith : 0 < Q0)).atTop_mul_const (Real.rpow_pos_of_pos ((hC n).trans_le (htop n)) _)
  obtain ⟨t, ht⟩ := (hlim.eventually_gt_atTop (fl ^ (-σ))).exists
  obtain ⟨m, h1, -, h2, -⟩ := key t
  obtain ⟨o1, o2⟩ := hopen m h1
  rw [o1, o2, mul_one, mul_one] at h2
  have h3 : top ^ (-σ) ≤ C m ^ (-σ) := Real.rpow_le_rpow_of_nonpos (hC m) (htop m) (by linarith)
  have h4 : C' m ^ (-σ) ≤ fl ^ (-σ) := Real.rpow_le_rpow_of_nonpos hfl (hC' m) (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h3
    (mul_nonneg (by linarith : 0 ≤ Q0) (pow_nonneg (by linarith : 0 ≤ G) (t + 1)))
  linarith

/-- The product along a history of the weights `w`. -/
noncomputable def along (w : IHist S → ℝ) : (t : ℕ) → (Fin t → S) → ℝ
  | 0, _ => 1
  | t + 1, v => along w t (fun i => v (Fin.castLE (Nat.le_succ t) i)) * w ⟨t + 1, v⟩

omit [Fintype S] in
theorem along_ich (w : IHist S → ℝ) (n : IHist S) (s : S) :
    along w (ich n s).1 (ich n s).2 = along w n.1 n.2 * w (ich n s) := by
  have h := ipar_ich n s
  unfold ipar at h
  rw [ite_eq_right (show (ich n s).1 ≠ 0 from Nat.succ_ne_zero n.1)] at h
  have h1 := Option.some.inj h
  show along w n.1 (fun i => (ich n s).2 (Fin.castLE (Nat.le_succ n.1) i)) * _ = _
  have h2 : (⟨n.1, fun i => (ich n s).2 (Fin.castLE (Nat.le_succ n.1) i)⟩ : IHist S) = n := h1
  have h3 := congrArg (fun m : IHist S => along w m.1 m.2) h2
  dsimp only at h3
  rw [h3]
  rfl

/-- **The gaps add up to a number (PROVED).** Two paths of consumption `C ≤ C'` and returns `R`, `R'`, both with saving that is right at
the margin, and a gap `g` that raises the first return by the part `κ g`. Then there are odds `ω` on the tree, one at the start and
handed on whole from each node to the next ones, with the gaps of all dates adding up to at most
`((C / C') ^ (-σ) - 1) / κ` at the start, when weighed by `ω`. The odds on a shock are its chance, times what a unit is worth on the second path there, times
what a claim returns there. -/
theorem gaps_abs {σ β κ : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {p C C' R R' g : IHist S → ℝ} (hp : ∀ n, 0 < p n)
    (hC : ∀ n, 0 < C n) (hCC : ∀ n, C n ≤ C' n) (hR' : ∀ n, 0 < R' n) (hκ : 0 ≤ κ) (hg : ∀ n, 0 ≤ g n)
    (E1 : ∀ n, p n * C n ^ (-σ) = β * ∑ s, p (ich n s) * R (ich n s) * C (ich n s) ^ (-σ))
    (E2 : ∀ n, p n * C' n ^ (-σ) = β * ∑ s, p (ich n s) * R' (ich n s) * C' (ich n s) ^ (-σ))
    (hR : ∀ n, (1 + κ * g n) * R' n ≤ R n) :
    ∃ ω : IHist S → ℝ, (∀ n, 0 < ω n) ∧ (∀ v, ω ⟨0, v⟩ = 1) ∧ (∀ n, ∑ s, ω (ich n s) = ω n) ∧
      (∀ n s, ω (ich n s) = ω n * (β * p (ich n s) * R' (ich n s) * C' (ich n s) ^ (-σ) / (p n * C' n ^ (-σ)))) ∧
      ∀ N, κ * ∑ t ∈ range N, dat (t + 1) (fun n => ω n * g n)
        ≤ (C ⟨0, Fin.elim0⟩ ^ (-σ) / C' ⟨0, Fin.elim0⟩ ^ (-σ)) - 1 := by
  have hCp : ∀ n, 0 < C' n := fun n => (hC n).trans_le (hCC n)
  have u1 : ∀ n, 0 < C n ^ (-σ) := fun n => Real.rpow_pos_of_pos (hC n) _
  have u2 : ∀ n, 0 < C' n ^ (-σ) := fun n => Real.rpow_pos_of_pos (hCp n) _
  have hx : ∀ n, 0 < p n * C' n ^ (-σ) := fun n => mul_pos (hp n) (u2 n)
  set w : IHist S → ℝ := fun n => match ipar n with
    | none => 1
    | some m => β * p n * R' n * C' n ^ (-σ) / (p m * C' m ^ (-σ)) with hw
  have hwi : ∀ n s, w (ich n s) = β * p (ich n s) * R' (ich n s) * C' (ich n s) ^ (-σ) / (p n * C' n ^ (-σ)) :=
    fun n s => by simp only [hw, ipar_ich]
  have hwp : ∀ n, 0 < w n := fun n => by
    simp only [hw]
    rcases ipar n with _ | m
    · exact one_pos
    · exact div_pos (mul_pos (mul_pos (mul_pos hβ (hp n)) (hR' n)) (u2 n)) (hx m)
  set ω : IHist S → ℝ := fun n => along w n.1 n.2 with hω
  have hωi : ∀ n s, ω (ich n s) = ω n * w (ich n s) := fun n s => along_ich w n s
  have hωp : ∀ t, ∀ v : Fin t → S, 0 < along w t v := by
    intro t
    induction t with
    | zero => exact fun _ => one_pos
    | succ t ih => exact fun v => mul_pos (ih _) (hwp ⟨t + 1, v⟩)
  have hsum : ∀ n, ∑ s, ω (ich n s) = ω n := fun n => by
    simp only [hωi]
    rw [← mul_sum]
    have h1 : ∑ s, w (ich n s) = 1 := by
      simp only [hwi]
      rw [← sum_div, div_eq_one_iff_eq (hx n).ne', E2 n, mul_sum]
      exact sum_congr rfl fun s _ => by ring
    rw [h1, mul_one]
  refine ⟨ω, fun n => hωp _ _, fun v => rfl, hsum, fun n s => by rw [hωi, hwi], fun N => ?_⟩
  -- the ratio of what a unit is worth
  set q : IHist S → ℝ := fun n => C n ^ (-σ) / C' n ^ (-σ) with hq
  have hq1 : ∀ n, 1 ≤ q n := fun n =>
    (one_le_div (u2 n)).2 (Real.rpow_le_rpow_of_nonpos (hC n) (hCC n) (by linarith))
  have hfall : ∀ n, ∑ s, (ω (ich n s) * q (ich n s) + κ * (ω (ich n s) * g (ich n s))) ≤ ω n * q n := fun n => by
    have h1 : ω n * q n = ∑ s, ω n * (β * p (ich n s) * R (ich n s) * C (ich n s) ^ (-σ) / (p n * C' n ^ (-σ))) := by
      rw [← mul_sum, ← sum_div]
      congr 1
      have h2 : ∑ s, β * p (ich n s) * R (ich n s) * C (ich n s) ^ (-σ) = p n * C n ^ (-σ) := by
        rw [E1 n, mul_sum]; exact sum_congr rfl fun s _ => by ring
      rw [h2, mul_div_mul_left _ _ (hp n).ne']
    rw [h1]
    refine sum_le_sum fun s _ => ?_
    set t := ich n s
    have h2 : β * p t * ((1 + κ * g t) * R' t) * C t ^ (-σ) / (p n * C' n ^ (-σ))
        ≤ β * p t * R t * C t ^ (-σ) / (p n * C' n ^ (-σ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR t)
        (mul_pos hβ (hp t)).le) (u1 t).le) (hx n).le
    have h3 := mul_le_mul_of_nonneg_left h2 (hωp n.1 n.2).le
    refine le_trans ?_ h3
    have h4 : along w n.1 n.2 * (β * p t * ((1 + κ * g t) * R' t) * C t ^ (-σ) / (p n * C' n ^ (-σ)))
        = (1 + κ * g t) * (ω t * q t) := by
      have e1 : w t = β * p t * R' t * C' t ^ (-σ) / (p n * C' n ^ (-σ)) := hwi n s
      rw [show ω t = ω n * w t from hωi n s, e1]
      have := (u2 t).ne'
      have := (hx n).ne'
      simp only [hq, hω]
      field_simp
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_left (hq1 t) (mul_nonneg (mul_nonneg hκ (hg t)) (hωp t.1 t.2).le)
    have h6 : ω t = along w t.1 t.2 := rfl
    rw [← h6] at h5
    linarith
  have hmain : ∀ N, dat N (fun n => ω n * q n) + κ * ∑ t ∈ range N, dat (t + 1) (fun n => ω n * g n)
      ≤ dat 0 fun n => ω n * q n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, mul_add]
      have h1 : dat (N + 1) (fun n => ω n * q n) + κ * dat (N + 1) (fun n => ω n * g n)
          ≤ dat N fun n => ω n * q n := by
        rw [dat_succ, dat_succ]
        unfold dat
        rw [mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun v _ => ?_
        have := hfall ⟨N, v⟩
        rw [sum_add_distrib, ← mul_sum] at this
        exact this
      linarith
  have hone : ∀ N, dat N ω = 1 := fun N => by
    induction N with
    | zero => unfold dat; rw [sum_congr rfl fun v _ => show ω ⟨0, v⟩ = 1 from rfl]; simp
    | succ N ih => rw [dat_succ]; simpa only [hsum] using ih
  have h1 := hmain N
  have h2 : (1 : ℝ) ≤ dat N fun n => ω n * q n := by
    rw [← hone N]
    exact dat_mono fun n _ => le_mul_of_one_le_right (hωp _ _).le (hq1 n)
  have h3 : dat 0 (fun n => ω n * q n) = q ⟨0, Fin.elim0⟩ := by
    unfold dat
    rw [Fintype.sum_unique]
    have e : (default : Fin 0 → S) = Fin.elim0 := Subsingleton.elim _ _
    rw [e]
    show 1 * _ = _
    rw [one_mul]
  rw [h3] at h1
  show _ ≤ q ⟨0, Fin.elim0⟩ - 1
  linarith

end Abstract

/-! ## Two first capitals in one economy -/

section Core

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **The same economy with another first capital.** -/
def atStart (W : VInf S I κ J) (K : ℝ) : VInf S I κ J := { W with P := { W.P with K0 := K } }

instance (W : VInf S I κ J) (K : ℝ) [h : W.Plain] : (atStart W K).Plain := ⟨h.1, h.2, h.3, h.4, h.5⟩

/-- **Two starts.** One economy with first capital `K0`, and the same with first capital `K'`. Each has an equilibrium with no last date, in one
band, with people in proportion. They have the same split at every node, and **the same path of compute**. The last is a
condition and not a result: with compute that is short, two first capitals give two rents, and people may vote for two paths of
compute. It holds when compute is never short and does not wear out (`two_starts`). -/
structure Two (W : VInf S I κ J) (K' lbar : ℝ) (k : ℕ) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ)
    (z' : Plan (IHist S)) (a' : I → IHist S → ℝ) (m0 M cT : ℝ) : Prop where
  one : Setting W lbar k c z a m0 M cT
  two : Setting (atStart W K') lbar k c z' a' m0 M cT
  bot : m0 ≤ W.P.K0
  top0 : W.P.K0 ≤ M
  bot' : m0 ≤ K'
  top : K' ≤ M
  capbot : cT ≤ capTot W.P
  split : ∀ n, z n 2 = z' n 2
  path : ∀ n, z n 1 = z' n 1

variable {W : VInf S I κ J} {lbar c m0 M cT K' : ℝ} {k : ℕ} {z z' : Plan (IHist S)} {a a' : I → IHist S → ℝ}

omit [Fintype S] in
theorem kN_ich (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (n : IHist S) (s : S) :
    kN (W.full c) plain z (ich n s) = z n 0 := by
  unfold kN; rw [show (W.full c).tr.par (ich n s) = some n from ipar_ich n s]; rfl

/-- Capital stays in the band. -/
theorem K_band (h : Setting W lbar k c z a m0 M cT) (h1 : m0 ≤ W.P.K0) (h2 : W.P.K0 ≤ M) (n : IHist S) :
    m0 ≤ kN (W.full c) plain z n ∧ kN (W.full c) plain z n ≤ M := by
  unfold kN
  rcases (W.full c).tr.par n with _ | p
  · exact ⟨h1, h2⟩
  · exact h.band p

theorem C_band (h : Setting W lbar k c z a m0 M cT) (h1 : cT ≤ capTot W.P) (n : IHist S) :
    cT ≤ cap (W.full c) z n := by
  unfold cap
  rcases (W.full c).tr.par n with _ | p
  · exact h1
  · exact h.cap p

/-- What a claim returns, written out. -/
theorem ret_eq (h : Setting W lbar k c z a m0 M cT) (n : IHist S) :
    W.r c z n = ((W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n
      + (rnN (W.full c) plain z n - iN (W.full c) plain z n)) / kN (W.full c) plain z n + (1 - W.P.δ) := by
  have hK := (h.links n).owned.1.ne'
  show capI (W.full c) plain z n / _ = _
  have e : capI (W.full c) plain z n = (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n
      + (rnN (W.full c) plain z n - iN (W.full c) plain z n) + (1 - W.P.δ) * kN (W.full c) plain z n := rfl
  rw [e]; field_simp

/-- What is eaten together, written out. -/
theorem eat_eq (h : Setting W lbar k c z a m0 M cT) (n : IHist S) :
    allEat W c z n = (W.prod.α + W.prod.ω - W.lam n) * yN (W.full c) plain z n
      + (rnN (W.full c) plain z n - iN (W.full c) plain z n) + (1 - W.P.δ) * kN (W.full c) plain z n - z n 0 := by
  have hK := (h.links n).owned.1.ne'
  have e1 : W.r c z n * kN (W.full c) plain z n = capI (W.full c) plain z n := by
    show capI (W.full c) plain z n / _ * _ = _
    exact div_mul_cancel₀ _ hK
  have e2 : capI (W.full c) plain z n = (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n
      + (rnN (W.full c) plain z n - iN (W.full c) plain z n) + (1 - W.P.δ) * kN (W.full c) plain z n := rfl
  have e3 : wgN (W.full c) plain z n = (W.prod.ω - (1 - z n 2) * W.lam n) * yN (W.full c) plain z n := rfl
  unfold allEat; rw [e1, e2, e3]; ring

theorem eat_pos (h : Setting W lbar k c z a m0 M cT) [W.Plain] [Nonempty S] [Nonempty I] (n : IHist S) :
    0 < allEat W c z n := by
  obtain ⟨j⟩ := ‹Nonempty I›
  exact pos_of_mul_pos_right (by rw [← h.eats j n]; exact h.votes.pos j n) (h.ℓ_pos j).le

/-- Where financing is shut nobody can add to capital. -/
theorem keeps (h : Setting W lbar k c z a m0 M cT) [W.Plain] [Nonempty S] [Nonempty I] {n : IHist S}
    (hshut : W.kap n = 0) : z n 0 ≤ (1 - W.P.δ) * kN (W.full c) plain z n := by
  obtain ⟨j⟩ := ‹Nonempty I›
  have h1 := (h.votes.limits j n).2 hshut
  rw [h.holds j n, alike_share h.base h.ok h.alike h.votes n j] at h1
  have h2 : W.ℓ j * z n 0 ≤ W.ℓ j * ((1 - W.P.δ) * kN (W.full c) plain z n) := by
    refine h1.trans (le_of_eq ?_)
    show (1 - W.P.δ) * _ = _
    ring
  exact le_of_mul_le_mul_left h2 (h.ℓ_pos j)

/-- **Saving at the margin, through closures (PROVED)**, for what everybody eats together. -/
theorem euler_all (h : Setting W lbar k c z a m0 M cT) [W.Plain] [Nonempty S] (j : I) (n : IHist S) :
    W.pr n * (allEat W c z n ^ (-W.σ j) * claimPrice W c z a k j n)
      = W.P.β j * ∑ s, W.pr (ich n s) * (allEat W c z (ich n s) ^ (-W.σ j)
        * ((W.r c z (ich n s) - (1 - W.P.δ)) + (1 - W.P.δ) * claimPrice W c z a k j (ich n s))) := by
  have : Nonempty I := ⟨j⟩
  have h1 := wt_mean h.ok h.votes j (claimPrice W c z a k j) n
  rw [← (price_is_mean h.base h.ok h.votes (h.held j) n).1] at h1
  have hE := eat_pos h
  have hℓ := h.ℓ_pos j
  have hx := Real.rpow_pos_of_pos hℓ (-W.σ j)
  have hβ := pow_pos (h.base.reg.β_pos j) n.1
  have e : ∀ m, eatN W c z a j m ^ (-W.σ j) = W.ℓ j ^ (-W.σ j) * allEat W c z m ^ (-W.σ j) := fun m => by
    rw [h.eats j m, Real.mul_rpow hℓ.le (hE m).le]
  unfold wt paysAt at h1
  simp only [e] at h1
  have e2 : ∑ s, W.P.β j ^ (ich n s).1 * W.pr (ich n s) * (W.ℓ j ^ (-W.σ j) * allEat W c z (ich n s) ^ (-W.σ j))
      * (W.r c z (ich n s) + (1 - W.P.δ) * (claimPrice W c z a k j (ich n s) - 1))
      = W.P.β j ^ n.1 * W.ℓ j ^ (-W.σ j) * (W.P.β j * ∑ s, W.pr (ich n s) * (allEat W c z (ich n s) ^ (-W.σ j)
        * ((W.r c z (ich n s) - (1 - W.P.δ)) + (1 - W.P.δ) * claimPrice W c z a k j (ich n s)))) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [show (ich n s).1 = n.1 + 1 from rfl, pow_succ]; ring
  rw [e2] at h1
  refine mul_left_cancel₀ (mul_pos hβ hx).ne' ?_
  rw [← h1]; ring

/-- One floor and one top on what is eaten. -/
theorem eat_band (h : Setting W lbar k c z a m0 M cT) (h1 : m0 ≤ W.P.K0) (h2 : W.P.K0 ≤ M)
    [W.Plain] [Nonempty S] [Nonempty I] :
    (∃ fl > 0, ∀ n, fl ≤ allEat W c z n) ∧ ∀ n, allEat W c z n ≤ W.prod.top M + M := by
  constructor
  · obtain ⟨j⟩ := ‹Nonempty I›
    obtain ⟨yl, hyl, hyl'⟩ := CompleteLoopAmendForever.income_floor h.base h.ok h.m0_pos h.cT_pos
      h.votes.split_mem (fun n => (h.band n).1) h.cap j (h.ℓ_pos j) (c := c)
    have hfl := even_floor h.base h.ok h.votes (fun n =>
      (by linarith [h.base.δ_lt_one] : (0 : ℝ) ≤ 1 - W.P.δ).trans
        (CompleteLoopGroupExit.return_left h.base (h.links n))) hyl hyl'
    have hf0 := mul_pos hyl (Real.rpow_pos_of_pos (by linarith [h.base.β_lt_one j] : 0 < 1 - W.P.β j)
      (1 / (W.σ j - 1)))
    refine ⟨_, div_pos hf0 (h.ℓ_pos j), fun n => ?_⟩
    rw [div_le_iff₀ (h.ℓ_pos j), mul_comm (allEat W c z n), ← h.eats j n]
    exact hfl n
  · intro n
    have hK := K_band h h1 h2 n
    have hK0 := (h.links n).owned.1
    have h4 := (h.eat_range n).2.1
    have h5 : yN (W.full c) plain z n ≤ W.prod.top M :=
      (h.base.mreg.Y_le_top (h.links n).room hK0).trans (h.base.mreg.top_mono hK0 hK.2)
    have h6 := mul_nonneg h.base.δ_pos.le hK0.le
    linarith [hK.2]

variable [W.Plain] [Nonempty S] [Nonempty I]

namespace Two

variable (h : Two W K' lbar k c z a z' a' m0 M cT)
include h

omit [W.Plain] [Nonempty S] [Nonempty I] in
theorem cap_same (n : IHist S) : cap ((atStart W K').full c) z' n = cap (W.full c) z n := by
  unfold cap
  rcases h0 : ipar n with _ | p
  · rw [show ((atStart W K').full c).tr.par n = none from h0, show (W.full c).tr.par n = none from h0]; rfl
  · rw [show ((atStart W K').full c).tr.par n = some p from h0, show (W.full c).tr.par n = some p from h0]
    exact (h.path p).symm

omit [W.Plain] [Nonempty I] in
theorem inv_same (n : IHist S) : iN ((atStart W K').full c) plain z' n = iN (W.full c) plain z n := by
  have g1 := h.one.votes.build n
  have g2 := h.two.votes.build n
  unfold capOut at g1 g2
  rw [ite_eq_left (inner_full n)] at g1 g2
  rw [← h.path, g1, h.cap_same] at g2
  have g3 := add_left_cancel g2
  exact ((div_left_inj' (show (W.full c).bc ≠ 0 from h.one.base.bc_pos.ne')).1 g3).symm

omit [W.Plain] [Nonempty S] [Nonempty I] in
/-- More capital makes more and earns compute more, by amounts that a gap in capital bounds. -/
theorem out_gap {n : IHist S} (hK : kN (W.full c) plain z n ≤ kN ((atStart W K').full c) plain z' n) :
    yN (W.full c) plain z n ≤ yN ((atStart W K').full c) plain z' n ∧
    rnN (W.full c) plain z n ≤ rnN ((atStart W K').full c) plain z' n ∧
    yN ((atStart W K').full c) plain z' n - yN (W.full c) plain z n
      ≤ W.prod.top M / m0 * (kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n) ∧
    rnN ((atStart W K').full c) plain z' n - rnN (W.full c) plain z n
      ≤ W.prod.γ * (yN ((atStart W K').full c) plain z' n - yN (W.full c) plain z n) := by
  have H := h.one.base.mreg
  have hC := (h.one.links n).room
  have hK0 := (h.one.links n).owned.1
  have hK1 : 0 < kN ((atStart W K').full c) plain z' n := hK0.trans_le hK
  have hKb := K_band h.one h.bot h.top0 n
  have eY : yN ((atStart W K').full c) plain z' n
      = W.prod.Y (cap (W.full c) z n) (kN ((atStart W K').full c) plain z' n) := by
    rw [← h.cap_same]; rfl
  have eR : rnN ((atStart W K').full c) plain z' n
      = W.prod.rn (cap (W.full c) z n) (kN ((atStart W K').full c) plain z' n) := by
    rw [← h.cap_same]; rfl
  rw [eY, eR]
  have eY0 : yN (W.full c) plain z n = W.prod.Y (cap (W.full c) z n) (kN (W.full c) plain z n) := rfl
  have eR0 : rnN (W.full c) plain z n = W.prod.rn (cap (W.full c) z n) (kN (W.full c) plain z n) := rfl
  rw [eY0, eR0]
  refine ⟨H.Y_mono hC le_rfl hK0 hK, rent_mono H hC hK0 hK, ?_, ?_⟩
  · have h1 := H.Y_div_anti hC hK0 hK
    rw [div_le_iff₀ hK1] at h1
    have h2 : W.prod.Y (cap (W.full c) z n) (kN (W.full c) plain z n) / kN (W.full c) plain z n
        ≤ W.prod.top M / m0 :=
      div_le_div₀ ((H.Y_pos hC hK0).le.trans ((H.Y_le_top hC hK0).trans (H.top_mono hK0 hKb.2)))
        ((H.Y_le_top hC hK0).trans (H.top_mono hK0 hKb.2)) h.one.m0_pos hKb.1
    have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hK)
    have h4 := div_mul_cancel₀ (W.prod.Y (cap (W.full c) z n) (kN (W.full c) plain z n)) hK0.ne'
    rw [mul_sub, h4] at h3
    linarith
  · rw [H.rn_eq hC hK0, H.rn_eq hC hK1]
    have := mul_le_mul_of_nonneg_left (min_le_min_right (cap (W.full c) z n) (H.D_mono hK0 hK)) H.uc_pos.le
    linarith

omit [W.Plain] [Nonempty I] in
/-- What more capital leaves to eat or to carry on. -/
theorem left_gap {n : IHist S} (hK : kN (W.full c) plain z n ≤ kN ((atStart W K').full c) plain z' n) :
    allEat W c z n + z n 0 + (1 - W.P.δ) * (kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n)
      ≤ allEat (atStart W K') c z' n + z' n 0 ∧
    allEat (atStart W K') c z' n + z' n 0 ≤ allEat W c z n + z n 0
      + (W.prod.top M / m0 + 1) * (kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n) := by
  obtain ⟨g1, g2, g3, g4⟩ := h.out_gap hK
  have hY : 0 < yN (W.full c) plain z n := h.one.base.mreg.Y_pos (h.one.links n).room (h.one.links n).owned.1
  have hlev : 0 ≤ W.prod.α + W.prod.ω - W.lam n := (pos_of_mul_pos_left (h.one.eat_range n).2.2.2 hY.le).le
  have hl0 := h.one.ok.lam_nonneg n
  have hsh := h.one.base.mreg.shares
  have e2 : allEat (atStart W K') c z' n = (W.prod.α + W.prod.ω - W.lam n) * yN ((atStart W K').full c) plain z' n
      + (rnN ((atStart W K').full c) plain z' n - iN ((atStart W K').full c) plain z' n)
      + (1 - W.P.δ) * kN ((atStart W K').full c) plain z' n - z' n 0 := eat_eq h.two n
  rw [eat_eq h.one n, e2, h.inv_same]
  have h1 := mul_le_mul_of_nonneg_left g1 hlev
  have h2 := mul_le_mul_of_nonneg_right (show W.prod.α + W.prod.ω - W.lam n + W.prod.γ ≤ 1 by linarith)
    (sub_nonneg.2 g1)
  have h3 := mul_nonneg h.one.base.δ_pos.le (sub_nonneg.2 hK)
  constructor <;> linarith

omit [W.Plain] [Nonempty I] in
/-- **A gap in capital is a gap in returns (PROVED)**, by a named amount for each unit. -/
theorem ret_gap {e : ℝ} (he0 : 0 ≤ e) (he : Falls W.prod e)
    (hbig : W.prod.γ < (W.prod.α + W.prod.γ - W.thi * lbar) * e) {n : IHist S}
    (hK : kN (W.full c) plain z n ≤ kN ((atStart W K').full c) plain z' n) :
    (atStart W K').r c z' n + W.prod.Y cT m0 / M / M * ((W.prod.α + W.prod.γ - W.thi * lbar) * e - W.prod.γ)
      * (kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n) ≤ W.r c z n := by
  have H := h.one.base.mreg
  have hC := (h.one.links n).room
  have hK0 := (h.one.links n).owned.1
  have hK1 : 0 < kN ((atStart W K').full c) plain z' n := hK0.trans_le hK
  have hKb := K_band h.one h.bot h.top0 n
  have hKb' := K_band h.two h.bot' h.top n
  have hM : 0 < M := hK0.trans_le hKb.2
  have hY1 : 0 < W.prod.Y cT m0 := H.Y_pos h.one.cT_pos h.one.m0_pos
  have hlev : z n 2 * W.lam n ≤ W.thi * lbar :=
    mul_le_mul ((W.full c).wide (h.one.votes.split_mem n)).2 (h.one.ok.lam_le n) (h.one.ok.lam_nonneg n)
      (h.one.base.tlo_nonneg.trans h.one.base.tlo_le)
  set d := (W.prod.α + W.prod.γ - W.thi * lbar) * e - W.prod.γ with hd
  have hd0 : 0 < d := by linarith
  have g1 := return_falls H he (t := z n 2 * W.lam n) (i := iN (W.full c) plain z n) hC hK0 hK
    (by linarith [h.one.base.cap_ok]) ((h.one.links n).capacity.2.1.trans_eq (by rw [topUpN_zero _ _ _ h.one.rent_only, add_zero]; rfl))
  have r1 : W.r c z n = _ := ret_eq h.one n
  have r2 : (atStart W K').r c z' n = ((W.prod.α - z n 2 * W.lam n) * W.prod.Y (cap (W.full c) z n)
      (kN ((atStart W K').full c) plain z' n) + (W.prod.rn (cap (W.full c) z n)
      (kN ((atStart W K').full c) plain z' n) - iN (W.full c) plain z n)) / kN ((atStart W K').full c) plain z' n
      + (1 - W.P.δ) := by
    rw [ret_eq h.two n, ← h.split, h.inv_same, ← h.cap_same]; rfl
  have x1 : W.prod.Y cT m0 / M ≤ W.prod.Y (cap (W.full c) z n) (kN (W.full c) plain z n) / kN (W.full c) plain z n :=
    div_le_div₀ (H.Y_pos hC hK0).le (H.Y_mono h.one.cT_pos (C_band h.one h.capbot n) h.one.m0_pos hKb.1) hK0 hKb.2
  have x2 : (kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n) / M
      ≤ 1 - kN (W.full c) plain z n / kN ((atStart W K').full c) plain z' n := by
    have e1 : 1 - kN (W.full c) plain z n / kN ((atStart W K').full c) plain z' n
        = (kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n)
          / kN ((atStart W K').full c) plain z' n := by
      field_simp
    rw [e1]
    exact div_le_div₀ (sub_nonneg.2 hK) le_rfl hK1 hKb'.2
  have x3 : d ≤ (W.prod.α + W.prod.γ - z n 2 * W.lam n) * e - W.prod.γ := by
    have := mul_le_mul_of_nonneg_right (show W.prod.α + W.prod.γ - W.thi * lbar
      ≤ W.prod.α + W.prod.γ - z n 2 * W.lam n by linarith) he0
    linarith
  have y1 := div_pos hY1 hM
  have y2 : 0 ≤ (kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n) / M :=
    div_nonneg (sub_nonneg.2 hK) hM.le
  have g2 := mul_le_mul (mul_le_mul x1 x2 y2 (y1.le.trans x1)) x3 hd0.le
    (mul_nonneg (y1.le.trans x1) (y2.trans x2))
  have e3 : W.prod.Y cT m0 / M / M * d * (kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n)
      = W.prod.Y cT m0 / M * ((kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n) / M) * d := by ring
  rw [e3, r1, r2]
  have e4 : yN (W.full c) plain z n = W.prod.Y (cap (W.full c) z n) (kN (W.full c) plain z n) := rfl
  have e5 : rnN (W.full c) plain z n = W.prod.rn (cap (W.full c) z n) (kN (W.full c) plain z n) := rfl
  rw [e4, e5]
  linarith

end Two

omit [W.Plain] [Nonempty S] [Nonempty I] in
/-- One top on what claims return. -/
theorem ret_top (h : Setting W lbar k c z a m0 M cT) (h1 : m0 ≤ W.P.K0) (h2 : W.P.K0 ≤ M) (n : IHist S) :
    W.r c z n ≤ (W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1 := by
  have H := h.base.mreg
  have hC := (h.links n).room
  have hK0 := (h.links n).owned.1
  have hKb := K_band h h1 h2 n
  have hY : 0 < yN (W.full c) plain z n := H.Y_pos hC hK0
  have hYt : yN (W.full c) plain z n ≤ W.prod.top M := (H.Y_le_top hC hK0).trans (H.top_mono hK0 hKb.2)
  have g1 : rnN (W.full c) plain z n ≤ W.prod.γ * yN (W.full c) plain z n := rn_le H hC hK0
  have g2 := (h.links n).capacity.1
  have g3 : 0 ≤ z n 2 * W.lam n := mul_nonneg (h.base.tlo_nonneg.trans
    ((W.full c).wide (h.votes.split_mem n)).1) (h.ok.lam_nonneg n)
  have g4 := mul_nonneg g3 hY.le
  have hαγ : 0 < W.prod.α + W.prod.γ := add_pos H.α_pos H.γ_pos
  rw [ret_eq h n]
  have g5 : ((W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n
      + (rnN (W.full c) plain z n - iN (W.full c) plain z n)) / kN (W.full c) plain z n
      ≤ (W.prod.α + W.prod.γ) * W.prod.top M / m0 := by
    have g6 := mul_le_mul_of_nonneg_left hYt hαγ.le
    exact div_le_div₀ (mul_nonneg hαγ.le (hY.le.trans hYt)) (by linarith) h.m0_pos hKb.1
  linarith [h.base.δ_pos]

/-- The part by which a unit of a gap in capital raises the return. -/
noncomputable def gapRate (W : VInf S I κ J) (lbar m0 M cT e : ℝ) : ℝ :=
  W.prod.Y cT m0 / M / M * ((W.prod.α + W.prod.γ - W.thi * lbar) * e - W.prod.γ)
    / ((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1)

omit [W.Plain] [Nonempty S] [Nonempty I] in
theorem Two.rate_pos (h : Two W K' lbar k c z a z' a' m0 M cT) {e : ℝ}
    (hbig : W.prod.γ < (W.prod.α + W.prod.γ - W.thi * lbar) * e) : 0 < gapRate W lbar m0 M cT e := by
  have H := h.one.base.mreg
  have hM : 0 < M := h.one.m0_pos.trans_le (h.bot.trans h.top0)
  have hT : 0 < W.prod.top M := (H.Y_pos h.one.cT_pos hM).trans_le (H.Y_le_top h.one.cT_pos hM)
  exact div_pos (mul_pos (div_pos (div_pos (H.Y_pos h.one.cT_pos h.one.m0_pos) hM) hM) (by linarith))
    (by linarith [div_pos (mul_pos (add_pos H.α_pos H.γ_pos) hT) h.one.m0_pos])

omit [W.Plain] [Nonempty I] in
theorem Two.ret_part (h : Two W K' lbar k c z a z' a' m0 M cT) {e : ℝ} (he0 : 0 ≤ e) (he : Falls W.prod e)
    (hbig : W.prod.γ < (W.prod.α + W.prod.γ - W.thi * lbar) * e) {n : IHist S}
    (hK : kN (W.full c) plain z n ≤ kN ((atStart W K').full c) plain z' n) {x : ℝ}
    (hx : x ≤ (atStart W K').r c z' n) :
    (1 + gapRate W lbar m0 M cT e * (kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n)) * x
      ≤ x + (W.r c z n - (atStart W K').r c z' n) := by
  have h1 := h.ret_gap he0 he hbig hK
  have h2 : (atStart W K').r c z' n ≤ (W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1 :=
    ret_top h.two h.bot' h.top n
  have h3 := h.rate_pos hbig
  have hR : 0 < (W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1 := by
    have H := h.one.base.mreg
    have hM : 0 < M := h.one.m0_pos.trans_le (h.bot.trans h.top0)
    have hT : 0 < W.prod.top M := (H.Y_pos h.one.cT_pos hM).trans_le (H.Y_le_top h.one.cT_pos hM)
    linarith [div_pos (mul_pos (add_pos H.α_pos H.γ_pos) hT) h.one.m0_pos]
  have h4 := mul_le_mul_of_nonneg_left (hx.trans h2) (mul_nonneg h3.le (sub_nonneg.2 hK))
  have h5 : gapRate W lbar m0 M cT e * ((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1)
      = W.prod.Y cT m0 / M / M * ((W.prod.α + W.prod.γ - W.thi * lbar) * e - W.prod.γ) :=
    div_mul_cancel₀ _ hR.ne'
  have h6 : gapRate W lbar m0 M cT e * (kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n)
      * ((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1)
      = W.prod.Y cT m0 / M / M * ((W.prod.α + W.prod.γ - W.thi * lbar) * e - W.prod.γ)
        * (kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n) := by rw [← h5]; ring
  linarith

omit [W.Plain] [Nonempty S] [Nonempty I] in
/-- Seen from the other economy. -/
theorem Two.swap (h : Two W K' lbar k c z a z' a' m0 M cT) :
    Two (atStart W K') W.P.K0 lbar k c z' a' z a m0 M cT :=
  ⟨h.two, h.one, h.bot', h.top, h.bot, h.top0, h.capbot, fun n => (h.split n).symm, fun n => (h.path n).symm⟩

/-- **At any node, more capital is more to eat (PROVED)**, through closures too. -/
theorem eat_order (h : Two W K' lbar k c z a z' a' m0 M cT) {e : ℝ} (he0 : 0 ≤ e) (he : Falls W.prod e)
    (hbig : W.prod.γ < (W.prod.α + W.prod.γ - W.thi * lbar) * e) {n : IHist S}
    (hK : kN (W.full c) plain z n ≤ kN ((atStart W K').full c) plain z' n) :
    allEat W c z n ≤ allEat (atStart W K') c z' n := by
  obtain ⟨j⟩ := id ‹Nonempty I›
  have hd0 : 0 < 1 - W.P.δ := by linarith [h.one.base.δ_lt_one]
  have hσ : 0 < W.σ j := by linarith [h.one.base.σ_gt_one j]
  obtain ⟨⟨fl, hfl, hfl'⟩, -⟩ := eat_band h.two h.bot' h.top
  have htop := (eat_band h.one h.bot h.top0).2
  have hp1 := fun n => (price_is_mean h.one.base h.one.ok h.one.votes (h.one.held j) n).2
  have hp2 := fun n => (price_is_mean h.two.base h.two.ok h.two.votes (h.two.held j) n).2
  have hr' : ∀ n, 0 < (atStart W K').r c z' n - (1 - W.P.δ) := fun n => by
    have h1 := (h.two.eat_range n).2.2.1
    have hK := (h.two.links n).owned.1
    have hY := h.two.base.mreg.Y_pos (h.two.links n).room hK
    have h2 := div_pos (mul_pos (h.two.links n).covers.1 hY) hK
    have h3 : (1 - W.P.δ) + _ ≤ (atStart W K').r c z' n := h1
    have h4 : 0 < ((atStart W K').prod.α - z' n 2 * (atStart W K').lam n) * yN ((atStart W K').full c) plain z' n
      / kN ((atStart W K').full c) plain z' n := h2
    linarith
  have hfull : ∀ n, claimPrice W c z a k j n ≠ 1 → W.kap n = 0 ∧ z n 0 = (1 - W.P.δ) * kN (W.full c) plain z n :=
    fun n h1 => (h.one.full_iff j n).1 (by by_contra h2; exact h1 ((claim_fix h.one.ok j n).2 h2))
  have hfull' : ∀ n, claimPrice (atStart W K') c z' a' k j n ≠ 1 → W.kap n = 0 ∧
      z' n 0 = (1 - W.P.δ) * kN ((atStart W K').full c) plain z' n :=
    fun n h1 => (h.two.full_iff j n).1 (by by_contra h2; exact h1 ((claim_fix h.two.ok j n).2 h2))
  exact order_abs (n := n) (d := 1 - W.P.δ) (r := fun n => W.r c z n - (1 - W.P.δ))
      (r' := fun n => (atStart W K').r c z' n - (1 - W.P.δ)) (row := row (itree S) W.kap) (shut := fun n => W.kap n ≠ 1) (k := k) hσ
      (h.one.base.reg.β_pos j) hd0 (by linarith [h.one.base.δ_pos]) (h.rate_pos hbig) hfl h.one.ok.rows
      (fun n s hs => by
        rw [row_eq, ite_eq_right hs]
        unfold rowBefore; rw [show (itree S).par (ich n s) = some n from ipar_ich n s])
      h.one.ok.pr_pos hr' (eat_pos h.one) hfl' htop hp1 hp2 (euler_all h.one j) (euler_all h.two j)
      (fun n hn => by
        have h1 : W.kap n = 1 := by by_contra h2; exact hn h2
        constructor
        · by_contra h2; exact zero_ne_one ((hfull n h2).1.symm.trans h1)
        · by_contra h2; exact zero_ne_one ((hfull' n h2).1.symm.trans h1))
      (fun n s hK => by
        rw [kN_ich, kN_ich]
        have h1 := (h.left_gap hK).1
        have h2 := mul_nonneg hd0.le (sub_nonneg.2 hK)
        linarith)
      (fun n h1 hK => by
        obtain ⟨h2, h3⟩ := hfull n h1
        have h4 := (h.left_gap hK).1
        have h5 : z' n 0 ≤ (1 - W.P.δ) * kN ((atStart W K').full c) plain z' n := keeps h.two h2
        linarith)
      (fun n s h1 hK => by
        obtain ⟨h2, h3⟩ := hfull' n h1
        rw [kN_ich, kN_ich, h3]
        linarith [keeps h.one h2])
      (fun n hK => by
        have h1 := h.ret_part he0 he hbig hK (x := (atStart W K').r c z' n - (1 - W.P.δ)) (by linarith)
        linarith)
      (fun n hK => by
        have h1 := h.ret_part he0 he hbig hK le_rfl
        simp only [sub_add_cancel]
        linarith)
      hK

/-- **And a claim is worth no more to hold (PROVED)**: what a unit is worth, times what an old claim costs. -/
theorem worth_order (h : Two W K' lbar k c z a z' a' m0 M cT) {e : ℝ} (he0 : 0 ≤ e) (he : Falls W.prod e)
    (hbig : W.prod.γ < (W.prod.α + W.prod.γ - W.thi * lbar) * e) (j : I) : ∀ (i : ℕ) (n : IHist S),
    k ≤ row (itree S) W.kap n + i → kN (W.full c) plain z n ≤ kN ((atStart W K').full c) plain z' n →
    allEat (atStart W K') c z' n ^ (-W.σ j) * claimPrice (atStart W K') c z' a' k j n
      ≤ allEat W c z n ^ (-W.σ j) * claimPrice W c z a k j n := by
  have hd0 : 0 < 1 - W.P.δ := by linarith [h.one.base.δ_lt_one]
  have hσ : 0 < W.σ j := by linarith [h.one.base.σ_gt_one j]
  have hp1 := fun n => (price_is_mean h.one.base h.one.ok h.one.votes (h.one.held j) n).2
  have hE := eat_pos h.one
  have hu : ∀ {n}, kN (W.full c) plain z n ≤ kN ((atStart W K').full c) plain z' n →
      allEat (atStart W K') c z' n ^ (-W.σ j) ≤ allEat W c z n ^ (-W.σ j) := fun {n} hK =>
    Real.rpow_le_rpow_of_nonpos (hE n) (eat_order h he0 he hbig hK) (by linarith)
  have hu0 : ∀ n, 0 < allEat W c z n ^ (-W.σ j) := fun n => Real.rpow_pos_of_pos (hE n) _
  -- where the richer economy's price is one there is nothing to show
  have easy : ∀ n, claimPrice (atStart W K') c z' a' k j n = 1 →
      kN (W.full c) plain z n ≤ kN ((atStart W K').full c) plain z' n →
      allEat (atStart W K') c z' n ^ (-W.σ j) * claimPrice (atStart W K') c z' a' k j n
        ≤ allEat W c z n ^ (-W.σ j) * claimPrice W c z a k j n := fun n h1 hK => by
    rw [h1, mul_one]
    exact (hu hK).trans (le_mul_of_one_le_right (hu0 n).le (hp1 n))
  have step : ∀ n, claimPrice (atStart W K') c z' a' k j n ≠ 1 →
      kN (W.full c) plain z n ≤ kN ((atStart W K').full c) plain z' n →
      W.kap n = 0 ∧ ∀ s, kN (W.full c) plain z (ich n s) ≤ kN ((atStart W K').full c) plain z' (ich n s) :=
    fun n h1 hK => by
      obtain ⟨h2, h3⟩ : W.kap n = 0 ∧ z' n 0 = (1 - W.P.δ) * kN ((atStart W K').full c) plain z' n :=
        (h.two.full_iff j n).1 (by by_contra h2; exact h1 ((claim_fix h.two.ok j n).2 h2))
      refine ⟨h2, fun s => ?_⟩
      rw [kN_ich, kN_ich, h3]
      exact (keeps h.one h2).trans (mul_le_mul_of_nonneg_left hK hd0.le)
  intro i
  induction i with
  | zero =>
    intro n hi hK
    by_cases h1 : claimPrice (atStart W K') c z' a' k j n = 1
    · exact easy n h1 hK
    · -- the last closure in a row: the next nodes are open
      obtain ⟨h2, h3⟩ := step n h1 hK
      refine le_of_mul_le_mul_left ?_ (h.one.ok.pr_pos n)
      rw [euler_all h.one j n]
      refine (euler_all h.two j n).le.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left ?_ (h.one.ok.pr_pos _).le) (h.one.base.reg.β_pos j).le)
      have h4 : claimPrice (atStart W K') c z' a' k j (ich n s) = 1 := by
        by_contra h5
        have h6 := (step _ h5 (h3 s)).1
        have h7 := h.one.ok.rows (ich n s)
        rw [row_eq, ite_eq_right (by rw [h6]; exact zero_ne_one)] at h7
        unfold rowBefore at h7
        rw [show (itree S).par (ich n s) = some n from ipar_ich n s] at h7
        dsimp only at h7
        omega
      have h5 := easy _ h4 (h3 s)
      have h6 := h.ret_part he0 he hbig (h3 s) (x := (0 : ℝ)) (hd0.le.trans
        (CompleteLoopGroupExit.return_left h.two.base (h.two.links _)))
      have h7 := CompleteLoopGroupExit.return_left h.two.base (h.two.links (ich n s))
      have h8 := mul_le_mul (hu (h3 s)) (show (atStart W K').r c z' (ich n s) - (1 - W.P.δ)
        ≤ W.r c z (ich n s) - (1 - W.P.δ) by linarith) (sub_nonneg.2 h7) (hu0 _).le
      have h9 := mul_le_mul_of_nonneg_left h5 hd0.le
      show allEat (atStart W K') c z' (ich n s) ^ (-W.σ j) * (((atStart W K').r c z' (ich n s) - (1 - W.P.δ))
        + (1 - W.P.δ) * claimPrice (atStart W K') c z' a' k j (ich n s)) ≤ _
      linarith
  | succ i ih =>
    intro n hi hK
    by_cases h1 : claimPrice (atStart W K') c z' a' k j n = 1
    · exact easy n h1 hK
    · obtain ⟨h2, h3⟩ := step n h1 hK
      refine le_of_mul_le_mul_left ?_ (h.one.ok.pr_pos n)
      rw [euler_all h.one j n]
      refine (euler_all h.two j n).le.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left ?_ (h.one.ok.pr_pos _).le) (h.one.base.reg.β_pos j).le)
      have h5 : allEat (atStart W K') c z' (ich n s) ^ (-W.σ j) * claimPrice (atStart W K') c z' a' k j (ich n s)
          ≤ allEat W c z (ich n s) ^ (-W.σ j) * claimPrice W c z a k j (ich n s) := by
        by_cases h4 : claimPrice (atStart W K') c z' a' k j (ich n s) = 1
        · exact easy _ h4 (h3 s)
        · refine ih _ ?_ (h3 s)
          rw [row_eq, ite_eq_right (by rw [(step _ h4 (h3 s)).1]; exact zero_ne_one)]
          unfold rowBefore
          rw [show (itree S).par (ich n s) = some n from ipar_ich n s]
          dsimp only
          omega
      have h6 := h.ret_part he0 he hbig (h3 s) (x := (0 : ℝ)) (hd0.le.trans
        (CompleteLoopGroupExit.return_left h.two.base (h.two.links _)))
      have h7 := CompleteLoopGroupExit.return_left h.two.base (h.two.links (ich n s))
      have h8 := mul_le_mul (hu (h3 s)) (show (atStart W K').r c z' (ich n s) - (1 - W.P.δ)
        ≤ W.r c z (ich n s) - (1 - W.P.δ) by linarith) (sub_nonneg.2 h7) (hu0 _).le
      have h9 := mul_le_mul_of_nonneg_left h5 hd0.le
      show allEat (atStart W K') c z' (ich n s) ^ (-W.σ j) * (((atStart W K').r c z' (ich n s) - (1 - W.P.δ))
        + (1 - W.P.δ) * claimPrice (atStart W K') c z' a' k j (ich n s)) ≤ _
      linarith

/-- **More capital now is more capital at the next date (PROVED)**, through closures too. -/
theorem next_order (h : Two W K' lbar k c z a z' a' m0 M cT) {e : ℝ} (he0 : 0 ≤ e) (he : Falls W.prod e)
    (hbig : W.prod.γ < (W.prod.α + W.prod.γ - W.thi * lbar) * e) {n : IHist S}
    (hK : kN (W.full c) plain z n ≤ kN ((atStart W K').full c) plain z' n) : z n 0 ≤ z' n 0 := by
  obtain ⟨j⟩ := id ‹Nonempty I›
  by_contra hlt
  push Not at hlt
  have hd0 : 0 < 1 - W.P.δ := by linarith [h.one.base.δ_lt_one]
  have hσ : 0 < W.σ j := by linarith [h.one.base.σ_gt_one j]
  have hE := eat_pos h.one
  have hE' := eat_pos h.two
  have hu0 : ∀ n, 0 < allEat W c z n ^ (-W.σ j) := fun n => Real.rpow_pos_of_pos (hE n) _
  have q1 : claimPrice (atStart W K') c z' a' k j n = 1 := by
    refine (claim_fix h.two.ok j n).2 fun hF => ?_
    obtain ⟨h2, h3⟩ : W.kap n = 0 ∧ z' n 0 = (1 - W.P.δ) * kN ((atStart W K').full c) plain z' n :=
      (h.two.full_iff j n).1 hF
    have h4 := (keeps h.one h2).trans (mul_le_mul_of_nonneg_left hK hd0.le)
    linarith
  -- so holding is worth at least as much with less capital
  have h1 : allEat (atStart W K') c z' n ^ (-W.σ j) * claimPrice (atStart W K') c z' a' k j n
      ≤ allEat W c z n ^ (-W.σ j) * claimPrice W c z a k j n := by
    rw [q1, mul_one]
    exact (Real.rpow_le_rpow_of_nonpos (hE n) (eat_order h he0 he hbig hK) (by linarith)).trans
      (le_mul_of_one_le_right (hu0 n).le (price_is_mean h.one.base h.one.ok h.one.votes (h.one.held j) n).2)
  -- but the next nodes say the opposite
  have hs := h.swap
  have h2 : ∀ s, allEat W c z (ich n s) ^ (-W.σ j) * ((W.r c z (ich n s) - (1 - W.P.δ))
        + (1 - W.P.δ) * claimPrice W c z a k j (ich n s))
      < allEat (atStart W K') c z' (ich n s) ^ (-W.σ j) * (((atStart W K').r c z' (ich n s) - (1 - W.P.δ))
        + (1 - W.P.δ) * claimPrice (atStart W K') c z' a' k j (ich n s)) := fun s => by
    have k1 : kN ((atStart W K').full c) plain z' (ich n s) < kN (W.full c) plain z (ich n s) := by
      rw [kN_ich, kN_ich]; exact hlt
    have k2 : allEat (atStart W K') c z' (ich n s) ≤ allEat W c z (ich n s) := eat_order hs he0 he hbig k1.le
    have k3 : allEat W c z (ich n s) ^ (-W.σ j) * claimPrice W c z a k j (ich n s)
        ≤ allEat (atStart W K') c z' (ich n s) ^ (-W.σ j) * claimPrice (atStart W K') c z' a' k j (ich n s) :=
      worth_order hs he0 he hbig j k _ (Nat.le_add_left _ _) k1.le
    have k4 : W.r c z (ich n s) + gapRate W lbar m0 M cT e * (kN (W.full c) plain z (ich n s)
        - kN ((atStart W K').full c) plain z' (ich n s)) * W.r c z (ich n s) ≤ (atStart W K').r c z' (ich n s) := by
      have := hs.ret_part he0 he hbig k1.le (x := W.r c z (ich n s)) le_rfl
      have e1 : (1 + gapRate W lbar m0 M cT e * (kN (W.full c) plain z (ich n s)
        - kN ((atStart W K').full c) plain z' (ich n s))) * W.r c z (ich n s)
        ≤ W.r c z (ich n s) + ((atStart W K').r c z' (ich n s) - W.r c z (ich n s)) := this
      rw [add_mul, one_mul] at e1
      linarith
    have k5 := CompleteLoopGroupExit.return_left h.one.base (h.one.links (ich n s))
    have k6 := mul_pos (mul_pos (h.rate_pos hbig) (sub_pos.2 k1)) (hd0.trans_le k5)
    have k7 := Real.rpow_le_rpow_of_nonpos (hE' (ich n s)) k2 (by linarith : -W.σ j ≤ 0)
    have k8 : allEat W c z (ich n s) ^ (-W.σ j) * (W.r c z (ich n s) - (1 - W.P.δ))
        < allEat W c z (ich n s) ^ (-W.σ j) * ((atStart W K').r c z' (ich n s) - (1 - W.P.δ)) :=
      mul_lt_mul_of_pos_left (by linarith) (hu0 _)
    have k9 := mul_le_mul_of_nonneg_right k7 (show 0 ≤ (atStart W K').r c z' (ich n s) - (1 - W.P.δ) by linarith)
    have k10 := mul_le_mul_of_nonneg_left k3 hd0.le
    linarith
  have h3 := mul_lt_mul_of_pos_left (sum_lt_sum_of_nonempty (univ_nonempty (α := S)) fun s _ =>
    mul_lt_mul_of_pos_left (h2 s) (h.one.ok.pr_pos (ich n s))) (h.one.base.reg.β_pos j)
  rw [← euler_all h.one j n] at h3
  have h4 := h3.trans_eq (euler_all h.two j n).symm
  exact absurd (lt_of_mul_lt_mul_left h4 (h.one.ok.pr_pos n).le) (not_lt.2 h1)

/-- **The order is kept, through closures too (PROVED).** The economy that starts with at least as much capital has at least as much
capital, and eats at least as much, at every node, whatever the shocks and the closures. -/
theorem order_kept (h : Two W K' lbar k c z a z' a' m0 M cT) (hm : W.P.K0 ≤ K') {e : ℝ} (he0 : 0 ≤ e)
    (he : Falls W.prod e) (hbig : W.prod.γ < (W.prod.α + W.prod.γ - W.thi * lbar) * e) (n : IHist S) :
    kN (W.full c) plain z n ≤ kN ((atStart W K').full c) plain z' n ∧
      allEat W c z n ≤ allEat (atStart W K') c z' n := by
  have hall : ∀ n, kN (W.full c) plain z n ≤ kN ((atStart W K').full c) plain z' n := by
    refine fun n => (itree S).induction
      (fun n => kN (W.full c) plain z n ≤ kN ((atStart W K').full c) plain z' n) (fun n hn => ?_)
      (fun n m hn ih => ?_) n
    · unfold kN
      rw [show (W.full c).tr.par n = none from hn, show ((atStart W K').full c).tr.par n = none from hn]
      exact hm
    · obtain ⟨s, rfl⟩ := ich_of_par hn
      rw [kN_ich, kN_ich]
      exact next_order h he0 he hbig ih
  exact ⟨hall n, eat_order h he0 he hbig (hall n)⟩

/-- **The gaps add up to a number, with real risk (PROVED).** Financing is open. There are **pricing odds** `ω` on the tree: the odds of a shock are its
chance, times what a unit is worth after it in the economy that starts richer, times what a claim returns there. They are the odds at
which claims are priced there, and not the true chances. Under them the gap in capital, summed over all dates, is at most a named number. So under
them the expected number of dates with a gap above `ε` is at most that number over `ε`. -/
theorem gaps_add_up (h : Two W K' lbar k c z a z' a' m0 M cT) (hm : W.P.K0 ≤ K')
    (hk : ∀ n, W.kap n = 1) {e : ℝ} (he0 : 0 ≤ e)
    (he : Falls W.prod e) (hbig : W.prod.γ < (W.prod.α + W.prod.γ - W.thi * lbar) * e) (j : I) :
    ∃ ω : IHist S → ℝ, (∀ n, 0 < ω n) ∧ (∀ v, ω ⟨0, v⟩ = 1) ∧ (∀ n, ∑ s, ω (ich n s) = ω n) ∧
      (∀ n s, ω (ich n s) = ω n * (W.P.β j * W.pr (ich n s) * (atStart W K').r c z' (ich n s)
        * allEat (atStart W K') c z' (ich n s) ^ (-W.σ j)
        / (W.pr n * allEat (atStart W K') c z' n ^ (-W.σ j)))) ∧
      ∀ N, ∑ t ∈ range N, dat (t + 1) (fun n => ω n
          * (kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n))
        ≤ (allEat W c z ⟨0, Fin.elim0⟩ ^ (-W.σ j) / allEat (atStart W K') c z' ⟨0, Fin.elim0⟩ ^ (-W.σ j) - 1)
          / gapRate W lbar m0 M cT e := by
  have hσ : 0 < W.σ j := by linarith [h.one.base.σ_gt_one j]
  have hO := order_kept h hm he0 he hbig
  have hd : 0 < 1 - W.P.δ := by linarith [h.one.base.δ_lt_one]
  have hr' : ∀ n, 0 < (atStart W K').r c z' n := fun n =>
    hd.trans_le (CompleteLoopGroupExit.return_left h.two.base (h.two.links n))
  have q1 : ∀ n, claimPrice W c z a k j n = 1 := fun n =>
    (claim_fix h.one.ok j n).2 fun hF => zero_ne_one (hF.1.symm.trans (hk n))
  have q2 : ∀ n, claimPrice (atStart W K') c z' a' k j n = 1 := fun n =>
    (claim_fix h.two.ok j n).2 fun hF => zero_ne_one (hF.1.symm.trans (hk n))
  have E1 := euler_all h.one j
  have E2 := euler_all h.two j
  simp only [q1, q2, mul_one, sub_add_cancel] at E1 E2
  have hκ := h.rate_pos hbig
  have F1 : ∀ n, W.pr n * allEat W c z n ^ (-W.σ j) = W.P.β j * ∑ s, W.pr (ich n s) * W.r c z (ich n s)
      * allEat W c z (ich n s) ^ (-W.σ j) := fun n => by
    rw [E1 n]; congr 1; exact sum_congr rfl fun s _ => by ring
  have F2 : ∀ n, W.pr n * allEat (atStart W K') c z' n ^ (-W.σ j) = W.P.β j * ∑ s, W.pr (ich n s)
      * (atStart W K').r c z' (ich n s) * allEat (atStart W K') c z' (ich n s) ^ (-W.σ j) := fun n => by
    refine (E2 n).trans (congrArg (W.P.β j * ·) (sum_congr rfl fun s _ => ?_))
    show W.pr (ich n s) * (allEat (atStart W K') c z' (ich n s) ^ (-W.σ j) * (atStart W K').r c z' (ich n s)) = _
    ring
  obtain ⟨ω, w1, w2, w3, w4, w5⟩ := gaps_abs (R := W.r c z) (R' := (atStart W K').r c z')
    (g := fun n => kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n) hσ
    (h.one.base.reg.β_pos j) h.one.ok.pr_pos (eat_pos h.one) (fun n => (hO n).2) hr' hκ.le
    (fun n => sub_nonneg.2 (hO n).1) F1 F2
    (fun n => by
      have h1 := h.ret_part he0 he hbig (hO n).1 le_rfl
      linarith)
  exact ⟨ω, w1, w2, w3, w4, fun N => by rw [le_div_iff₀ hκ, mul_comm]; exact w5 N⟩

/-- **One outcome, through closures too (PROVED).** Two equilibria of one economy, in one band, with the same split and the same path of
compute. They have the same capital, the same claims and the same consumption at every node. `CompleteLoopOutcomes.same_compute_same_outcome` says so
with financing open at every node. Here it may shut. -/
theorem one_outcome_with_closures (h : Two W W.P.K0 lbar k c z a z' a' m0 M cT) {e : ℝ} (he0 : 0 ≤ e)
    (he : Falls W.prod e) (hbig : W.prod.γ < (W.prod.α + W.prod.γ - W.thi * lbar) * e) :
    a = a' ∧ (∀ n, z n 0 = z' n 0) ∧ ∀ j n, eatN W c z a j n = eatN W c z' a' j n := by
  have h1 := order_kept h le_rfl he0 he hbig
  have h2 := order_kept h.swap le_rfl he0 he hbig
  obtain ⟨s⟩ := id ‹Nonempty S›
  have hz : ∀ n, z n 0 = z' n 0 := fun n => by
    have k1 := (h1 (ich n s)).1
    have k2 : kN ((atStart W W.P.K0).full c) plain z' (ich n s) ≤ kN (W.full c) plain z (ich n s) := (h2 (ich n s)).1
    rw [kN_ich, kN_ich] at k1 k2
    exact le_antisymm k1 k2
  refine ⟨funext fun j => funext fun n => ?_, hz, fun j n => ?_⟩
  · rw [h.one.holds j n, hz]; exact (h.two.holds j n).symm
  · rw [h.one.eats j n]
    refine Eq.trans ?_ (h.two.eats j n).symm
    show _ = W.ℓ j * _
    rw [le_antisymm (h1 n).2 (h2 n).2]

/-- What the richer economy eats more is bounded by the gap in capital. -/
theorem eat_gap (h : Two W K' lbar k c z a z' a' m0 M cT) (hm : W.P.K0 ≤ K') {e : ℝ} (he0 : 0 ≤ e)
    (he : Falls W.prod e) (hbig : W.prod.γ < (W.prod.α + W.prod.γ - W.thi * lbar) * e) (n : IHist S) :
    allEat (atStart W K') c z' n - allEat W c z n
      ≤ (W.prod.top M / m0 + 1) * (kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n) := by
  have hK := (order_kept h hm he0 he hbig n).1
  linarith [(h.left_gap hK).2, next_order h he0 he hbig hK]

end Core

/-! ## A certain future -/

section Certain

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [Nonempty I]
  {W : VInf Unit I κ J} [W.Plain] {lbar c m0 M cT K' : ℝ} {k : ℕ} {z z' : Plan (IHist Unit)}
  {a a' : I → IHist Unit → ℝ}

/-- **The first capital is forgotten (PROVED).** The future is certain and financing is open. From some date on the two economies, which
started with unlike capital, differ by less than any given number in capital and in what is eaten. -/
theorem start_forgotten (h : Two W K' lbar k c z a z' a' m0 M cT) (hm : W.P.K0 ≤ K') (hk : ∀ n, W.kap n = 1) {e : ℝ}
    (he0 : 0 ≤ e) (he : Falls W.prod e) (hbig : W.prod.γ < (W.prod.α + W.prod.γ - W.thi * lbar) * e) :
    ∀ ε > 0, ∃ T, ∀ n : IHist Unit, T ≤ n.1 →
      |kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n| ≤ ε ∧
      |allEat (atStart W K') c z' n - allEat W c z n| ≤ ε := by
  obtain ⟨j⟩ := id ‹Nonempty I›
  have hO := order_kept h hm he0 he hbig
  obtain ⟨ω, w1, w2, w3, -, w5⟩ := gaps_add_up h hm hk he0 he hbig j
  -- one shock only, so all the odds are one
  have hω : ∀ (t : ℕ) (n : IHist Unit), n.1 = t → ω n = 1 := by
    intro t
    induction t with
    | zero => rintro ⟨t, v⟩ rfl; exact w2 v
    | succ t ih =>
      intro n hn
      rcases hp : ipar n with _ | m
      · unfold ipar at hp; rw [ite_eq_right (by omega)] at hp; exact absurd hp (Option.some_ne_none _)
      · obtain ⟨s, rfl⟩ := ich_of_par hp
        have h1 := w3 m
        rw [Fintype.sum_unique] at h1
        rw [show s = default from Subsingleton.elim _ _, h1]
        exact ih m (Nat.succ.inj hn)
  set G : IHist Unit → ℝ := fun n => kN ((atStart W K').full c) plain z' n - kN (W.full c) plain z n with hG
  have hG0 : ∀ n, 0 ≤ G n := fun n => sub_nonneg.2 (hO n).1
  have hd0 : ∀ t, 0 ≤ dat (t + 1) (fun n => ω n * G n) := fun t =>
    sum_nonneg fun v _ => mul_nonneg (w1 _).le (hG0 _)
  have hlim := (summable_of_sum_range_le hd0 w5).tendsto_atTop_zero
  have hL : 0 < W.prod.top M / m0 + 1 := by
    have H := h.one.base.mreg
    have hM : 0 < M := h.one.m0_pos.trans_le (h.bot.trans h.top0)
    linarith [div_pos ((H.Y_pos h.one.cT_pos hM).trans_le (H.Y_le_top h.one.cT_pos hM)) h.one.m0_pos]
  intro ε hε
  have hε' : 0 < min ε (ε / (W.prod.top M / m0 + 1)) := lt_min hε (div_pos hε hL)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually_lt_const hε')
  refine ⟨T + 1, fun n hn => ?_⟩
  have h1 : G n < min ε (ε / (W.prod.top M / m0 + 1)) := by
    have h2 := hT (n.1 - 1) (by omega)
    rw [show n.1 - 1 + 1 = n.1 by omega] at h2
    unfold dat at h2
    rw [Fintype.sum_unique] at h2
    have h3 : (⟨n.1, default⟩ : IHist Unit) = n := by
      obtain ⟨t, v⟩ := n
      exact congrArg (Sigma.mk t) (Subsingleton.elim _ _)
    rw [h3] at h2
    have h4 : ω n * G n < _ := h2
    rwa [hω _ n rfl, one_mul] at h4
  have h2 := h1.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ hL, mul_comm] at h2
  constructor
  · rw [abs_of_nonneg (hG0 n)]; exact (h1.trans_le (min_le_left _ _)).le
  · rw [abs_of_nonneg (sub_nonneg.2 (hO n).2)]
    exact (eat_gap h hm he0 he hbig n).trans h2.le

/-- The size of the gap that a gap in the split leaves for good. -/
noncomputable def splitGap (W : VInf Unit I κ J) (m0 M cT lo τ τ' : ℝ) : ℝ :=
  (τ' - τ) * lo * (W.prod.Y cT m0 / M) / (2 * (W.prod.top M / m0 / m0))

/-- **NEGATIVE: the split is not forgotten (PROVED).** The future is certain, financing is open and compute is never short. Two outcomes of one
economy, with the same first capital and the same path of compute, hold unlike splits `τ < τ'` for good. The levy stays at `lo > 0` or
above. Then after every date there is one at which their capital differs by at least `splitGap`. So capital comes together from unlike
starts, and stays apart under unlike rules. -/
theorem split_remembered_NEGATIVE {lo τ τ' : ℝ} (h : Setting W lbar k c z a m0 M cT)
    (h' : Setting W lbar k c z' a' m0 M cT) (hb1 : m0 ≤ W.P.K0) (hb2 : W.P.K0 ≤ M) (hb3 : cT ≤ capTot W.P)
    (hg : Good W c z a) (hg' : Good W c z' a') (hk : ∀ n, W.kap n = 1) (hlo : 0 < lo) (hlam : ∀ n, lo ≤ W.lam n)
    (hs : ∀ n, z n 2 = τ) (hs' : ∀ n, z' n 2 = τ') (hττ : τ < τ')
    (hcap : ∀ n, cap (W.full c) z n = cap (W.full c) z' n) :
    0 < splitGap W m0 M cT lo τ τ' ∧ ∀ T, ∃ n : IHist Unit, T ≤ n.1 ∧
      splitGap W m0 M cT lo τ τ' ≤ |kN (W.full c) plain z n - kN (W.full c) plain z' n| := by
  obtain ⟨j⟩ := id ‹Nonempty I›
  have H := h.base.mreg
  have hM : 0 < M := h.m0_pos.trans_le (hb1.trans hb2)
  have hY1 : 0 < W.prod.Y cT m0 := H.Y_pos h.cT_pos h.m0_pos
  have hT : 0 < W.prod.top M := (H.Y_pos h.cT_pos hM).trans_le (H.Y_le_top h.cT_pos hM)
  set B := W.prod.top M / m0 / m0 with hB
  have hB0 : 0 < B := div_pos (div_pos hT h.m0_pos) h.m0_pos
  set Δ := (τ' - τ) * lo * (W.prod.Y cT m0 / M) with hΔ
  have hΔ0 : 0 < Δ := mul_pos (mul_pos (sub_pos.2 hττ) hlo) (div_pos hY1 hM)
  have hsg : splitGap W m0 M cT lo τ τ' = Δ / (2 * B) := rfl
  refine ⟨by rw [hsg]; exact div_pos hΔ0 (by linarith), ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨T, hT0⟩ := hno
  -- output for each unit of capital, close together when capital is
  have near : ∀ n, |kN (W.full c) plain z n - kN (W.full c) plain z' n| < Δ / (2 * B) →
      W.r c z' n + Δ / 2 ≤ W.r c z n := fun n hn => by
    have hC := (h.links n).room
    have hK := (h.links n).owned.1
    have hK' := (h'.links n).owned.1
    have hKb := K_band h hb1 hb2 n
    have hKb' := K_band h' hb1 hb2 n
    obtain ⟨r1, i1⟩ := plenty_flat h.base hg.plenty hg.K_pos hg.C_pos hg.floor hg.rent_only n
    obtain ⟨r2, i2⟩ := plenty_flat h.base hg'.plenty hg'.K_pos hg'.C_pos hg'.floor hg'.rent_only n
    rw [ret_eq h n, ret_eq h' n, r1, i1, r2, i2, hs, hs']
    have eY' : yN (W.full c) plain z' n = W.prod.Y (cap (W.full c) z n) (kN (W.full c) plain z' n) := by
      rw [hcap]; rfl
    have eY : yN (W.full c) plain z n = W.prod.Y (cap (W.full c) z n) (kN (W.full c) plain z n) := rfl
    rw [eY', eY]
    set C := cap (W.full c) z n
    set K := kN (W.full c) plain z n
    set L := kN (W.full c) plain z' n
    -- a bound for either order
    have low : ∀ {x y : ℝ}, 0 < x → m0 ≤ x → m0 ≤ y → x ≤ M → x ≤ y → W.prod.Y C x / x - W.prod.Y C y / y ≤ B * (y - x) ∧
        W.prod.Y C y / y ≤ W.prod.Y C x / x := fun {x y} hx0 hx hy hxM hxy => by
      have hy0 := hx0.trans_le hxy
      refine ⟨?_, H.Y_div_anti hC hx0 hxy⟩
      have g1 : W.prod.Y C x / y ≤ W.prod.Y C y / y :=
        div_le_div_of_nonneg_right (H.Y_mono hC le_rfl hx0 hxy) hy0.le
      have g2 : W.prod.Y C x / x - W.prod.Y C x / y = W.prod.Y C x / x / y * (y - x) := by field_simp
      have g3 : W.prod.Y C x / x / y ≤ B :=
        div_le_div₀ (div_pos hT h.m0_pos).le (div_le_div₀ hT.le ((H.Y_le_top hC hx0).trans (H.top_mono hx0 hxM))
          h.m0_pos hx) h.m0_pos hy
      have g4 := mul_le_mul_of_nonneg_right g3 (sub_nonneg.2 hxy)
      linarith
    have hdiff : W.prod.Y C L / L - W.prod.Y C K / K ≤ B * |K - L| := by
      rcases le_total K L with hKL | hKL
      · have := (low hK hKb.1 hKb'.1 hKb.2 hKL).2
        have := mul_nonneg hB0.le (abs_nonneg (K - L))
        linarith
      · have := (low hK' hKb'.1 hKb.1 hKb'.2 hKL).1
        rw [abs_of_nonneg (sub_nonneg.2 hKL)]; exact this
    have hs1 : B * |K - L| ≤ Δ / 2 := by
      have := mul_lt_mul_of_pos_left hn hB0
      have e : B * (Δ / (2 * B)) = Δ / 2 := by field_simp
      linarith
    have hYL : W.prod.Y cT m0 / M ≤ W.prod.Y C L / L :=
      div_le_div₀ (H.Y_pos hC hK').le (H.Y_mono h.cT_pos (C_band h hb3 n) h.m0_pos hKb'.1) hK' hKb'.2
    have hα : 0 < W.prod.α - z n 2 * W.lam n := (h.links n).covers.1
    rw [hs] at hα
    have hα1 : W.prod.α - τ * W.lam n ≤ 1 := by
      have := mul_nonneg (h.base.tlo_nonneg.trans ((W.full c).wide (h.votes.split_mem n)).1) (h.ok.lam_nonneg n)
      rw [hs] at this
      linarith [H.shares, H.γ_pos, H.ω_pos]
    have g5 : (W.prod.α - τ * W.lam n) * (W.prod.Y C L / L - W.prod.Y C K / K) ≤ Δ / 2 := by
      rcases le_total (W.prod.Y C L / L - W.prod.Y C K / K) 0 with h0 | h0
      · have := mul_nonneg hα.le (neg_nonneg.2 h0)
        linarith
      · have := mul_le_mul_of_nonneg_right hα1 h0
        linarith
    have g6 : Δ ≤ (τ' - τ) * W.lam n * (W.prod.Y C L / L) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hlam n) (sub_pos.2 hττ).le) hYL (div_pos hY1 hM).le
        (mul_nonneg (sub_pos.2 hττ).le (h.ok.lam_nonneg n))
    rw [sub_self, add_zero, add_zero, mul_div_assoc, mul_div_assoc (W.prod.α - τ * W.lam n)]
    linarith
  -- so a unit is worth ever less to save where claims pay more, for ever
  have hσ : 0 < W.σ j := by linarith [h.base.σ_gt_one j]
  have hβ := h.base.reg.β_pos j
  have E := euler_all h j
  have E' := euler_all h' j
  have q1 : ∀ n, claimPrice W c z a k j n = 1 := fun n =>
    (claim_fix h.ok j n).2 fun hF => zero_ne_one (hF.1.symm.trans (hk n))
  have q2 : ∀ n, claimPrice W c z' a' k j n = 1 := fun n =>
    (claim_fix h'.ok j n).2 fun hF => zero_ne_one (hF.1.symm.trans (hk n))
  simp only [q1, q2, mul_one, sub_add_cancel, Fintype.sum_unique] at E E'
  obtain ⟨⟨fl, hfl, hfl'⟩, htop⟩ := eat_band h hb1 hb2
  obtain ⟨⟨fl', hfl0', hfl''⟩, htop'⟩ := eat_band h' hb1 hb2
  set Rt := (W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1 with hRt
  have hRt0 : 0 < Rt := by
    linarith [div_pos (mul_pos (add_pos H.α_pos H.γ_pos) hT) h.m0_pos]
  set g := 1 + Δ / 2 / Rt with hgd
  have hg1 : 1 < g := by linarith [div_pos (half_pos hΔ0) hRt0]
  set u : IHist Unit → ℝ := fun n => allEat W c z n ^ (-W.σ j) with hu
  set u' : IHist Unit → ℝ := fun n => allEat W c z' n ^ (-W.σ j) with hu'
  have u0 : ∀ n, 0 < u n := fun n => Real.rpow_pos_of_pos (hfl.trans_le (hfl' n)) _
  have u0' : ∀ n, 0 < u' n := fun n => Real.rpow_pos_of_pos (hfl0'.trans_le (hfl'' n)) _
  have hR0 : ∀ n, 0 < W.r c z' n := fun n => (by linarith [h.base.δ_lt_one] : (0 : ℝ) < 1 - W.P.δ).trans_le
    (CompleteLoopGroupExit.return_left h'.base (h'.links n))
  have step : ∀ n : IHist Unit, T ≤ n.1 → ∀ {q : ℝ}, 0 < q → u n ≤ q * u' n →
      u (ich n default) * g ≤ q * u' (ich n default) := fun n hn q hq0 hq => by
    set m := ich n default
    have h1 := near m (by rw [← hsg]; exact hT0 m (by show T ≤ n.1 + 1; omega))
    have h2 : g * W.r c z' m ≤ W.r c z m := by
      have h3 : Δ / 2 / Rt * W.r c z' m ≤ Δ / 2 := by
        have h4 := mul_le_mul_of_nonneg_left (ret_top h' hb1 hb2 m) (div_pos (half_pos hΔ0) hRt0).le
        rwa [← hRt, div_mul_cancel₀ _ hRt0.ne'] at h4
      linarith
    have hp := h.ok.pr_pos n
    have hp' := h.ok.pr_pos m
    have h5 : W.pr m * (u m * W.r c z m) ≤ q * (W.pr m * (u' m * W.r c z' m)) := by
      refine le_of_mul_le_mul_left ?_ hβ
      have := mul_le_mul_of_nonneg_left hq hp.le
      calc W.P.β j * (W.pr m * (u m * W.r c z m)) = W.pr n * u n := (E n).symm
        _ ≤ W.pr n * (q * u' n) := this
        _ = q * (W.pr n * u' n) := by ring
        _ = q * (W.P.β j * (W.pr m * (u' m * W.r c z' m))) := by rw [E' n]
        _ = _ := by ring
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (u0 m).le) hp'.le
    refine le_of_mul_le_mul_left ?_ (mul_pos hp' (hR0 m))
    linarith
  -- walk from date `T`
  let v : IHist Unit := ⟨T, fun _ => ()⟩
  have walk : ∀ i : ℕ, ∃ n : IHist Unit, T ≤ n.1 ∧ u n * g ^ i ≤ u v / u' v * u' n := by
    intro i
    induction i with
    | zero => exact ⟨v, le_rfl, by rw [pow_zero, mul_one, div_mul_cancel₀ _ (u0' v).ne']⟩
    | succ i ih =>
      obtain ⟨n, h1, h2⟩ := ih
      have hgi : 0 < g ^ i := pow_pos (by linarith) i
      have h3 := step n h1 (q := u v / u' v / g ^ i) (div_pos (div_pos (u0 v) (u0' v)) hgi) (by
        rw [div_mul_eq_mul_div, le_div_iff₀ hgi]; exact h2)
      refine ⟨ich n default, by show T ≤ n.1 + 1; omega, ?_⟩
      rw [div_mul_eq_mul_div, le_div_iff₀ hgi] at h3
      rw [pow_succ]; linarith
  have hlow : 0 < (W.prod.top M + M) ^ (-W.σ j) := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨i, hi⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hg1).eventually_gt_atTop
    (u v / u' v * fl' ^ (-W.σ j) / (W.prod.top M + M) ^ (-W.σ j))).exists
  obtain ⟨n, -, h2⟩ := walk i
  rw [div_lt_iff₀ hlow] at hi
  have h3 : (W.prod.top M + M) ^ (-W.σ j) ≤ u n :=
    Real.rpow_le_rpow_of_nonpos (hfl.trans_le (hfl' n)) (htop n) (by linarith)
  have h4 : u' n ≤ fl' ^ (-W.σ j) := Real.rpow_le_rpow_of_nonpos hfl0' (hfl'' n) (by linarith)
  have h5 := mul_le_mul_of_nonneg_right h3 (pow_pos (by linarith : 0 < g) i).le
  have h6 := mul_le_mul_of_nonneg_left h4 (div_pos (u0 v) (u0' v)).le
  linarith

end Certain

/-! ## Where compute is never short, two starts exist side by side -/

section Exists

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

omit [Fintype S] in
theorem base_at {W : VInf S I κ J} {lbar K : ℝ} (b : VoteBase W.toVData lbar) (hK : 0 < K) :
    VoteBase (atStart W K).toVData lbar :=
  { b with reg := { b.reg with K0_pos := hK } }

/-- With plenty of compute that does not wear out, there is an equilibrium in a band for every split on the ballot. Its capacity
stays what it was at the start. -/
theorem band_split [DecidableEq S] [Nonempty S] [Nonempty I] {W : VInf S I κ J} [W.Plain] {lbar Kb : ℝ} {k : ℕ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (hA : InProportion W.toVData)
    (hu : W.topUp = 0) (hdc : W.dc = 0) (hY0 : ∀ C, W.prod.Y C 0 = 0) (hKb : W.P.K0 ≤ Kb) (htop : W.prod.top Kb ≤ W.P.δ * Kb)
    (hD : W.prod.D Kb ≤ capTot W.P) {τ : ℝ} (hτ : τ ∈ Set.Icc W.tlo W.thi) :
    ∃ (m0 : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ m0 ≤ W.P.K0 ∧
      Setting W lbar k (capTot W.P) z a m0 Kb (capTot W.P) ∧ Good W (capTot W.P) z a ∧ (∀ n, z n 2 = τ) ∧
      (∀ n, z n 1 = capTot W.P) := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf S I κ J := { D with lam := lam, kap := kap, pr := pr }
  obtain ⟨m0, c1, z, a, h1, h2, hv, hs, h3, h4, hl, M, ch, hfull⟩ := several_outcomes b ho hj hA hτ
  have hc1 : c1 ≤ capTot W.P := (floor_low (W := hold1 W τ) (hold1_base b hτ)
    ⟨ho.lam_nonneg, ho.lam_le, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩ hKb htop hD h1 h3
    (fun n => ⟨(hl n).owned, (hl n).room, (hl n).dues, (hl n).covers, (hl n).compute, (hl n).income,
      (hl n).saving, (hl n).carried, (hl n).capacity, (hl n).pays, (hl n).goods⟩) hfull)
  have hg := good_of_vote b ho hu hdc hY0 hKb htop hD hc1 hv
  have hcap : ∀ n, cap (W.full c1) z n = capTot W.P := fun n => capacity_stays b hdc hg n
  have hz : ∀ c', c' ≤ capTot W.P → ∀ n, baseN (W.full c') z n = 0 := fun c' h n => by
    have e : cap (W.full c') z n = capTot W.P := hcap n
    unfold baseN
    rw [e, show (W.full c').dc = 0 from hdc, show (W.full c').cl n = c' from rfl,
      max_eq_left (by linarith), mul_zero]
  have hg' : Good W (capTot W.P) z a := good_of_vote b ho hu hdc hY0 hKb htop hD le_rfl
    (floor_free (fun n => by rw [hz c1 hc1, hz _ le_rfl]) hv)
  have hl' := fun n => links_of_good b ho hg' n
  obtain ⟨s⟩ := id ‹Nonempty S›
  have hz1 : ∀ n, z n 1 = capTot W.P := fun n => by
    have h5 := hcap (ich n s)
    unfold cap at h5
    rwa [show (W.full c1).tr.par (ich n s) = some n from ipar_ich n s] at h5
  -- nobody can carry capital past `Kb`
  have hup : ∀ n, kN (W.full (capTot W.P)) plain z n ≤ Kb → z n 0 ≤ Kb := fun n hn => by
    have hK := (hl' n).owned.1
    have hC := (hl' n).room
    have g1 := (hl' n).goods
    have g2 : 0 ≤ ∑ j, CompleteLoopVoteTreeChain.eats (W.full (capTot W.P)) z a j n := sum_nonneg fun j _ =>
      add_nonneg ((hl' n).saving j).2.le (b.work_nonneg j _ _ hC hK)
    have g3 : 0 ≤ (W.full (capTot W.P)).lam n * yN (W.full (capTot W.P)) plain z n :=
      mul_nonneg (ho.lam_nonneg n) (b.mreg.Y_pos hC hK).le
    have g4 : 0 ≤ (W.full (capTot W.P)).prod.uc * min ((W.full (capTot W.P)).prod.D
        (kN (W.full (capTot W.P)) plain z n)) (cap (W.full (capTot W.P)) z n) :=
      mul_nonneg b.mreg.uc_pos.le (le_min (b.mreg.D_pos hK).le hC.le)
    have g5 := (hl' n).capacity.1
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
  exact ⟨min m0 W.P.K0, z, a, lt_min h1 b.reg.K0_pos, min_le_right _ _,
    { base := b, ok := ho, alike := hA, votes := hg'.votes, links := hl'
      m0_pos := lt_min h1 b.reg.K0_pos, cT_pos := capTot_pos b.reg
      band := fun n => ⟨(min_le_left _ _).trans (h3 n), hup n (hK n)⟩
      cap := fun n => (hz1 n).ge
      rent_only := hu }, hg', hs, hz1⟩

/-- A lower floor serves too. -/
theorem lower {W : VInf S I κ J} {lbar c m0 m1 M cT : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (h : Setting W lbar k c z a m0 M cT) (h1 : 0 < m1) (h2 : m1 ≤ m0) : Setting W lbar k c z a m1 M cT :=
  { h with m0_pos := h1, band := fun n => ⟨h2.trans (h.band n).1, (h.band n).2⟩ }

/-- **Two starts, side by side (PROVED).** Compute is plentiful and does not wear out: the first capacity covers the demand at a level
`Kb` of capital that nobody can pass. Take any two first capitals up to `Kb`, and any split on the ballot. There are two equilibria,
one from each, with that split, in one band. Compute is never short in either, so both have the same path of compute, at every node. -/
theorem two_starts [DecidableEq S] [Nonempty S] [Nonempty I] {W : VInf S I κ J} [W.Plain] {lbar Kb K' : ℝ} {k : ℕ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (hA : InProportion W.toVData)
    (hu : W.topUp = 0) (hdc : W.dc = 0) (hY0 : ∀ C, W.prod.Y C 0 = 0) (hKb : W.P.K0 ≤ Kb) (hK' : 0 < K') (hKb' : K' ≤ Kb)
    (htop : W.prod.top Kb ≤ W.P.δ * Kb) (hD : W.prod.D Kb ≤ capTot W.P) {τ : ℝ} (hτ : τ ∈ Set.Icc W.tlo W.thi) :
    ∃ (m0 : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (z' : Plan (IHist S)) (a' : I → IHist S → ℝ),
      Two W K' lbar k (capTot W.P) z a z' a' m0 Kb (capTot W.P) ∧ Plenty W (capTot W.P) z ∧
      Plenty (atStart W K') (capTot W.P) z' ∧ ∀ n, z n 1 = capTot W.P ∧ z' n 1 = capTot W.P := by
  obtain ⟨m0, z, a, h1, h2, h3, h4, h5, h6⟩ := band_split b ho hj hA hu hdc hY0 hKb htop hD hτ
  obtain ⟨m1, z', a', k1, k2, k3, k4, k5, k6⟩ := band_split (W := atStart W K') (base_at b hK')
    ⟨ho.lam_nonneg, ho.lam_le, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩ hj ⟨hA.β, hA.σ, hA.own⟩ hu hdc hY0
    hKb' htop hD hτ
  have hm := lt_min h1 k1
  exact ⟨min m0 m1, z, a, z', a', ⟨lower h3 hm (min_le_left _ _), lower k3 hm (min_le_right _ _),
    (min_le_left _ _).trans h2, hKb, (min_le_right _ _).trans k2, hKb', le_rfl, fun n => by rw [h5, k5],
    fun n => by rw [h6]; exact (k6 n).symm⟩, h4.plenty, k4.plenty, fun n => ⟨h6 n, k6 n⟩⟩

end Exists

/-! ## Witnesses -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopCapitalRange CompleteLoopTreeInf CompleteLoopRepairInfinite

/-- The two alike households of `CompleteLoopOneOutcome.twinD`, with a levy of 1% or 2% of output by the toss of a coin, financing always open, and compute
`q` that does not wear out. -/
noncomputable def coinW (q : ℝ) : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  { twinD q 0 1 0 with
    lam := fun n => if (ihl n).head? = some true then 1 / 50 else 1 / 100
    kap := fun _ => 1
    pr := fun n => (1 / 2) ^ n.1 }

instance (q : ℝ) : (coinW q).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The yearly technology meets the condition of `order_kept` for every split on the ballot. -/
theorem twin_falls {q : ℝ} (hq : 0 < q) : 0 ≤ 1 - CompleteLoopJoins.theta (twinP q) ∧
    Falls (fixedL (twinP q)) (1 - CompleteLoopJoins.theta (twinP q)) ∧ ∀ thi : ℝ, thi ≤ 1 →
      (twinP q).γ < ((twinP q).α + (twinP q).γ - thi * (1 / 50)) * (1 - CompleteLoopJoins.theta (twinP q)) := by
  have eα : (twinP q).α = 33 / 100 := by norm_num [twinP, scarceP, ordP]
  have eγ : (twinP q).γ = 1 / 20 := by norm_num [twinP, scarceP, ordP]
  have e : 1 - CompleteLoopJoins.theta (twinP q) = 62 / 95 := by
    unfold CompleteLoopJoins.theta; rw [eα, eγ]; norm_num
  refine ⟨by rw [e]; norm_num, fixedL_falls (twinP_regular hq) (by rw [eα, eγ]; norm_num), fun thi h => ?_⟩
  rw [e, eα, eγ]; linarith

/-- **Witness (PROVED, non-vacuity).** Yearly numbers, two households, first capitals 32 and 64, and one amount of compute that is never short in
either economy, along the whole path.

1. The tight levy rule with real cuts, where a cut shuts financing: the order is kept at every node.
2. A levy by the toss of a coin, financing open: the gaps add up under the pricing odds.
3. A certain levy of 1%: both gaps go to zero.
4. The same certain economy, once with the whole levy on wages and once with it on claims: a gap in capital above a
   number stays. -/
theorem starts_witness : ∃ q : ℝ, 0 < q ∧
    (∃ m0 M c z a z' a', Two (atStart (twinRisk q) 32) 64 (1 / 50) 1 c z a z' a' m0 M c ∧ (∀ n, z n 1 = c ∧ z' n 1 = c) ∧
      ∀ n, kN ((atStart (twinRisk q) 32).full c) plain z n ≤ kN ((atStart (atStart (twinRisk q) 32) 64).full c) plain z' n) ∧
    (∃ m0 M c z a z' a', Two (atStart (coinW q) 32) 64 (1 / 50) 0 c z a z' a' m0 M c ∧ (∀ n, z n 1 = c ∧ z' n 1 = c) ∧
      ∃ B, ∃ ω : IHist Bool → ℝ, (∀ n, 0 < ω n) ∧ (∀ n, ∑ s, ω (ich n s) = ω n) ∧ (∀ v, ω ⟨0, v⟩ = 1) ∧
        ∀ N, ∑ t ∈ range N, dat (t + 1) (fun n => ω n * (kN ((atStart (atStart (coinW q) 32) 64).full c) plain z' n
          - kN ((atStart (coinW q) 32).full c) plain z n)) ≤ B) ∧
    (∃ m0 M c z a z' a', Two (atStart (twinLine q) 32) 64 (1 / 50) 0 c z a z' a' m0 M c ∧ (∀ n, z n 1 = c ∧ z' n 1 = c) ∧
      ∀ ε > 0, ∃ T, ∀ n : IHist Unit, T ≤ n.1 → |kN ((atStart (atStart (twinLine q) 32) 64).full c) plain z' n
        - kN ((atStart (twinLine q) 32).full c) plain z n| ≤ ε ∧
        |allEat (atStart (atStart (twinLine q) 32) 64) c z' n - allEat (atStart (twinLine q) 32) c z n| ≤ ε) ∧
    ∃ c z a z' a', (twinLine q).VoteEq c z a ∧ (twinLine q).VoteEq c z' a' ∧ (∀ n, z n 2 = 0) ∧ (∀ n, z' n 2 = 1) ∧
      ∃ η > 0, ∀ T, ∃ n : IHist Unit, T ≤ n.1 ∧
        η ≤ |kN ((twinLine q).full c) plain z n - kN ((twinLine q).full c) plain z' n| := by
  obtain ⟨Kb, hKb, hKb0, hKbp⟩ := twin_level
  set q := computeAt (twinP 1) Kb with hq
  have hq0 : 0 < q := computeAt_pos (twinP_regular one_pos) hKbp
  have hKb64 : (64 : ℝ) ≤ Kb := by
    have : (twinP 1).K0 = 64 := by norm_num [twinP, scarceP, ordP, witY]
    rwa [this] at hKb0
  have hKb32 : (32 : ℝ) ≤ Kb := by linarith
  obtain ⟨f0, f1, f2⟩ := twin_falls hq0
  have hcq : capTot (twinP q) = q := by show ∑ _j : Fin 1, q = q; simp
  have hD : (fixedL (twinP q)).D Kb ≤ capTot (twinP q) := by rw [hcq]; exact le_rfl
  have hY0 : ∀ C, (fixedL (twinP q)).Y C 0 = 0 := fun C => CompleteLoopGroupExit.nothing_without_capital (twinP_regular hq0) C
  have hℓ : ∀ j : Fin 2, (0 : ℝ) < (fun _ => 1 / 2 : Fin 2 → ℝ) j := fun _ => by norm_num
  have h32 : (0 : ℝ) < 32 := by norm_num
  have h64 : (0 : ℝ) < 64 := by norm_num
  refine ⟨q, hq0, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, ho⟩ := twinRisk_ok hq0
    obtain ⟨m0, z, a, z', a', h1, -, -, h2⟩ := two_starts (W := atStart (twinRisk q) 32) (K' := 64) (Kb := Kb) (k := 1)
      (base_at b h32) ⟨ho.lam_nonneg, ho.lam_le, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩
      (fun j => Or.inl (hℓ j)) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ rfl rfl hY0 hKb32 h64 hKb64 hKb hD
      (τ := 33 / 95) ⟨le_rfl, le_rfl⟩
    exact ⟨m0, Kb, _, z, a, z', a', h1, h2, fun n =>
      (order_kept h1 (by show (32 : ℝ) ≤ 64; norm_num) f0 f1 (f2 (33 / 95) (by norm_num)) n).1⟩
  · have b : VoteBase (coinW q).toVData (1 / 50) := twinD_base hq0 le_rfl zero_le_one le_rfl le_rfl one_pos
    have ho : InfOK (atStart (coinW q) 32) (1 / 50) 0 :=
      { lam_nonneg := fun n => by
          show (0 : ℝ) ≤ if (ihl n).head? = some true then 1 / 50 else 1 / 100
          split_ifs <;> norm_num
        lam_le := fun n => by
          show (if (ihl n).head? = some true then (1 / 50 : ℝ) else 1 / 100) ≤ 1 / 50
          split_ifs <;> norm_num
        open_or := fun _ => Or.inr rfl
        rows := fun n => by rw [row_eq]; simp [coinW, atStart]
        pr_pos := fun _ => pow_pos (by norm_num) _
        pr_root := fun _ => pow_zero _
        pr_sum := fun n => by
          show ∑ _s : Bool, (1 / 2 : ℝ) ^ (n.1 + 1) = (1 / 2) ^ n.1
          rw [Fintype.sum_bool, pow_succ]; ring }
    obtain ⟨m0, z, a, z', a', h1, -, -, h2⟩ := two_starts (W := atStart (coinW q) 32) (K' := 64) (Kb := Kb) (k := 0)
      (base_at b h32) ho
      (fun j => Or.inl (hℓ j)) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ rfl rfl hY0 hKb32 h64 hKb64 hKb hD
      (τ := 0) ⟨le_rfl, zero_le_one⟩
    obtain ⟨ω, w1, w2, w3, -, w5⟩ := gaps_add_up h1 (by show (32 : ℝ) ≤ 64; norm_num) (fun _ => rfl) f0 f1 (f2 1 le_rfl) 0
    exact ⟨m0, Kb, _, z, a, z', a', h1, h2, _, ω, w1, w3, w2, w5⟩
  all_goals
    have b : VoteBase (twinLine q).toVData (1 / 50) := twinD_base hq0 le_rfl zero_le_one le_rfl le_rfl one_pos
    have ho : InfOK (twinLine q) (1 / 50) 0 :=
      { lam_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 100; norm_num
        lam_le := fun _ => by show (1 / 100 : ℝ) ≤ 1 / 50; norm_num
        open_or := fun _ => Or.inr rfl
        rows := fun n => by rw [row_eq]; simp [twinLine]
        pr_pos := fun _ => one_pos
        pr_root := fun _ => rfl
        pr_sum := fun _ => by simp [twinLine] }
  · obtain ⟨m0, z, a, z', a', h1, -, -, h2⟩ := two_starts (W := atStart (twinLine q) 32) (K' := 64) (Kb := Kb) (k := 0)
      (base_at b h32) ⟨ho.lam_nonneg, ho.lam_le, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩
      (fun j => Or.inl (hℓ j)) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ rfl rfl hY0 hKb32 h64 hKb64 hKb hD
      (τ := 0) ⟨le_rfl, zero_le_one⟩
    exact ⟨m0, Kb, _, z, a, z', a', h1, h2, start_forgotten h1 (by show (32 : ℝ) ≤ 64; norm_num) (fun _ => rfl) f0 f1
      (f2 1 le_rfl)⟩
  · have hA : InProportion (twinLine q).toVData := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
    have hKq : (twinLine q).P.K0 ≤ Kb := hKb0
    obtain ⟨m0, z, a, h1, h2, h3, h4, h5, h6⟩ := band_split (W := twinLine q) (k := 0) b ho (fun j => Or.inl (hℓ j)) hA rfl rfl hY0
      hKq hKb hD (τ := 0) ⟨le_rfl, zero_le_one⟩
    obtain ⟨m1, z', a', k1, k2, k3, k4, k5, k6⟩ := band_split (W := twinLine q) (k := 0) b ho (fun j => Or.inl (hℓ j)) hA rfl rfl hY0
      hKq hKb hD (τ := 1) ⟨zero_le_one, le_rfl⟩
    have hm := lt_min h1 k1
    obtain ⟨g1, g2⟩ := split_remembered_NEGATIVE (lo := 1 / 100) (lower h3 hm (min_le_left _ _)) (lower k3 hm (min_le_right _ _))
      ((min_le_left _ _).trans h2) hKq le_rfl h4 k4 (fun _ => rfl) (by norm_num) (fun _ => le_rfl) h5 k5 zero_lt_one
      (fun n => by rw [capacity_stays b rfl h4, capacity_stays b rfl k4])
    exact ⟨_, z, a, z', a', h4.votes, k4.votes, h5, k5, _, g1, g2⟩

end Witness

end CoreForgetsStart

#print axioms CoreForgetsStart.order_abs
#print axioms CoreForgetsStart.gaps_abs
#print axioms CoreForgetsStart.euler_all
#print axioms CoreForgetsStart.eat_order
#print axioms CoreForgetsStart.worth_order
#print axioms CoreForgetsStart.next_order
#print axioms CoreForgetsStart.order_kept
#print axioms CoreForgetsStart.one_outcome_with_closures
#print axioms CoreForgetsStart.gaps_add_up
#print axioms CoreForgetsStart.eat_gap
#print axioms CoreForgetsStart.start_forgotten
#print axioms CoreForgetsStart.split_remembered_NEGATIVE
#print axioms CoreForgetsStart.band_split
#print axioms CoreForgetsStart.two_starts
#print axioms CoreForgetsStart.twin_falls
#print axioms CoreForgetsStart.starts_witness
