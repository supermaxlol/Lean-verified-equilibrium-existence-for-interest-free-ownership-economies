/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopBorrowZero

/-!
HEADER
-/

namespace CompleteLoopFixedLoan

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopTreeRange CompleteLoopVoteTreeCut
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq dat dat_succ dsum_eq dat_mono)
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopBorrowForever CompleteLoopBorrowZero

universe u

/-! ## A loan with a fixed payment -/

section House

variable {S I : Type*}

/-- **Income after loans.** `d j n` is what `j` gets at the next date for what it lent at `n`, the
same at every shock. It is below zero when `j` owes. The price of one unit is `q n`. -/
def yF (q : IHist S → ℝ) (d y : I → IHist S → ℝ) (j : I) (n : IHist S) : ℝ :=
  y j n + bef (itree S) d j n - q n * d j n

variable [Fintype S] {E : TreeEcon (IHist S) I} {j : I} {σ : ℝ}

/-- Payments of loans, summed over nodes, seen from the nodes where the loans are made. -/
theorem due_sum (f : IHist S → ℝ) (d : I → IHist S → ℝ) (N : ℕ) :
    dsum (N + 1) (fun n => f n * bef (itree S) d j n)
      = dsum N fun n => (∑ s, f (ich n s)) * d j n := by
  rw [dsum_eq, dsum_eq, sum_range_succ']
  have h0 : dat 0 (fun n : IHist S => f n * bef (itree S) d j n) = 0 := by
    refine sum_eq_zero fun h _ => ?_
    have : bef (itree S) d j ⟨0, h⟩ = 0 := by
      unfold bef; rw [show (itree S).par ⟨0, h⟩ = none from rfl]
    show f _ * _ = 0
    rw [this, mul_zero]
  rw [h0, add_zero]
  refine sum_congr rfl fun t _ => ?_
  rw [dat_succ]
  refine sum_congr rfl fun h _ => ?_
  show ∑ s, _ = (∑ s, _) * _
  rw [sum_mul]
  refine sum_congr rfl fun s _ => ?_
  have : bef (itree S) d j (ich ⟨t, h⟩ s) = d j ⟨t, h⟩ := by
    unfold bef; rw [show (itree S).par (ich ⟨t, h⟩ s) = some ⟨t, h⟩ from ipar_ich _ _]
  rw [this]

theorem slope_nonpos {G : ℝ → ℝ} {G' : ℝ} (h : HasDerivAt G G' 0) (h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), G t ≤ G 0) :
    G' ≤ 0 := by
  have h2 := (hasDerivAt_iff_tendsto_slope.mp h).mono_left
    (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => ne_of_gt ht)
  refine le_of_tendsto h2 ?_
  filter_upwards [h1, self_mem_nhdsWithin] with t h3 h4
  rw [slope_def_field, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h4)

/-- **What a loan is worth at most (PROVED).** `a` is a best plan without loans. A rival `b`, `d` may
lend and owe, and its income may be changed before depth `N`. Its loans are priced at least at the
household's own value of a safe unit when it lends, and at most at it when it owes. What it owes
can be paid out of its pay at every next node. Then up to depth `N` the rival is ahead by no
more than what the change in income is worth and what `a` still has to come. -/
theorem loan_bound (htr : E.tr = itree S) (hσ : 1 < σ) (hπ : ∀ n, 0 < E.π j n) (hF : 0 ≤ E.F0 j) (hd : 0 ≤ 1 - E.dep)
    {r q : IHist S → ℝ} {y y' : I → IHist S → ℝ} {a b : IHist S → ℝ} {d : I → IHist S → ℝ}
    (hr0 : ∀ n, 0 ≤ r n) (hy0 : ∀ n, 0 ≤ y j n) (hL : Limits E j a)
    (hpos : ∀ n, 0 < cN E r y j a n)
    (hbest : ∀ b, Limits E j b → (∀ n, 0 < cN E r y j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
      dsum N (fun n => E.π j n * crraUtility σ (cN E r y j b n))
        ≤ dsum N (fun n => E.π j n * crraUtility σ (cN E r y j a n)) + ε)
    {Q : ℝ} (hQ : Tendsto (fun N => dsum N fun n => E.π j n * cN E r y j a n ^ (1 - σ)) atTop (𝓝 Q))
    (hLb : Limits E j b)
    (hprice : ∀ n, ((∑ s, E.π j (ich n s) * cN E r y j a (ich n s) ^ (-σ))
      - q n * (E.π j n * cN E r y j a n ^ (-σ))) * d j n ≤ 0)
    (hsafe : ∀ n, -bef (itree S) d j n ≤ y j n)
    (hc : ∀ n, 0 < cN E r (yF q d y') j b n) (N : ℕ) :
    dsum N (fun n => E.π j n * crraUtility σ (cN E r (yF q d y') j b n))
      ≤ dsum N (fun n => E.π j n * crraUtility σ (cN E r y j a n))
        + (Q - dsum N fun n => E.π j n * cN E r y j a n ^ (1 - σ))
        + dsum N (fun n => E.π j n * cN E r y j a n ^ (-σ) * (y' j n - y j n)) := by
  have hs1 : 0 < σ - 1 := by linarith
  set ca := cN E r y j a with hca
  set w : ℝ → ℝ := fun c => c ^ (1 - σ) with hw
  set mu : IHist S → ℝ := fun n => E.π j n * ca n ^ (-σ) with hmu
  have hmu0 : ∀ n, 0 < mu n := fun n => mul_pos (hπ n) (Real.rpow_pos_of_pos (hpos n) _)
  have hmuc : ∀ n, mu n * ca n = E.π j n * w (ca n) := fun n => by
    simp only [hmu, hw]
    rw [mul_assoc, ← Real.rpow_add_one (hpos n).ne', show -σ + 1 = 1 - σ by ring]
  have hw0 : ∀ n, 0 ≤ E.π j n * w (ca n) := fun n =>
    mul_nonneg (hπ n).le (Real.rpow_nonneg (hpos n).le _)
  have hain0 : ∀ {p : IHist S → ℝ}, Limits E j p → ∀ n, 0 ≤ ain E j p n := fun hp n => by
    unfold ain
    rcases E.tr.par n with _ | m
    · exact hF
    · exact (hp m).1
  -- a small step towards the rival without its loans, and back to `a` from depth `N` on
  set X : IHist S → ℝ := fun n => r n * ain E j b n + y j n - (if n.1 < N then b n else 0) with hX
  set P : ℝ → IHist S → ℝ := fun t n => (1 - t) * a n + if n.1 < N then t * b n else 0 with hP
  have hainP : ∀ t (n : IHist S), ain E j (P t) n
      = if n.1 ≤ N then (1 - t) * ain E j a n + t * ain E j b n else (1 - t) * ain E j a n := by
    intro t n
    unfold ain
    rcases hm : E.tr.par n with _ | m
    · have h0 : n.1 = 0 := by
        rw [htr] at hm
        by_contra h
        obtain ⟨k, v⟩ := n
        cases k with
        | zero => exact h rfl
        | succ k => simp [itree, ipar] at hm
      rw [h0]; simp only [Nat.zero_le, ↓reduceIte]; ring
    · have hr1 : n.1 = m.1 + 1 := by
        rw [htr] at hm; exact (itree S).rank_par n m hm
      simp only [hP]
      by_cases h : n.1 ≤ N
      · simp only [h, show m.1 < N by omega, ↓reduceIte]
      · simp only [h, show ¬ m.1 < N by omega, ↓reduceIte, add_zero]
  have hcP : ∀ t (n : IHist S), n.1 ≤ N → cN E r y j (P t) n = ca n + t * (X n - ca n) := by
    intro t n hn
    simp only [hca, hX]
    unfold cN
    rw [hainP]
    simp only [hP, hn, ↓reduceIte]
    split_ifs <;> ring
  have hcP2 : ∀ t (n : IHist S), ¬ n.1 ≤ N → cN E r y j (P t) n = (1 - t) * ca n + t * y j n := by
    intro t n hn
    simp only [hca]
    unfold cN
    rw [hainP]
    simp only [hP, hn, show ¬ n.1 < N by omega, ↓reduceIte]
    ring
  have hLP : ∀ t, 0 ≤ t → t ≤ 1 → Limits E j (P t) := fun t h0 h1 n => by
    have h1' : 0 ≤ 1 - t := by linarith
    refine ⟨?_, fun hκ => ?_⟩
    · have := mul_nonneg h1' (hL n).1
      have := mul_nonneg h0 (hLb n).1
      simp only [hP]; split_ifs <;> linarith
    · have h2 := mul_le_mul_of_nonneg_left ((hL n).2 hκ) h1'
      have h3 := mul_le_mul_of_nonneg_left ((hLb n).2 hκ) h0
      have h4 := mul_nonneg h0 (mul_nonneg hd (hain0 hLb n))
      rw [hainP]
      simp only [hP]
      by_cases hn : n.1 < N
      · simp only [hn, hn.le, ↓reduceIte]; linarith
      · by_cases hn2 : n.1 ≤ N
        · simp only [hn, hn2, ↓reduceIte]; linarith
        · simp only [hn, hn2, ↓reduceIte]; linarith
  set T := Q - dsum (N + 1) (fun n => E.π j n * w (ca n)) with hT
  set G : ℝ → ℝ := fun t => dsum (N + 1) (fun n => E.π j n * crraUtility σ (ca n + t * (X n - ca n)))
    - ((1 - t) ^ (1 - σ) - 1) / (σ - 1) * T with hG
  have hstep : ∀ᶠ t in 𝓝[>] (0 : ℝ), G t ≤ G 0 := by
    have hposN : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k ∈ range (N + 1), ∀ h : Fin k → S,
        0 < ca ⟨k, h⟩ + t * (X ⟨k, h⟩ - ca ⟨k, h⟩) :=
      (eventually_all_finset _).mpr fun k _ => eventually_all.mpr fun h => by
        have t1 : Tendsto (fun t : ℝ => ca ⟨k, h⟩ + t * (X ⟨k, h⟩ - ca ⟨k, h⟩)) (𝓝 0)
            (𝓝 (ca ⟨k, h⟩ + 0 * (X ⟨k, h⟩ - ca ⟨k, h⟩))) :=
          tendsto_const_nhds.add (tendsto_id.mul_const _)
        rw [zero_mul, add_zero] at t1
        exact (t1.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (hpos _))
    filter_upwards [hposN, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with t h1 h2
    have h1t : 0 < 1 - t := by linarith [h2.2]
    have hlate : ∀ n : IHist S, ¬ n.1 ≤ N → (1 - t) * ca n ≤ cN E r y j (P t) n := fun n hn => by
      rw [hcP2 t n hn]; linarith [mul_nonneg h2.1.le (hy0 n)]
    have hall : ∀ n, 0 < cN E r y j (P t) n := fun n => by
      by_cases hn : n.1 ≤ N
      · rw [hcP t n hn]; exact h1 _ (mem_range.2 (by omega)) n.2
      · exact (mul_pos h1t (hpos n)).trans_le (hlate n hn)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, h3, hM⟩ := ((hbest (P t) (hLP t h2.1.le h2.2.le) hall ε hε).and
      (eventually_ge_atTop (N + 1))).exists
    rw [dsum_split hM, dsum_split hM] at h3
    have h4 : dsum (N + 1) (fun n => E.π j n * crraUtility σ (cN E r y j (P t) n))
        = dsum (N + 1) (fun n => E.π j n * crraUtility σ (ca n + t * (X n - ca n))) :=
      dsum_congr fun n hn => by rw [hcP t n (by omega)]
    have h5 : dIco (N + 1) M (fun n => E.π j n * crraUtility σ (ca n)
          - ((1 - t) ^ (1 - σ) - 1) / (σ - 1) * (E.π j n * w (ca n)))
        ≤ dIco (N + 1) M (fun n => E.π j n * crraUtility σ (cN E r y j (P t) n)) :=
      dIco_mono_on fun n hn _ => by
        have h6 : w (cN E r y j (P t) n) ≤ (1 - t) ^ (1 - σ) * w (ca n) := by
          simp only [hw]
          rw [← Real.mul_rpow h1t.le (hpos n).le]
          exact Real.rpow_le_rpow_of_nonpos (mul_pos h1t (hpos n)) (hlate n (by omega)) (by linarith)
        have e : ∀ c, crraUtility σ c = 1 / (σ - 1) - w c / (σ - 1) := fun c => by
          simp only [hw]; unfold crraUtility
          rw [← neg_div_neg_eq, neg_sub, neg_sub, ← sub_div]
        rw [e, e]
        have h7 := div_le_div_of_nonneg_right h6 hs1.le
        have h8 := mul_le_mul_of_nonneg_left h7 (hπ n).le
        have h9 : ((1 - t) ^ (1 - σ) - 1) / (σ - 1) * (E.π j n * w (ca n))
          = E.π j n * ((1 - t) ^ (1 - σ) * w (ca n) / (σ - 1)) - E.π j n * (w (ca n) / (σ - 1)) := by ring
        rw [h9]; linarith
    have h6 : dIco (N + 1) M (fun n => E.π j n * crraUtility σ (ca n)
          - ((1 - t) ^ (1 - σ) - 1) / (σ - 1) * (E.π j n * w (ca n)))
        = dIco (N + 1) M (fun n => E.π j n * crraUtility σ (ca n))
          - ((1 - t) ^ (1 - σ) - 1) / (σ - 1) * dIco (N + 1) M (fun n => E.π j n * w (ca n)) := by
      rw [← dIco_cmul]; unfold dIco; simp only [sum_sub_distrib]
    have h7 : 0 ≤ ((1 - t) ^ (1 - σ) - 1) / (σ - 1) := by
      refine div_nonneg (sub_nonneg.mpr ?_) hs1.le
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1t (by linarith [h2.1]) (by linarith)
    have h8 := mul_le_mul_of_nonneg_left (dIco_le hw0 hQ hM) h7
    simp only [hG, zero_mul, add_zero, sub_zero, Real.one_rpow, sub_self, zero_div]
    rw [h4] at h3
    linarith
  have hder : HasDerivAt G (dsum (N + 1) (fun n => mu n * (X n - ca n)) - T) 0 := by
    have k1 : ∀ n : IHist S, HasDerivAt (fun t => E.π j n * crraUtility σ (ca n + t * (X n - ca n)))
        (mu n * (X n - ca n)) 0 := fun n => by
      have g1 : HasDerivAt (fun t : ℝ => ca n + t * (X n - ca n)) (X n - ca n) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (X n - ca n)).const_add (ca n)
      have g2 := (HasDerivAt.comp (0 : ℝ) (by
        rw [zero_mul, add_zero]; exact crra_deriv hσ.ne' (hpos n)) g1).const_mul (E.π j n)
      exact g2.congr_deriv (by simp only [hmu]; ring)
    have k2 : HasDerivAt (fun t : ℝ => ((1 - t) ^ (1 - σ) - 1) / (σ - 1) * T) T 0 := by
      have g1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
      have g2 := (((g1.rpow_const (p := 1 - σ) (Or.inl (by norm_num))).sub_const 1).div_const
        (σ - 1)).mul_const T
      refine g2.congr_deriv ?_
      rw [sub_zero, Real.one_rpow]; field_simp; ring
    refine HasDerivAt.sub ?_ k2
    unfold dsum
    exact HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun h _ => k1 ⟨k, h⟩
  have h1 := slope_nonpos hder hstep
  -- the loans, seen from where they are made
  have h2 : dsum (N + 1) (fun n => mu n * bef (itree S) d j n) - dsum N (fun n => mu n * (q n * d j n))
      ≤ 0 := by
    rw [due_sum mu d N, ← dsum_sub]
    unfold dsum
    refine sum_nonpos fun k _ => sum_nonpos fun h _ => ?_
    have := hprice ⟨k, h⟩
    simp only [hmu]
    linarith
  have hsuc : ∀ f : IHist S → ℝ, dsum (N + 1) f = dsum N f + dat N f := fun f => by
    rw [dsum_eq, sum_range_succ]; rfl
  have h3 : -dat N (fun n => mu n * bef (itree S) d j n) ≤ dat N (fun n => mu n * X n) := by
    unfold dat
    rw [← sum_neg_distrib]
    refine sum_le_sum fun h _ => ?_
    have g1 := mul_nonneg (hr0 ⟨N, h⟩) (hain0 hLb ⟨N, h⟩)
    have g2 := hsafe ⟨N, h⟩
    have g3 : -bef (itree S) d j ⟨N, h⟩ ≤ X ⟨N, h⟩ := by
      simp only [hX, lt_irrefl, ↓reduceIte]; linarith
    have := mul_le_mul_of_nonneg_left g3 (hmu0 ⟨N, h⟩).le
    linarith
  have h4 : ∀ n : IHist S, n.1 < N → E.π j n * crraUtility σ (cN E r (yF q d y') j b n)
      ≤ E.π j n * crraUtility σ (ca n) + (mu n * (X n - ca n) + mu n * (y' j n - y j n)
        + (mu n * bef (itree S) d j n - mu n * (q n * d j n))) := fun n hn => by
    have g1 := (crra_supergradient_general (one_pos.trans hσ) hσ.ne' (hpos n)).2 _ (hc n)
    have g2 := mul_le_mul_of_nonneg_left g1 (hπ n).le
    refine g2.trans (le_of_eq ?_)
    simp only [hmu, hX, hn, ↓reduceIte, hca]
    unfold cN yF
    ring
  have h5 : dsum N (fun n => E.π j n * crraUtility σ (cN E r (yF q d y') j b n))
      ≤ dsum N (fun n => E.π j n * crraUtility σ (ca n) + (mu n * (X n - ca n) + mu n * (y' j n - y j n)
        + (mu n * bef (itree S) d j n - mu n * (q n * d j n)))) :=
    sum_le_sum fun k hk => sum_le_sum fun h _ => h4 ⟨k, h⟩ (mem_range.1 hk)
  have hadd : ∀ f g : IHist S → ℝ, dsum N (fun n => f n + g n) = dsum N f + dsum N g := fun f g => by
    unfold dsum; simp only [sum_add_distrib]
  have h6 : dsum (N + 1) (fun n => mu n * (X n - ca n))
      = dsum N (fun n => mu n * (X n - ca n)) + dat N (fun n => mu n * X n)
        - dat N (fun n => E.π j n * w (ca n)) := by
    rw [hsuc, add_sub_assoc]
    congr 1
    unfold dat
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun h _ => by
      show mu _ * (_ - _) = mu _ * _ - E.π j _ * w (ca _)
      rw [← hmuc]; ring
  rw [hadd, hadd, hadd, dsum_sub] at h5
  rw [h6] at h1
  rw [hsuc] at h2
  rw [hT, hsuc] at h1
  linarith

end House

end CompleteLoopFixedLoan
