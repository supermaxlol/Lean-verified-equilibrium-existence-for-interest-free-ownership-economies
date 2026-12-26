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

/-! ## Equilibria with fixed loans -/

section Economy

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

section Defs

variable [Fintype S] (W : VInf S I κ J) (s : I → IHist S → ℝ) (c : ℝ) (q : IHist S → ℝ)
  (z : Plan (IHist S)) (a d : I → IHist S → ℝ)

/-- **What `j` may lend and owe.** It borrows at most `s j n` goods now. No loan is made while
financing is shut. -/
def LoanPlan (e : I → IHist S → ℝ) (j : I) : Prop :=
  ∀ n, -s j n ≤ q n * e j n ∧ (W.kap n = 0 → e j n = 0)

/-- **`j` gains, when plans may lend and owe at a fixed payment.** Off the subtree below `n` its
claims and loans stay as they are. -/
def GainsX (j : I) (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ (b : IHist S → ℝ) (e : I → IHist S → ℝ), Limits (W.house c) j b ∧ LoanPlan W s q e j ∧
    (∀ k, ¬ Below (itree S) n k → b k = a j k ∧ e j k = d j k) ∧
    (∀ k, 0 < cN (W.house c) (W.r c z) (yF q e y') j b k) ∧
    ∃ η > 0, ∃ᶠ N in atTop, valN (W.at c z (yF q d (W.y c z))) 0 j (a j) N + η
      ≤ valN (W.at c z (yF q e y')) 0 j b N

/-- A decisive coalition, by the claims its members hold, whose members all gain. A loan gives
no vote. -/
def MovesX (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota G ∧
    ∀ i ∈ G, GainsX W s c q z a d i n y'

/-- **Loans are safe.** The most that `j` can owe is at most its pay at every next node. So every
plan within the limits can be paid out of pay alone, at every shock and with financing shut. -/
def Safe : Prop := ∀ j n t, s j n / q n ≤ W.y c z j (ich n t)

/-- **The node laws and best plans with fixed loans.** Claims add up to capital, as in the core.
Loans add up to zero. All loans are safe. -/
structure AllocX : Prop where
  price : ∀ n, 0 < q n
  safe : Safe W s c q z
  limits : ∀ j, Limits (W.house c) j (a j)
  loans : ∀ j, LoanPlan W s q d j
  pos : ∀ j n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n
  best : ∀ j (b : IHist S → ℝ) (e : I → IHist S → ℝ), Limits (W.house c) j b → LoanPlan W s q e j →
    (∀ n, 0 < cN (W.house c) (W.r c z) (yF q e (W.y c z)) j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
      valN (W.at c z (yF q e (W.y c z))) 0 j b N
        ≤ valN (W.at c z (yF q d (W.y c z))) 0 j (a j) N + ε
  clear : ∀ n, z n 0 = ∑ j, a j n
  loans_clear : ∀ n, ∑ j, d j n = 0
  build : ∀ n, z n 1 = capOut (W.full c) plain z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n)
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1

/-- **A vote equilibrium with fixed loans and no last date.** -/
structure VoteEqX : Prop extends AllocX W s c q z a d where
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n),
    ¬ MovesX W s c q z a d n (ySplit (W.full c) plain z a n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    ¬ MovesX W s c q z a d n (yInv (W.full c) plain z a n θ)

/-- What a safe unit at the next date is worth to `j` at `n`, in goods now, at the plan in force. -/
noncomputable def worth (j : I) (n : IHist S) : ℝ :=
  (∑ t, mu (W.full c) plain z a j (ich n t)) / mu (W.full c) plain z a j n

end Defs

variable [Fintype S] {W : VInf S I κ J} {s : I → IHist S → ℝ} {c : ℝ} {q : IHist S → ℝ}
  {z : Plan (IHist S)} {a d : I → IHist S → ℝ}

omit [Fintype S] [Fintype I] [DecidableEq I] in
theorem yF_none (q : IHist S → ℝ) (y : I → IHist S → ℝ) : yF q (fun _ _ => 0) y = y := by
  funext j n
  unfold yF bef
  rcases (itree S).par n with _ | m <;> simp

/-- **Goods add up as in the core (PROVED).** What households eat is what claims bring, pay, and
no capital carried on. Loans add no term, since what one gets another gives at the same node. -/
theorem goods_same (h : ∀ n, ∑ j, d j n = 0) (hx : ∑ j, W.x0 j = 1) (hc : ∀ n, z n 0 = ∑ j, a j n)
    (n : IHist S) :
    ∑ j, cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n
      = W.r c z n * kN (W.full c) plain z n + ∑ j, W.y c z j n - z n 0 := by
  have h1 : ∑ j, ain (W.house c) j (a j) n = kN (W.full c) plain z n := by
    unfold ain kN
    rw [show (W.house c).tr.par n = (itree S).par n from rfl,
      show (W.full c).tr.par n = (itree S).par n from rfl]
    rcases (itree S).par n with _ | m
    · show ∑ j, W.x0 j * W.P.K0 = W.P.K0
      rw [← sum_mul, hx, one_mul]
    · exact (hc m).symm
  have h2 : ∑ j, bef (itree S) d j n = 0 := by
    unfold bef
    rcases (itree S).par n with _ | m
    · exact sum_const_zero
    · exact h m
  unfold cN yF
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, h1, sum_sub_distrib, sum_add_distrib, h2, ← mul_sum,
    h n, hc n]
  ring

/-- With the limit zero nobody lends either, since loans add up to zero. -/
theorem limit_zero (h : AllocX W (fun _ _ => 0) c q z a d) (j : I) (n : IHist S) : d j n = 0 := by
  have h1 : ∀ i ∈ univ, 0 ≤ d i n := fun i _ => by
    have := (h.loans i n).1
    rw [neg_zero] at this
    exact nonneg_of_mul_nonneg_right this (h.price n)
  exact (sum_eq_zero_iff_of_nonneg h1).1 (h.loans_clear n) j (mem_univ j)

/-- **With the limit zero it is the core (PROVED).** Every equilibrium with fixed loans at the limit
zero is one of the core, and nobody lends. -/
theorem zero_is_core_fixed (h : VoteEqX W (fun _ _ => 0) c q z a d) : W.VoteEq c z a := by
  have hd : d = fun _ _ => 0 := by funext j n; exact limit_zero h.toAllocX j n
  subst hd
  have hl : ∀ j, LoanPlan W (fun _ _ => 0) q (fun _ _ => 0) j := fun j n => ⟨by simp, fun _ => rfl⟩
  have hm : ∀ n y', W.Moves c z a n y' → MovesX W (fun _ _ => 0) c q z a (fun _ _ => 0) n y' := by
    rintro n y' ⟨G, hG, hg⟩
    refine ⟨G, hG, fun i hi => ?_⟩
    obtain ⟨b, h1, h2, h3, h4⟩ := hg i hi
    exact ⟨b, fun _ _ => 0, h1, hl i, fun k hk => ⟨h2 k hk, rfl⟩, by rwa [yF_none],
      by rw [yF_none, yF_none]; exact h4⟩
  have hb := h.best
  have hp := h.pos
  simp only [yF_none] at hb hp
  exact
    { limits := h.limits
      pos := hp
      best := fun j b h1 h2 => by
        have := hb j b (fun _ _ => 0) h1 (hl j)
        rw [yF_none] at this
        exact this h2
      clear := h.clear
      build := h.build
      split_mem := h.split_mem
      share_mem := h.share_mem
      split_unbeaten := fun n τ hτ h1 => h.split_unbeaten n τ hτ (hm _ _ h1)
      invest_unbeaten := fun n τ hτ h1 => h.invest_unbeaten n τ hτ (hm _ _ h1) }

/-! ## A price at which nobody trades -/

section Price

variable {lbar M ch m0 : ℝ} {k : ℕ}

/-- What a best plan of the core still has to come goes to zero. -/
theorem worth_sum [Nonempty S] (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch)
    (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (hA : W.Alloc c z a) (j : I)
    (hj : 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) :
    ∃ Q, Tendsto (fun N => dsum N fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (W.y c z) j (a j) n ^ (1 - W.σ j)) atTop (𝓝 Q) := by
  have hσ := hb.σ_gt_one j
  have hs1 : 0 < W.σ j - 1 := by linarith
  have hπ : ∀ n, 0 < (W.house c).π j n := fun n => mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n)
  obtain ⟨wl, hwl, hwX⟩ := wage_floor hfull
  have hnp := (nums_hold_plain (V := W.full c) (ψ := fun _ => m0) (M := M) (z := z) fun n _ => hband n).1
  have hy : ∀ n, W.lq * W.ℓ j * wl ≤ W.y c z j n := fun n => by
    have h1 := wage_low hfull hzB n
    have h2 : (W.full c).lab j n * wgN (W.full c) (hold (fun _ => m0) M) z n = W.y c z j n := by
      show (nums (W.full c) (hold (fun _ => m0) M) z).2 j n = _
      rw [hnp]; rfl
    rw [← h2]
    refine mul_le_mul (W.keep.lab_low j n) ?_ hwl.le (lab_nonneg hfull j n)
    have h3 := hwX n
    linarith [hwl]
  have hr : ∀ n, 1 - W.P.δ ≤ W.r c z n := fun n => by
    have h1 := (ret_mem hfull hzB hm0 (fun n => kFl_ge hfull hmK n) n).1
    rw [hnp] at h1; exact h1
  have hlq := W.keep.lq_pos
  obtain ⟨pl, low, Q', hp1, hp2, hp3, hp4⟩ := safe_plan hb h c (yl := W.lq * W.ℓ j * wl)
    (fun e => mul_pos (mul_pos hlq e) hwl) (mul_nonneg (mul_nonneg hlq.le (hb.ℓ_nonneg j)) hwl.le) hj
  have hcl : ∀ n, low n ≤ cN (W.house c) (W.r c z) (W.y c z) j pl n := fun n =>
    hp3 n _ _ (hr n) (hy n)
  have hw0 : ∀ n, 0 ≤ (W.house c).π j n * cN (W.house c) (W.r c z) (W.y c z) j (a j) n ^ (1 - W.σ j) :=
    fun n => mul_nonneg (hπ n).le (Real.rpow_nonneg (hA.pos j n).le _)
  refine CompleteLoopTreeRangeInfinite.dsum_tendsto hw0 (B := Q' + (W.σ j - 1)) fun N => ?_
  obtain ⟨N', h1, h2⟩ := ((hA.best j pl hp1 (fun n => (hp2 n).trans_le (hcl n)) 1 one_pos).and
    (eventually_ge_atTop N)).exists
  refine (dsum_mono hw0 h2).trans ?_
  have e : ∀ (p : IHist S → ℝ), (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j p n) →
      valN (W.at c z (W.y c z)) 0 j p N' = dsum N' (fun n => 1 / (W.σ j - 1) * (W.house c).π j n)
        - 1 / (W.σ j - 1) * dsum N' (fun n => (W.house c).π j n
          * cN (W.house c) (W.r c z) (W.y c z) j p n ^ (1 - W.σ j)) := fun p hp => by
    rw [← dsum_cmul (S := S), ← dsum_sub]
    refine dsum_congr fun n _ => ?_
    refine (congrArg _ (crraE_eq (hp n))).trans ?_
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
    show (W.house c).π j n * _ = _
    ring
  rw [e pl fun n => (hp2 n).trans_le (hcl n), e (a j) (hA.pos j)] at h1
  have h3 : dsum N' (fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (W.y c z) j pl n ^ (1 - W.σ j)) ≤ Q' := by
    refine (dsum_mono' (fun n => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hp2 n) (hcl n) (by linarith)) (hπ n).le) N').trans
      (dsum_le_lim (fun n => mul_nonneg (hπ n).le (Real.rpow_nonneg (hp2 n).le _)) hp4 N')
  have h4 : 1 / (W.σ j - 1) * (dsum N' (fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (W.y c z) j (a j) n ^ (1 - W.σ j))) ≤ 1 / (W.σ j - 1) * (dsum N'
      (fun n => (W.house c).π j n * cN (W.house c) (W.r c z) (W.y c z) j pl n ^ (1 - W.σ j))
        + (W.σ j - 1)) := by
    have : 1 / (W.σ j - 1) * (W.σ j - 1) = 1 := by field_simp
    rw [mul_add, this]; linarith
  have h5 := le_of_mul_le_mul_left h4 (one_div_pos.mpr hs1)
  linarith

/-- **A price for a fixed loan in an equilibrium of the core (PROVED).** Take a vote equilibrium of the
core, with shocks and closures. Where financing is open let the price of a safe unit be at least
what it is worth to each household, and just that for who may owe. Let loans be safe. Then the
same decisions, claims and votes are an equilibrium with fixed loans, and nobody lends. -/
theorem price_supports [Nonempty S] [DecidableEq S] (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch)
    (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (hv : W.VoteEq c z a)
    (hs0 : ∀ j n, 0 ≤ s j n) (hq : ∀ n, 0 < q n) (hsafe : Safe W s c q z)
    (hw : ∀ j n, W.kap n ≠ 0 → worth W c z a j n ≤ q n ∧ (s j n = 0 ∨ worth W c z a j n = q n)) :
    VoteEqX W s c q z a (fun _ _ => 0) := by
  classical
  have hπ : ∀ j n, 0 < (W.house c).π j n := fun j n =>
    mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n)
  have hmu : ∀ j n, 0 < mu (W.full c) plain z a j n := fun j n =>
    mul_pos (hπ j n) (Real.rpow_pos_of_pos (hv.pos j n) _)
  have hnp := (nums_hold_plain (V := W.full c) (ψ := fun _ => m0) (M := M) (z := z) fun n _ => hband n).1
  have hd : 0 ≤ 1 - W.P.δ := sub_nonneg.mpr hb.reg.δ_le_one
  have hr0 : ∀ n, 0 ≤ W.r c z n := fun n => by
    have h1 := (ret_mem hfull hzB hm0 (fun n => kFl_ge hfull hmK n) n).1
    rw [hnp] at h1; exact hd.trans h1
  have hy0 : ∀ j n, 0 ≤ W.y c z j n := fun j n => by
    have h1 := mul_nonneg (lab_nonneg hfull j n) ((low_pos hfull n).le.trans (wage_low hfull hzB n))
    have h2 : (W.full c).lab j n * wgN (W.full c) (hold (fun _ => m0) M) z n = W.y c z j n := by
      show (nums (W.full c) (hold (fun _ => m0) M) z).2 j n = _
      rw [hnp]; rfl
    rwa [h2] at h1
  have hval : ∀ (y' : I → IHist S → ℝ) j (p : IHist S → ℝ),
      (∀ n, 0 < cN (W.house c) (W.r c z) y' j p n) → ∀ N, valN (W.at c z y') 0 j p N
        = dsum N fun n => (W.house c).π j n * crraUtility (W.σ j) (cN (W.house c) (W.r c z) y' j p n) :=
    fun y' j p hp N => dsum_congr fun n _ => congrArg _ (crraE_eq (hp n))
  -- what a rival with loans can add
  have key : ∀ j (b : IHist S → ℝ) (e y' : I → IHist S → ℝ), Limits (W.house c) j b →
      LoanPlan W s q e j → (∀ n, 0 < cN (W.house c) (W.r c z) (yF q e y') j b n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (W.at c z (yF q e y')) 0 j b N ≤ valN (W.at c z (W.y c z)) 0 j (a j) N + ε
        + dsum N fun n => mu (W.full c) plain z a j n * (y' j n - W.y c z j n) := by
    intro j b e y' hbl hel hpc ε hε
    obtain ⟨Q, hQ⟩ := worth_sum hb h hfull hzB hm0 hmK hband hv.toAlloc j (hj j)
    have ht := (hQ.const_sub Q).eventually (gt_mem_nhds (show Q - Q < ε by linarith))
    filter_upwards [ht] with N hN
    rw [hval _ j b hpc, hval _ j (a j) (hv.pos j)]
    have := loan_bound (E := W.house c) (j := j) (σ := W.σ j) (y := W.y c z) (y' := y') (d := e) (q := q)
      rfl (hb.σ_gt_one j) (hπ j) (mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le) hd hr0 (hy0 j)
      (hv.limits j) (hv.pos j) (fun b hbl hbp ε hε => by
        filter_upwards [hv.best j b hbl hbp ε hε] with N hN
        rwa [hval _ j b hbp, hval _ j (a j) (hv.pos j)] at hN) hQ hbl (fun n => by
        by_cases hk : W.kap n = 0
        · rw [(hel n).2 hk, mul_zero]
        · obtain ⟨g1, g2⟩ := hw j n hk
          have g3 : (∑ t, mu (W.full c) plain z a j (ich n t)) = worth W c z a j n
              * mu (W.full c) plain z a j n := by
            unfold worth; rw [div_mul_cancel₀ _ (hmu j n).ne']
          show ((∑ t, mu (W.full c) plain z a j (ich n t)) - q n * mu (W.full c) plain z a j n) * e j n ≤ 0
          rw [g3, ← sub_mul]
          rcases le_or_gt 0 (e j n) with h1 | h1
          · exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hmu j n).le) h1
          · rcases g2 with g2 | g2
            · have := (hel n).1
              rw [g2, neg_zero] at this
              exact absurd (nonneg_of_mul_nonneg_right this (hq n)) (not_le.mpr h1)
            · rw [g2, sub_self, zero_mul, zero_mul]) (fun n => by
        unfold bef
        rcases hn : (itree S).par n with _ | m
        · simpa using hy0 j n
        · obtain ⟨t, rfl⟩ := ich_of_par hn
          refine le_trans ?_ (hsafe j m t)
          rw [le_div_iff₀ (hq m)]
          have := (hel m).1
          show -e j m * q m ≤ s j m
          linarith) hpc N
    have e1 : dsum N (fun n => (W.house c).π j n
        * cN (W.house c) (W.r c z) (W.y c z) j (a j) n ^ (-W.σ j) * (y' j n - W.y c z j n))
      = dsum N fun n => mu (W.full c) plain z a j n * (y' j n - W.y c z j n) := rfl
    rw [e1] at this
    linarith
  have hcore := (zero_is_core_inf hb.reg.K0_pos hb.x0_nonneg fun n => by
    unfold kN
    rcases (W.full c).tr.par n with _ | m
    · exact hb.reg.K0_pos
    · exact hm0.trans_le (hband m).1).mpr hv
  have hS := slopesF_of_votes hcore.toAllocF hfull hzB hband hcore.split_unbeaten hcore.invest_unbeaten
  have hvw : vw (W.full c) plain z a = xN (W.full c) plain z a := by
    funext n j
    refine max_eq_right (div_nonneg ?_ ?_)
    · unfold ain
      rcases (frame (W.full c) fun j => crraUtility ((W.full c).σ j)).tr.par n with _ | m
      · exact mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le
      · exact (hv.limits j m).1
    · unfold kN
      rcases (W.full c).tr.par n with _ | m
      · exact hb.reg.K0_pos.le
      · exact hm0.le.trans (hband m).1
  -- a gain is worth something at the member's own marginal utility
  have hgain : ∀ {i n y' N0}, (∀ m : IHist S, N0 ≤ m.1 → y' i m = W.y c z i m) →
      GainsX W s c q z a (fun _ _ => 0) i n y' →
      0 < dsum N0 fun m => mu (W.full c) plain z a i m * (y' i m - W.y c z i m) := by
    intro i n y' N0 h0 hg
    obtain ⟨b, e, h1, h2, -, h3, η, hη, h4⟩ := hg
    obtain ⟨N, ⟨g1, g2⟩, g3⟩ := ((h4.and_eventually (key i b e y' h1 h2 h3 (η / 2) (half_pos hη))).and_eventually
      (eventually_ge_atTop N0)).exists
    rw [yF_none] at g1
    rw [dsum_split g3] at g2
    have : dIco N0 N (fun m => mu (W.full c) plain z a i m * (y' i m - W.y c z i m)) = 0 := by
      unfold dIco
      refine sum_eq_zero fun t ht => sum_eq_zero fun v _ => ?_
      show _ * (y' i ⟨t, v⟩ - _) = 0
      rw [h0 ⟨t, v⟩ (mem_Ico.1 ht).1, sub_self, mul_zero]
    linarith
  have hl0 : LoanOK (W.full c) lbar M m0 4 (fun _ => m0) fun _ _ => 0 :=
    { nonneg := fun _ _ => le_rfl
      carry := fun j n => by
        have : bef (W.full c).tr (fun _ _ => (0 : ℝ)) j n = 0 := by
          unfold bef; rcases (W.full c).tr.par n with _ | m <;> rfl
        rw [this, mul_zero, mul_zero]
        exact mul_nonneg (lab_nonneg hfull j n) (low_pos hfull n).le }
  exact
    { price := hq
      safe := hsafe
      limits := hv.limits
      loans := fun j n => ⟨by rw [mul_zero]; linarith [hs0 j n], fun _ => rfl⟩
      pos := by rw [yF_none]; exact hv.pos
      best := fun j b e h1 h2 h3 ε hε => by
        rw [yF_none]
        filter_upwards [key j b e (W.y c z) h1 h2 h3 ε hε] with N hN
        simp only [sub_self, mul_zero] at hN
        have : dsum N (fun _ : IHist S => (0 : ℝ)) = 0 := by unfold dsum; simp
        linarith
      clear := hv.clear
      loans_clear := fun n => sum_const_zero
      build := hv.build
      split_mem := hv.split_mem
      share_mem := hv.share_mem
      split_unbeaten := fun n τ hτ ⟨G, hG, hg⟩ => by
        rw [← hvw] at hG
        refine split_no_move hS hfull hzB hband n τ hτ G hG fun i hi => hgain (fun m hm => ?_) (hg i hi)
        unfold ySplit VInf.y
        rw [ite_eq_right fun e => by rw [e] at hm; omega]; ring
      invest_unbeaten := fun n θ hθ ⟨G, hG, hg⟩ => by
        rw [← hvw] at hG
        refine invest_no_move hcore.toAllocF hS hfull hl0 hm0 hmK hzB hband n θ hθ G hG fun i hi =>
          hgain (fun m hm => ?_) (hg i hi)
        unfold yInv VInf.y
        rw [ite_eq_right fun e => by rw [e] at hm; omega,
          ite_eq_right (show ¬ (W.full c).tr.par m = some n from fun e => by
            have : m.1 = n.1 + 1 := (itree S).rank_par m n e
            omega)]
        ring }

end Price

end Economy

end CompleteLoopFixedLoan
