/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopBorrowZero

/-!
# Loans with a fixed interest, beside the core

The core has no loan with a fixed interest. This file is a comparison. It asks what such a loan would
do in the core, and what it would cost. It must be kept apart from a loan in claims
(`CompleteLoopBorrowForever`), where the lender shares good and bad years.

## The loan

- At a node one can lend or borrow at the price `q n`. One unit pays one good at the next date, the same at
  every shock. The interest is `1 / q n - 1`.
- **The limit** `s j n` is on the goods borrowed now. What is due at the next date is then at most `s j n / q n`.
- **The market clears** when loans add up to zero at every node. Claims add up to capital, as in the core. So
  goods add up as in the core, with no new term (`goods_same`).
- **Default** is that what is due is more than a household can pay. There is none here, because loans have to be
  safe (`Safe`): the most that `j` can owe is at most its pay for work at every next node. Then every plan
  within the limits can be paid, at every shock, with financing shut and without a new loan (`safe_pays`).
- While financing is shut no loan is made. An old one is due and is paid.
- **Votes** go with claims held. A loan gives no vote. Voters compare plans that may lend and owe.

## PROVED

- `price_supports`: take a vote equilibrium of the core in the band, with real shocks and closures, and safe
  limits. Let the price be at least what a safe unit is worth to each household, and just that for who may
  owe. Then it is an equilibrium with fixed loans, votes included, and nobody lends.
- `priced_core`: so every equilibrium of the core in the band has a fixed interest at which nobody wants to lend,
  when nobody may owe. It is set by the household that values a safe unit most. The core tells it
  without having the loan.
- `alike_no_loans`: households in proportion, with the same patience and curvature. A safe unit is worth the same
  to all. So at one interest nobody lends or owes, for all limits at which loans are safe.
- `claims_to_fixed`: when the return of the next date is known one date ahead and financing is open, a fixed loan
  at that return is the loan in claims. Meals, goods and the sums borrowed are the same.
- `fixed_small_loop`: so for every economy of the core without shocks, and small limits, there are best plans
  with fixed loans and cleared markets, with no last date. The decisions are those voted when loans are in claims.
- `quiet_votes`: where no ballot moves anybody's income, such an allocation is a vote equilibrium for every rule.
- `zero_is_core_fixed`: with the limit zero it is the core.
- `loan_bound`: the step behind it. It says how much a rival plan with loans can be ahead at a given depth.
- `fixed_witness`: yearly numbers. A worker owes at every date at an interest of `1/24`, in a vote equilibrium.
- `no_loans_witness`: yearly numbers with real shocks and closures. Everybody may owe and nobody does.

## NEGATIVE

- `default_NEGATIVE`: drop only that loans are safe. A household that owes all it may can come to a shock at which
  it can't pay, whatever it plans. `default_example` has numbers.
- `differ_NEGATIVE`: with returns that differ between two shocks, no fixed payment is a loan in claims.
- `stakes_differ_NEGATIVE`: with a loan in claims a change in the return reaches lender and debtor. With a fixed
  loan it reaches only who holds the claims. So a household can gain from a ballot with one loan and lose from the
  same ballot with the other. This is why `fixed_small_loop` says nothing about votes. It is about given numbers,
  not about an equilibrium in which the outcome of a vote differs.

## Limits

- Equilibria with real shocks and with ballots that matter are in `CompleteLoopFixedForever`, for small limits. That somebody
  does owe in them is in `CompleteLoopFixedUsed`, when patience differs. For limits that are not small, existence is **OPEN**.
- In `priced_core` nobody may owe. When some may owe and value a safe unit less than others, there would be trade.
  `CompleteLoopFixedUsed` has that case.
- The interest can be below zero. That a price `q` is at most one is not shown in `priced_core`, `alike_no_loans` or
  `fixed_small_loop`. In `fixed_witness` it is `24/25`.
- In `fixed_witness` the votes hold because no ballot moves anything.
- Loans that can be missed, with a price that foresees it, are not here.
- The limits are given. The band is asked of the equilibrium, as in `CompleteLoopBorrowZero`.
- Not claimed: that a fixed interest is allowed or good, or that it is better or worse than sharing.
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

omit [Fintype S] in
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
        refine split_no_move hv.pos hS hfull hzB hband n τ hτ G hG fun i hi => hgain (fun m hm => ?_) (hg i hi)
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

omit [Fintype S] in
/-- Pay for work is above one floor per unit of labour, at every node. -/
theorem pay_low (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) : ∃ wl, 0 < wl ∧ ∀ j n, W.lq * W.ℓ j * wl ≤ W.y c z j n := by
  obtain ⟨wl, hwl, hwX⟩ := wage_floor hfull
  have hnp := (nums_hold_plain (V := W.full c) (ψ := fun _ => m0) (M := M) (z := z) fun n _ => hband n).1
  refine ⟨wl, hwl, fun j n => ?_⟩
  have h1 := wage_low hfull hzB n
  have h2 : (W.full c).lab j n * wgN (W.full c) (hold (fun _ => m0) M) z n = W.y c z j n := by
    show (nums (W.full c) (hold (fun _ => m0) M) z).2 j n = _
    rw [hnp]; rfl
  rw [← h2]
  refine mul_le_mul (W.keep.lab_low j n) ?_ hwl.le (lab_nonneg hfull j n)
  have h3 := hwX n
  linarith [hwl]

theorem worth_pos [Nonempty S] (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k)
    (hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n) (j : I) (n : IHist S) :
    0 < worth W c z a j n := by
  have hmu : ∀ n, 0 < mu (W.full c) plain z a j n := fun n =>
    mul_pos (mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n)) (Real.rpow_pos_of_pos (hpos j n) _)
  exact div_pos (sum_pos (fun t _ => hmu _) univ_nonempty) (hmu n)

end Price

/-- **Every equilibrium of the core has a fixed interest at which nobody lends (PROVED).** The price of
a safe unit is what it is worth to the household that values it most. At that price, with nobody
allowed to owe, the equilibrium stays one when people may also lend. The band comes from the data
alone, and every economy has an equilibrium in it. -/
theorem priced_core [Nonempty I] {D : VData I κ J} {lbar : ℝ} (hb : VoteBase D lbar) (k : ℕ)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) :
    ∃ m0 M cT ch, 0 < m0 ∧ 0 < cT ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J), W.toVData = D →
      InfOK W lbar k → (∃ z a, W.VoteEq cT z a ∧ InBand m0 M cT ch z) ∧
        ∀ z a, W.VoteEq cT z a → InBand m0 M cT ch z → ∃ q : IHist S → ℝ,
          (∀ j n, worth W cT z a j n ≤ q n) ∧ (∀ n, ∃ j, worth W cT z a j n = q n) ∧
          VoteEqX W (fun _ _ => 0) cT q z a (fun _ _ => 0) := by
  obtain ⟨m0, M, cT, ch, ε, h1, h2, h3, h4, h5, H⟩ := small_limit_data.{u} hb k hj
  refine ⟨m0, M, cT, ch, h1, h4, fun S _ _ _ W hW h => ?_⟩
  obtain ⟨hfull, H2⟩ := H S W hW h
  subst hW
  refine ⟨?_, fun z a hv hin => ?_⟩
  · obtain ⟨-, z, a, hv, hband, hzB⟩ := H2 (fun _ _ => 0)
      { lims := ⟨fun _ _ => le_rfl, fun j n _ _ => by
          have : bef (itree S) (fun _ _ => (0 : ℝ)) j n = 0 := by
            unfold bef; rcases (itree S).par n with _ | m <;> rfl
          rw [this, mul_zero]⟩
        small := fun j _ => mul_nonneg h5.le (mul_nonneg W.keep.lq_pos.le (hb.ℓ_nonneg j)) }
    refine ⟨z, a, (zero_is_core_inf hb.reg.K0_pos hb.x0_nonneg fun n => ?_).mp hv, fun n =>
      ⟨hband n, (hzB n).2.1⟩⟩
    unfold kN
    rcases (W.full cT).tr.par n with _ | m
    · exact hb.reg.K0_pos
    · exact h1.trans_le (hband m).1
  have hzB : z ∈ ZBox (W.full cT) M ch := fun n =>
    ⟨⟨h1.le.trans (hin n).1.1, (hin n).1.2⟩, (hin n).2, hv.split_mem n, hv.share_mem n⟩
  obtain ⟨wl, hwl, hy⟩ := pay_low hfull hzB fun n => (hin n).1
  have hle : ∀ j n, worth W cT z a j n ≤ univ.sup' univ_nonempty fun j => worth W cT z a j n :=
    fun j n => le_sup' (fun j => worth W cT z a j n) (mem_univ j)
  refine ⟨fun n => univ.sup' univ_nonempty fun j => worth W cT z a j n, hle, fun n => ?_, ?_⟩
  · obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' (univ_nonempty (α := I)) fun j => worth W cT z a j n
    exact ⟨j, hj.symm⟩
  · refine price_supports hb h hj hfull hzB h1 h2 (fun n => (hin n).1) hv (fun _ _ => le_rfl)
      (fun n => (worth_pos hb h hv.pos (Classical.arbitrary I) n).trans_le (hle _ n)) (fun j n t => ?_)
      fun j n _ => ⟨hle j n, Or.inl rfl⟩
    rw [zero_div]
    exact (mul_nonneg (mul_nonneg W.keep.lq_pos.le (hb.ℓ_nonneg j)) hwl.le).trans (hy j _)

/-- **People alike in proportion never use a fixed loan (PROVED).** They have the same patience and
curvature, and each starts with the same part of claims as of labour. With real shocks, closures
and votes there is an equilibrium of the core in which a safe unit is worth the same to all.
At that price it stays an equilibrium for all limits at which loans are safe. Nobody lends,
though anybody could. There are such limits above zero for everybody. -/
theorem alike_no_loans [DecidableEq S] [Nonempty S] [Nonempty I] [W.Plain] {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hP : CompleteLoopOneOutcome.InProportion W.toVData) :
    ∃ (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (q : IHist S → ℝ), 0 < c ∧ W.VoteEq c z a ∧
      (∀ n, 0 < q n) ∧ (∀ j n, worth W c z a j n = q n) ∧
      (∃ s : I → IHist S → ℝ, (∀ j n, 0 < s j n) ∧ Safe W s c q z) ∧
      ∀ s : I → IHist S → ℝ, (∀ j n, 0 ≤ s j n) → Safe W s c q z →
        VoteEqX W s c q z a (fun _ _ => 0) := by
  have hℓ : ∀ j, 0 < W.ℓ j := fun j => (hb.able j).elim id fun h => lt_of_lt_of_eq h (hP.own j)
  obtain ⟨m0, M, cT, ch, ε, h1, h2, h3, h4, h5, H⟩ := small_limit_data.{u} hb k fun j => Or.inl (hℓ j)
  obtain ⟨hfull, H2⟩ := H S W rfl ho
  obtain ⟨-, z, a, hvF, hband, hzB⟩ := H2 (fun _ _ => 0)
    { lims := ⟨fun _ _ => le_rfl, fun j n _ _ => by
        have : bef (itree S) (fun _ _ => (0 : ℝ)) j n = 0 := by
          unfold bef; rcases (itree S).par n with _ | m <;> rfl
        rw [this, mul_zero]⟩
      small := fun j _ => mul_nonneg h5.le (mul_nonneg W.keep.lq_pos.le (hb.ℓ_nonneg j)) }
  have hv : W.VoteEq cT z a := (zero_is_core_inf hb.reg.K0_pos hb.x0_nonneg fun n => by
    unfold kN
    rcases (W.full cT).tr.par n with _ | m
    · exact hb.reg.K0_pos
    · exact h1.trans_le (hband m).1).mp hvF
  have ha : ∀ j n, a j n = W.ℓ j * z n 0 := fun j n => by
    obtain ⟨t⟩ := ‹Nonempty S›
    have h4 := CompleteLoopOneOutcome.alike_share hb ho hP hv (ich n t) j
    have h5 : ain (W.house cT) j (a j) (ich n t) = a j n := by
      unfold ain; rw [show (W.house cT).tr.par (ich n t) = some n from ipar_ich n t]
    have h6 : kN (W.full cT) plain z (ich n t) = z n 0 := by
      unfold kN; rw [show (W.full cT).tr.par (ich n t) = some n from ipar_ich n t]; rfl
    rwa [h5, h6] at h4
  -- each eats its part of what all eat
  set C : IHist S → ℝ := fun n => W.r cT z n * kN (W.full cT) plain z n + wgN (W.full cT) plain z n - z n 0
    with hC
  have hc : ∀ j n, cN (W.house cT) (W.r cT z) (W.y cT z) j (a j) n = W.ℓ j * C n := fun j n => by
    unfold cN
    rw [CompleteLoopOneOutcome.alike_share hb ho hP hv n j, VInf.Plain.y, ha]
    simp only [hC]; ring
  have hCp : ∀ n, 0 < C n := fun n => by
    have := hv.pos (Classical.arbitrary I) n
    rw [hc] at this
    exact (mul_pos_iff_of_pos_left (hℓ _)).mp this
  have hmu : ∀ j n, mu (W.full cT) plain z a j n = W.ℓ j ^ (-W.σ j)
      * (W.P.β j ^ (itree S).rank n * W.pr n * C n ^ (-W.σ j)) := fun j n => by
    have e : mu (W.full cT) plain z a j n = W.P.β j ^ (itree S).rank n * W.pr n
        * cN (W.house cT) (W.r cT z) (W.y cT z) j (a j) n ^ (-W.σ j) := rfl
    rw [e, hc, Real.mul_rpow (hℓ j).le (hCp n).le]; ring
  have hwo : ∀ i j n, worth W cT z a i n = worth W cT z a j n := fun i j n => by
    have g : ∀ i, worth W cT z a i n
        = (∑ t, W.P.β i ^ (itree S).rank (ich n t) * W.pr (ich n t) * C (ich n t) ^ (-W.σ i))
          / (W.P.β i ^ (itree S).rank n * W.pr n * C n ^ (-W.σ i)) := fun i => by
      unfold worth
      simp only [hmu]
      rw [← mul_sum, mul_div_mul_left _ _ (Real.rpow_pos_of_pos (hℓ i) _).ne']
    rw [g, g, hP.β i j, hP.σ i j]
  obtain ⟨wl, hwl, hy⟩ := pay_low hfull hzB hband
  set j0 := Classical.arbitrary I
  have hq : ∀ n, 0 < worth W cT z a j0 n := worth_pos hb ho hv.pos j0
  refine ⟨cT, z, a, fun n => worth W cT z a j0 n, h4, hv, hq, fun j n => hwo j j0 n,
    ⟨fun j n => worth W cT z a j0 n * (W.lq * W.ℓ j * wl), fun j n =>
      mul_pos (hq n) (mul_pos (mul_pos W.keep.lq_pos (hℓ j)) hwl), fun j n t => ?_⟩, fun s hs hsafe =>
    price_supports hb ho (fun j => Or.inl (hℓ j)) hfull hzB h1 h2 hband hv hs hq hsafe
      fun j n _ => ⟨(hwo j j0 n).le, Or.inr (hwo j j0 n)⟩⟩
  rw [mul_div_cancel_left₀ _ (hq n).ne']
  exact hy j _

/-! ## Without shocks it is the loan in claims -/

section Known

variable {rr : IHist S → ℝ} {p : I → IHist S → ℝ}

/-- What is owed in claims, all together, as a part of all that is held. -/
noncomputable def lentPart (p : I → IHist S → ℝ) (n : IHist S) : ℝ :=
  (∑ j, max 0 (-p j n)) / ∑ j, max 0 (p j n)

/-- The claims that `j` holds when loans are fixed. Lenders put one equal part into loans. -/
noncomputable def keepClaims (p : I → IHist S → ℝ) (j : I) (n : IHist S) : ℝ :=
  (1 - lentPart p n) * max 0 (p j n)

omit [Fintype I] [DecidableEq I] [Fintype S] in
/-- When the return of the next date is known, claims and fixed loans at `1 / q` equal to it feed a
household alike. -/
theorem eats_same (E : TreeEcon (IHist S) I) (htr : E.tr = itree S) {r : IHist S → ℝ}
    (hr : ∀ n t, r (ich n t) = rr n) (h0 : ∀ n, 0 < rr n) (y : I → IHist S → ℝ) (b : IHist S → ℝ)
    (e : I → IHist S → ℝ) (j : I) (n : IHist S) :
    cN E r (yF (fun n => 1 / rr n) e y) j b n = cN E r y j (fun n => b n + 1 / rr n * e j n) n := by
  unfold cN yF ain bef
  rw [htr]
  rcases hn : (itree S).par n with _ | m
  · ring
  · obtain ⟨t, rfl⟩ := ich_of_par hn
    simp only
    rw [hr m t]
    have := (h0 m).ne'
    field_simp
    ring

/-- **A loan in claims, written as a fixed loan (PROVED).** Take an allocation with loans in claims, with
financing open, where the return of the next date is known one date ahead. Let the interest be
that return, so `1 / q` equals it. Then the same decisions, the same meals and the same sums
borrowed are an allocation with fixed loans. Claims are held by lenders only, and they add up to
capital. Loans add up to zero. -/
theorem claims_to_fixed (hA : AllocF W s c z p) (hs1 : ∀ j n, 0 ≤ s j n) (ho : ∀ n, W.kap n = 1) (hz : ∀ n, 0 < z n 0)
    (hr : ∀ n t, W.r c z (ich n t) = rr n) (h0 : ∀ n, 0 < rr n)
    (hsafe : Safe W s c (fun n => 1 / rr n) z) :
    AllocX W s c (fun n => 1 / rr n) z (keepClaims p)
      (fun j n => rr n * (p j n - keepClaims p j n)) := by
  have hq : ∀ n, 0 < 1 / rr n := fun n => one_div_pos.mpr (h0 n)
  have hk1 : ∀ n, W.kap n ≠ 0 := fun n => by rw [ho n]; exact one_ne_zero
  have hpm : ∀ j n, p j n = max 0 (p j n) - max 0 (-p j n) := fun j n => by
    rcases le_total 0 (p j n) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hsum : ∀ n, z n 0 = ∑ j, max 0 (p j n) - ∑ j, max 0 (-p j n) := fun n => by
    rw [hA.clear n, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => hpm j n
  have hL : ∀ n, 0 ≤ ∑ j, max 0 (-p j n) := fun n => sum_nonneg fun j _ => le_max_left _ _
  have hH : ∀ n, 0 < ∑ j, max 0 (p j n) := fun n => by linarith [hz n, hsum n, hL n]
  have hpart : ∀ n, 0 ≤ lentPart p n ∧ lentPart p n ≤ 1 := fun n =>
    ⟨div_nonneg (hL n) (hH n).le, (div_le_one (hH n)).2 (by linarith [hz n, hsum n])⟩
  have hke : ∀ n, ∑ j, keepClaims p j n = z n 0 := fun n => by
    unfold keepClaims
    rw [← mul_sum, sub_mul, one_mul]
    unfold lentPart
    rw [div_mul_cancel₀ _ (hH n).ne', hsum n]
  have hk0 : ∀ j n, 0 ≤ keepClaims p j n := fun j n =>
    mul_nonneg (sub_nonneg.mpr (hpart n).2) (le_max_left _ _)
  have hkle : ∀ j n, keepClaims p j n ≤ max 0 (p j n) := fun j n =>
    mul_le_of_le_one_left (le_max_left _ _) (by linarith [(hpart n).1])
  have hloan : ∀ j n, 1 / rr n * (rr n * (p j n - keepClaims p j n)) = p j n - keepClaims p j n :=
    fun j n => by have := (h0 n).ne'; field_simp
  have hs0 : ∀ j n, -s j n ≤ p j n := fun j n => by linarith [(hA.limits j n).1]
  have hback : ∀ (j : I) (n : IHist S), cN (W.house c) (W.r c z)
      (yF (fun n => 1 / rr n) (fun j n => rr n * (p j n - keepClaims p j n)) (W.y c z)) j (keepClaims p j) n
      = cN (W.house c) (W.r c z) (W.y c z) j (p j) n := fun j n => by
    rw [eats_same (W.house c) rfl hr h0]
    congr 1
    funext m
    rw [hloan]; ring
  have hval : ∀ (y1 y2 : I → IHist S → ℝ) j (b1 b2 : IHist S → ℝ),
      (∀ n, cN (W.house c) (W.r c z) y1 j b1 n = cN (W.house c) (W.r c z) y2 j b2 n) → ∀ N,
      valN (W.at c z y1) 0 j b1 N = valN (W.at c z y2) 0 j b2 N := fun y1 y2 j b1 b2 h N =>
    dsum_congr fun n _ => by
      show _ * _ = _ * _
      rw [at_eq, cN_eq, at_eq, cN_eq, h n]; rfl
  exact
    { price := hq
      safe := hsafe
      limits := fun j n => ⟨hk0 j n, fun h => absurd h (hk1 n)⟩
      loans := fun j n => ⟨by
        simp only [hloan]
        rcases le_total 0 (p j n) with h | h
        · have := hkle j n
          rw [max_eq_right h] at this
          linarith [hs1 j n]
        · have : keepClaims p j n = 0 := by unfold keepClaims; rw [max_eq_left h, mul_zero]
          rw [this]; linarith [hs0 j n], fun h => absurd h (hk1 n)⟩
      pos := fun j n => by rw [hback]; exact hA.pos j n
      best := fun j b e hbl hel hbp ε hε => by
        have hc := fun n => eats_same (W.house c) rfl hr h0 (W.y c z) b e j n
        filter_upwards [hA.best j (fun n => b n + 1 / rr n * e j n)
          (fun n => ⟨by have := (hel n).1; have := (hbl n).1; simp only at *; linarith,
            fun h => absurd h (hk1 n)⟩) (fun n => by rw [← hc]; exact hbp n) ε hε] with N hN
        rw [hval _ _ j _ _ hc, hval _ _ j _ _ (hback j)]
        exact hN
      clear := fun n => (hke n).symm
      loans_clear := fun n => by
        rw [← mul_sum, sum_sub_distrib, hke, hA.clear n, sub_self, mul_zero]
      build := hA.build
      split_mem := hA.split_mem
      share_mem := hA.share_mem }

end Known

/-- **Votes where nothing is at stake (PROVED).** When no ballot moves anybody's income, an allocation
with fixed loans is a vote equilibrium, for every voting rule. -/
theorem quiet_votes {lbar : ℝ} (hb : VoteBase W.toVData lbar) (hz : ∀ n, 0 < z n 0)
    (h : AllocX W s c q z a d)
    (h1 : ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n), ySplit (W.full c) plain z a n τ = W.y c z)
    (h2 : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, yInv (W.full c) plain z a n θ = W.y c z) :
    VoteEqX W s c q z a d := by
  have hx : ∀ n j, 0 ≤ xN (W.full c) plain z a n j := fun n j => by
    refine div_nonneg ?_ ?_
    · unfold ain
      rcases (frame (W.full c) fun j => crraUtility ((W.full c).σ j)).tr.par n with _ | m
      · exact mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le
      · exact (h.limits j m).1
    · unfold kN
      rcases (W.full c).tr.par n with _ | m
      · exact hb.reg.K0_pos.le
      · exact (hz m).le
  have hstay : ∀ n, ¬ MovesX W s c q z a d n (W.y c z) := by
    rintro n ⟨G, hG, hg⟩
    obtain ⟨i, hi⟩ := decisive_nonempty (W.keep.quota hb.quota n) (fun i => hx n i) hG
    obtain ⟨b, e, g1, g2, -, g3, η, hη, g4⟩ := hg i hi
    obtain ⟨N, k1, k2⟩ := (g4.and_eventually (h.best i b e g1 g2 g3 (η / 2) (half_pos hη))).exists
    linarith
  exact
    { toAllocX := h
      split_unbeaten := fun n τ hτ => by rw [h1 n τ hτ]; exact hstay n
      invest_unbeaten := fun n θ hθ => by rw [h2 n θ hθ]; exact hstay n }

end Economy

/-- **Small fixed loans in every economy of the core without shocks (PROVED).** Financing is open. From
the data come one band and one `ε > 0`. For all limits up to `ε` times least labour, on the goods
borrowed at a date, there are best plans with fixed loans and cleared markets, with no last date.
The interest is the return on claims. The decisions are those that people vote for when the same
loans are made in claims. That these decisions win a vote with fixed loans is not said. -/
theorem fixed_small_loop {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [Nonempty I]
    {D : VData I κ J} {lbar : ℝ} (hb : VoteBase D lbar)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) :
    ∃ m0 M cT ch ε, 0 < m0 ∧ 0 < cT ∧ 0 < ε ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Unique S] (W : VInf S I κ J), W.toVData = D →
      InfOK W lbar 0 → (∀ n, W.kap n = 1) → ∀ s, SmallF W s ε →
        ∃ (z : Plan (IHist S)) (p : I → IHist S → ℝ) (R : IHist S → ℝ), VoteEqF W s cT z p ∧
          InBand m0 M cT ch z ∧ (∀ n, 0 < R n ∧ W.r cT z (ich n default) = R n) ∧
          AllocX W s cT (fun n => 1 / R n) z (keepClaims p)
            (fun j n => R n * (p j n - keepClaims p j n)) := by
  obtain ⟨m0, M, cT, ch, ε, h1, h2, h3, h4, h5, H⟩ := small_limit_data.{u} hb 0 hj
  refine ⟨m0, M, cT, ch, ε, h1, h4, h5, fun S _ _ _ W hW h ho s l => ?_⟩
  obtain ⟨hfull, H2⟩ := H S W hW h
  subst hW
  obtain ⟨hl, z, p, hv, hband, hzB⟩ := H2 s l
  have hnp := (nums_hold_plain (V := W.full cT) (ψ := fun _ => m0) (M := M) (z := z) fun n _ => hband n).1
  have hmk : ∀ n, m0 ≤ kFl (W.full cT) (fun _ => m0) n := fun n => kFl_ge hfull h2 n
  have hr : ∀ n, 0 < W.r cT z n := fun n => by
    have g := (ret_mem hfull hzB h1 hmk n).1
    rw [hnp] at g
    exact (show 0 < 1 - W.P.δ by linarith [hb.δ_lt_one]).trans_le g
  refine ⟨z, p, fun n => W.r cT z (ich n default), hv, fun n => ⟨hband n, (hzB n).2.1⟩,
    fun n => ⟨hr _, rfl⟩, claims_to_fixed hv.toAllocF l.lims.nonneg ho
      (fun n => h1.trans_le (hband n).1) (fun n t => by rw [Subsingleton.elim t default])
      (fun n => hr _) fun j n t => ?_⟩
  rw [Subsingleton.elim t default, div_div_eq_mul_div, div_one]
  have g := lift_low hfull hzB hl (by norm_num) h1 hmk j (ich n default)
  rw [hnp] at g
  have g2 := mul_nonneg (lab_nonneg hfull j (ich n default)) (low_pos hfull (ich n default)).le
  have g3 : bef (W.full cT).tr s j (ich n default) = s j n := by
    unfold bef; rw [show (W.full cT).tr.par (ich n default) = some n from ipar_ich n _]
  unfold lift at g
  rw [g3] at g
  show s j n * W.r cT z (ich n default) ≤ W.y cT z j (ich n default)
  have e1 : (nums (W.full cT) plain z).2 j (ich n default) = W.y cT z j (ich n default) := rfl
  have e2 : (nums (W.full cT) plain z).1 (ich n default) = W.r cT z (ich n default) := rfl
  rw [e1, e2] at g
  linarith

/-! ## Witnesses -/

section Witness

open CompleteLoopLoansUsed CompleteLoopLongShareWorkers CompleteLoopLongShare CompleteLoopBorrowSmall
  CompleteLoopOneOutcome
open CompleteLoopTreeRangeWitness (scarceP)
open CompleteLoopCapitalRange (ordP)
open CompleteLoopRationed (capTot capTot_pos)
open CompleteLoopVoteMarket (fixedL)

/-- **Witness: a worker owes at a fixed interest (PROVED).** The yearly economy of
`CompleteLoopLoansUsed.loans_witness`, with no shocks. The interest is `1/24`, about 4% a year. At every
date the worker borrows `6/25` of a year's wages and has a quarter of those wages to pay a year
later. It may borrow up to a quarter. This is a vote equilibrium with no last date, with votes by
claims. The votes hold because no ballot moves anything here: the split of the levy is fixed and
there is compute to spare (`quiet_votes`). -/
theorem fixed_witness : ∃ (K c w : ℝ) (z : Plan (IHist Unit)) (a d : Fin 2 → IHist Unit → ℝ), 0 < K ∧
    0 < w ∧ VoteBase (lateW K c).toVData (1 / 50) ∧ InfOK (lateW K c) (1 / 50) 0 ∧
    VoteEqX (lateW K c) (fun _ _ => w / 4) c (fun _ => 24 / 25) z a d ∧
    ∀ n, d 1 n = -(1 / 4 * w) ∧ a 1 n = 0 ∧ d 0 n = 1 / 4 * w ∧ a 0 n = K := by
  obtain ⟨K, q, hK, hq, hD, hR⟩ := rest_level
  have b := lateW_base hK hq
  have ho : InfOK (lateW K q) (1 / 50) 0 := line_ok rfl rfl rfl
  have hcq : capTot (lateW K q).P = q := by show ∑ _j : Fin 1, q = q; simp
  have eα : (lateW K q).prod.α = 33 / 100 := by show (twinP q).α = _; norm_num [twinP, scarceP, ordP]
  have eδ : (lateW K q).P.δ = 2 / 25 := by show (twinP q).δ = _; norm_num [twinP, scarceP, ordP]
  have hpat : ∀ j, (lateW K q).P.β j * rate (lateW K q) (1 / 100) = 1 := fun j => by
    unfold rate
    rw [hcq, eα, eδ]
    show 24 / 25 * ((33 / 100 - 0 * (1 / 100)) * (fixedL (restP K q)).Y q K / K + (1 - 2 / 25)) = 1
    linear_combination hR
  have h : Rests (lateW K q) q (1 / 100) firstPart :=
    { opened := fun _ => rfl, levy := fun _ => rfl, wear := rfl
      plenty := by rw [hcq]; exact hD.le
      floor := hcq.ge
      split := rfl
      patience := hpat
      first := fun j => by show lateLab j (at' 0) = _; unfold lateLab; exact ite_eq_left rfl
      later := fun j t => by
        show lateLab j (at' (t + 1)) = _; unfold lateLab; exact ite_eq_right (Nat.succ_ne_zero t) }
  have hrate : rate (lateW K q) (1 / 100) = 25 / 24 := by
    have : 24 / 25 * rate (lateW K q) (1 / 100) = 1 := hpat 0
    linarith
  set w := wages (lateW K q) (1 / 100) with hw
  have hw0 : 0 < w := by
    have eω : (lateW K q).prod.ω = 62 / 100 := by
      show 1 - (twinP q).α - (twinP q).γ = _; norm_num [twinP, scarceP, ordP]
    refine mul_pos ?_ (b.mreg.Y_pos (capTot_pos b.reg) hK)
    rw [eω]; show (0 : ℝ) < 62 / 100 - (1 - 0) * (1 / 100); norm_num
  have h1 : held (lateW K q) (1 / 100) firstPart 1 = -(6 / 25 * w) := by
    show 0 * K - (1 / 2 - 1 / 4) * (24 / 25 * w) = _; ring
  have h0 : held (lateW K q) (1 / 100) firstPart 0 = K + 6 / 25 * w := by
    show 1 * K - (1 / 2 - 3 / 4) * (24 / 25 * w) = _; ring
  obtain ⟨-, er, ey, -, eiv⟩ := rest_facts b h
  have hB := loans_used b ho h (b := fun _ => w / 4) (fun j => by
    fin_cases j
    · show _ ≤ held (lateW K q) (1 / 100) firstPart 0
      rw [h0]; linarith
    · show _ ≤ held (lateW K q) (1 / 100) firstPart 1
      rw [h1]; linarith)
  set z := still (lateW K q).P.K0 (capTot (lateW K q).P) (lateW K q).tlo with hz
  set p : Fin 2 → IHist Unit → ℝ := fun j _ => held (lateW K q) (1 / 100) firstPart j with hp
  have hF := (open_same (b := fun _ => w / 4) fun _ => rfl).mpr hB
  have hz0 : ∀ n, 0 < z n 0 := fun _ => hK
  have hlast : ∀ (n : IHist Unit) t, (lateW K q).y q z 1 (ich n t) = 1 / 2 * w
      ∧ (lateW K q).y q z 0 (ich n t) = 1 / 2 * w := fun n t => by
    have g : ∀ j : Fin 2, (lateW K q).y q z j (ich n t) = 1 / 2 * w := fun j => by
      rw [ey]
      show lateLab j (ich n t) * w = _
      unfold lateLab
      rw [ite_eq_right (show ¬ (ich n t).1 = 0 from Nat.succ_ne_zero _)]
    exact ⟨g 1, g 0⟩
  have hX := claims_to_fixed (rr := fun _ => 25 / 24) hF.toAllocF (fun _ _ => by positivity) (fun _ => rfl) hz0
    (fun n t => by rw [er, hrate]) (fun _ => by norm_num) (fun j n t => by
      have : (lateW K q).y q z j (ich n t) = 1 / 2 * w := by
        fin_cases j
        · exact (hlast n t).2
        · exact (hlast n t).1
      rw [this, div_div_eq_mul_div, div_one]
      linarith)
  have e1 : ∀ n, p 1 n = -(6 / 25 * w) := fun _ => h1
  have e0 : ∀ n, p 0 n = K + 6 / 25 * w := fun _ => h0
  have k1 : ∀ n, keepClaims p 1 n = 0 := fun n => by
    unfold keepClaims
    rw [e1 n, max_eq_left (by linarith), mul_zero]
  have k0 : ∀ n, keepClaims p 0 n = K := fun n => by
    unfold keepClaims lentPart
    rw [Fin.sum_univ_two, Fin.sum_univ_two, e0 n, e1 n, max_eq_left (show -(K + 6 / 25 * w) ≤ 0 by linarith),
      max_eq_right (show 0 ≤ - -(6 / 25 * w) by linarith),
      max_eq_right (show 0 ≤ K + 6 / 25 * w by linarith), max_eq_left (show -(6 / 25 * w) ≤ 0 by linarith)]
    have : K + 6 / 25 * w ≠ 0 := by positivity
    field_simp
    ring
  have eq1 : (fun _ : IHist Unit => 1 / (25 / 24 : ℝ)) = fun _ => 24 / 25 := by funext; norm_num
  rw [eq1] at hX
  refine ⟨K, q, w, z, _, _, hK, hw0, b, ho, quiet_votes b hz0 hX (fun n τ hτ => ?_)
    (fun n θ _ => eiv (keepClaims p) n θ), fun n => ?_⟩
  · have hτ' : τ = z n 2 := le_antisymm hτ.2 hτ.1
    funext i m
    unfold ySplit VInf.y
    rw [hτ', sub_self, zero_mul, zero_mul, ite_self, add_zero]
  · show 25 / 24 * (p 1 n - keepClaims p 1 n) = _ ∧ keepClaims p 1 n = 0 ∧
      25 / 24 * (p 0 n - keepClaims p 0 n) = _ ∧ keepClaims p 0 n = K
    rw [k1, k0, e1 n, e0 n]
    exact ⟨by ring, rfl, by ring, rfl⟩

/-- **Witness with real shocks (PROVED).** Two households that are alike, yearly numbers, a cut in the levy's
income with chance `1/4` after every history that shuts financing for a date. There is a fixed
interest at which nobody lends or owes, though everybody may, up to limits above zero. -/
theorem no_loans_witness : ∃ (c : ℝ) (z : Plan (IHist Bool)) (a s : Fin 2 → IHist Bool → ℝ)
    (q : IHist Bool → ℝ), 0 < c ∧ (∀ n, 0 < q n) ∧ (∀ j n, 0 < s j n) ∧
      VoteEqX (twinRisk 1) s c q z a (fun _ _ => 0) := by
  obtain ⟨hb, ho⟩ := twinRisk_ok one_pos
  obtain ⟨c, z, a, q, h1, -, h2, -, ⟨s, h3, h4⟩, h5⟩ :=
    alike_no_loans hb ho ((twin_alike _ _ _ _).inProportion hb)
  exact ⟨c, z, a, s, q, h1, h2, h3, h5 s (fun j n => (h3 j n).le) h4⟩

end Witness

/-! ## Default, and what a fixed payment can't do -/

section Boundary

variable {S I : Type*}

/-- **Safe loans can always be paid (PROVED).** Whatever a household owes within safe limits, its pay
at the next node covers it, at every shock and without a new loan. -/
theorem safe_pays {q : IHist S → ℝ} {s y e : I → IHist S → ℝ} {j : I} (hq : ∀ n, 0 < q n)
    (hsafe : ∀ n t, s j n / q n ≤ y j (ich n t)) (he : ∀ n, -s j n ≤ q n * e j n) (n : IHist S) (t : S) :
    0 ≤ y j (ich n t) + bef (itree S) e j (ich n t) := by
  have h1 : bef (itree S) e j (ich n t) = e j n := by
    unfold bef; rw [show (itree S).par (ich n t) = some n from ipar_ich n t]
  rw [h1]
  have h2 := hsafe n t
  rw [div_le_iff₀ (hq n)] at h2
  have h3 := he n
  by_contra h
  have h4 := mul_neg_of_pos_of_neg (hq n) (not_le.mp h)
  linarith

/-- **NEGATIVE: drop only that loans are safe (PROVED).** A household holds no claims and owes all it may.
At one shock its pay, with all that it may borrow anew, is no more than what is due. Then it has
nothing to eat there, whatever it plans from that node on. It can't pay. -/
theorem default_NEGATIVE {E : TreeEcon (IHist S) I} (htr : E.tr = itree S) {r q : IHist S → ℝ}
    {y s e : I → IHist S → ℝ} {j : I} {b : IHist S → ℝ} {n : IHist S} {t : S} (hb : 0 ≤ b (ich n t))
    (h0 : b n = 0) (hd : q n * e j n = -s j n) (hq : 0 < q n)
    (hnew : -s j (ich n t) ≤ q (ich n t) * e j (ich n t))
    (hshort : y j (ich n t) + s j (ich n t) ≤ s j n / q n) :
    ¬ 0 < cN E r (yF q e y) j b (ich n t) := by
  have h1 : bef (itree S) e j (ich n t) = e j n := by
    unfold bef; rw [show (itree S).par (ich n t) = some n from ipar_ich n t]
  have h2 : ain E j b (ich n t) = 0 := by
    unfold ain; rw [htr, show (itree S).par (ich n t) = some n from ipar_ich n t]; exact h0
  have h3 : e j n = -(s j n / q n) := by
    field_simp; linarith
  unfold cN yF
  rw [h1, h2, h3]
  intro h
  linarith

/-- **An example of it (PROVED).** Two shocks and an interest of `1/24`. A household without claims borrows one
unit at the first date, all that it may. In the good year its pay is 2, and it can pay the `25/24` due.
In the bad year its pay is `1/2` and it may borrow `1/2` anew. All conditions of `default_NEGATIVE`
hold, so it can't eat there. -/
theorem default_example {E : TreeEcon (IHist Bool) I} (htr : E.tr = itree Bool) (j : I) (r : IHist Bool → ℝ) :
    ∃ (n : IHist Bool) (y s e : I → IHist Bool → ℝ), (∀ i m, 0 < y i m ∧ 0 < s i m) ∧
      24 / 25 * e j n = -s j n ∧ (∀ m, -s j m ≤ 24 / 25 * e j m) ∧
      y j (ich n true) + s j (ich n true) ≤ s j n / (24 / 25) ∧
      0 < cN E r (yF (fun _ => 24 / 25) e y) j (fun _ => 0) (ich n false) ∧
      ¬ 0 < cN E r (yF (fun _ => 24 / 25) e y) j (fun _ => 0) (ich n true) := by
  classical
  set n : IHist Bool := ⟨0, Fin.elim0⟩ with hn
  set y : I → IHist Bool → ℝ := fun _ m => if m = ich n true then 1 / 2 else 2 with hy
  set s : I → IHist Bool → ℝ := fun _ m => if m.1 = 0 then 1 else 1 / 2 with hs
  set e : I → IHist Bool → ℝ := fun _ m => if m.1 = 0 then -(25 / 24) else 0 with he
  have hc : ∀ t, ¬ (ich n t).1 = 0 := fun t => Nat.succ_ne_zero _
  have hne : ich n false ≠ ich n true := fun h => by
    have g : ∀ t : Bool, (ich n t).2 (Fin.last n.1) = t := fun t =>
      Fin.snoc_last (α := fun _ => Bool) t n.2
    have h' := congrFun (eq_of_heq (Sigma.mk.inj h).2) (Fin.last n.1)
    exact Bool.false_ne_true ((g false).symm.trans (h'.trans (g true)))
  have h1 : 24 / 25 * e j n = -s j n := by
    simp only [he, hs]; rw [ite_eq_left rfl, ite_eq_left rfl]; norm_num
  have h2 : ∀ m, -s j m ≤ 24 / 25 * e j m := fun m => by
    simp only [he, hs]; split_ifs <;> norm_num
  have h3 : y j (ich n true) + s j (ich n true) ≤ s j n / (24 / 25) := by
    simp only [hy, hs, ite_true]; rw [ite_eq_right (hc _), ite_eq_left rfl]; norm_num
  refine ⟨n, y, s, e, fun i m => ⟨?_, ?_⟩, h1, h2, h3, ?_, ?_⟩
  · simp only [hy]; split_ifs <;> norm_num
  · simp only [hs]; split_ifs <;> norm_num
  · have g1 : bef (itree Bool) e j (ich n false) = e j n := by
      unfold bef; rw [show (itree Bool).par (ich n false) = some n from ipar_ich n _]
    have g2 : ain E j (fun _ => 0) (ich n false) = 0 := by
      unfold ain; rw [htr, show (itree Bool).par (ich n false) = some n from ipar_ich n _]
    unfold cN yF
    rw [g1, g2]
    simp only [hy, he]
    rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_right (hc _)]
    norm_num
  · exact default_NEGATIVE htr le_rfl rfl h1 (by norm_num) (h2 _) h3

/-- **NEGATIVE: with real shocks the two loans differ (PROVED).** When claims bring different returns at
two shocks, no fixed payment equals what a loan of claims pays at both. -/
theorem differ_NEGATIVE {r1 r2 x : ℝ} (hr : r1 ≠ r2) (hx : x ≠ 0) : ¬ ∃ d : ℝ, d = r1 * x ∧ d = r2 * x := by
  rintro ⟨d, h1, h2⟩
  exact hr (mul_right_cancel₀ hx (h1.symm.trans h2))

/-- **NEGATIVE: a ballot weighs differently with the two loans (PROVED).** Capital's part of the levy goes up at
a node. Who stands with the part `x` in capital and has the part `l` of labour gains exactly when `x < l`.
A lender holds the part `x` of capital and has lent `v`, as a part of capital too. With a loan in claims
it stands at `x + v`. With a fixed loan it stands at `x`. When its labour is between the two, it
loses with one loan and gains with the other. Example: half of the capital, a loan of a fifth, three
fifths of all labour. -/
theorem stakes_differ_NEGATIVE :
    (∀ {x l v : ℝ}, x < l → l < x + v → 0 < l - x ∧ l - (x + v) < 0) ∧
      ∃ x l v : ℝ, 0 < x ∧ x < 1 ∧ 0 < v ∧ 0 < l ∧ l < 1 ∧ x < l ∧ l < x + v :=
  ⟨fun h1 h2 => ⟨by linarith, by linarith⟩, 1 / 2, 3 / 5, 1 / 5, by norm_num⟩

end Boundary

end CompleteLoopFixedLoan

#print axioms CompleteLoopFixedLoan.due_sum
#print axioms CompleteLoopFixedLoan.slope_nonpos
#print axioms CompleteLoopFixedLoan.loan_bound
#print axioms CompleteLoopFixedLoan.yF_none
#print axioms CompleteLoopFixedLoan.goods_same
#print axioms CompleteLoopFixedLoan.limit_zero
#print axioms CompleteLoopFixedLoan.zero_is_core_fixed
#print axioms CompleteLoopFixedLoan.worth_sum
#print axioms CompleteLoopFixedLoan.price_supports
#print axioms CompleteLoopFixedLoan.pay_low
#print axioms CompleteLoopFixedLoan.worth_pos
#print axioms CompleteLoopFixedLoan.priced_core
#print axioms CompleteLoopFixedLoan.alike_no_loans
#print axioms CompleteLoopFixedLoan.eats_same
#print axioms CompleteLoopFixedLoan.claims_to_fixed
#print axioms CompleteLoopFixedLoan.quiet_votes
#print axioms CompleteLoopFixedLoan.fixed_small_loop
#print axioms CompleteLoopFixedLoan.fixed_witness
#print axioms CompleteLoopFixedLoan.no_loans_witness
#print axioms CompleteLoopFixedLoan.safe_pays
#print axioms CompleteLoopFixedLoan.default_NEGATIVE
#print axioms CompleteLoopFixedLoan.default_example
#print axioms CompleteLoopFixedLoan.differ_NEGATIVE
#print axioms CompleteLoopFixedLoan.stakes_differ_NEGATIVE
