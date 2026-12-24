/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeHouse
import CompleteLoopTreeInfinite

/-!
# Best plans on cuts converge to a best plan with no last date

**Status: PROVED.**

`CompleteLoopTreeFamily` passes to the limit when every household has some
income at every node. A household that owns and never works has none. This file
passes to the limit for one household with a **safe plan** in place of income.

## The safe plan

`pl` keeps the household's limits. At each node it consumes at least `low`,
whatever the return and the income on any cut. The sum of
`π n * low n ^ (1 - σ)` over the whole tree is finite.

- A household with some labour: carry nothing, and consume its least income.
- An owner: carry the part `q` of its claims, and consume a part of the rest.

## Result

- `catch_limit` (**PROVED**): take a best plan on every cut, and let plans,
  returns and incomes converge node by node. Then the limit plan keeps the
  limits, consumes a positive amount at every node, and catches up with every
  plan that keeps the limits and consumes a positive amount.

The rival on a cut is a mixture of the rival plan and a small part `η` of the
safe plan, and after date `N` only that part of the safe plan. The limits do not
mention returns, so the mixture keeps them on every cut. What it loses is at
most `η Q` before date `N` and a tail of a finite sum after it.

## Limits

- Curvature is above one, and financing is open or closed at each node.
-/

namespace CompleteLoopTreeCatch

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CrraGeneralSigma

/-- A mixture of two amounts is worth at least the mixture of their worths. -/
theorem w_mix {σ x y η : ℝ} (hσ : 1 < σ) (hx : 0 < x) (hy : 0 < y) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ((1 - η) * x + η * y) ^ (1 - σ) ≤ (1 - η) * x ^ (1 - σ) + η * y ^ (1 - σ) := by
  have hc : 0 < (1 - η) * x + η * y := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simpa using hx
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hx.le) (mul_pos h hy)
  have hs := (crra_supergradient_general (one_pos.trans hσ) hσ.ne' hc).2
  have g1 := mul_le_mul_of_nonneg_left (hs x hx) (show 0 ≤ 1 - η by linarith)
  have g2 := mul_le_mul_of_nonneg_left (hs y hy) h0
  have e : ∀ c, crraUtility σ c = 1 / (σ - 1) - c ^ (1 - σ) / (σ - 1) := fun c => by
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub, ← sub_div]
  have hs1 : 0 < σ - 1 := by linarith
  simp only [e] at g1 g2
  set A := x ^ (1 - σ)
  set B := y ^ (1 - σ)
  set C := ((1 - η) * x + η * y) ^ (1 - σ)
  have h2 : C / (σ - 1) ≤ ((1 - η) * A + η * B) / (σ - 1) := by
    have : ((1 - η) * A + η * B) / (σ - 1) = (1 - η) * (A / (σ - 1)) + η * (B / (σ - 1)) := by ring
    rw [this]
    linarith
  exact (div_le_div_iff_of_pos_right hs1).mp h2

section Catch

variable {S I : Type*} [Fintype S] {E : TreeEcon (IHist S) I} {j : I} {σ : ℝ}

omit [Fintype S] in
/-- Claims brought in on a cut are those of the whole tree. -/
theorem ain_emb (htr : E.tr = itree S) (T : ℕ) (p : IHist S → ℝ) (n : Hist S T) :
    ain (trunc E T 0) j (fun ν => p (emb T ν)) n = ain E j p (emb T n) := by
  unfold ain
  rw [trunc_par E, Epar E htr]
  rcases histPar n with _ | m <;> rfl

/-- **Best plans on the cuts converge to a best plan (PROVED).** -/
theorem catch_limit (htr : E.tr = itree S) (hσ : 1 < σ) (hπ : ∀ n, 0 < E.π j n)
    (hF : 0 ≤ E.F0 j) (hd : 0 ≤ 1 - E.dep) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {rT : ∀ T, Hist S T → ℝ} {yT : ∀ T, I → Hist S T → ℝ} {aT : ∀ T, Hist S T → ℝ}
    (hr0 : ∀ T n, 0 ≤ rT T n) (hy0 : ∀ T n, 0 ≤ yT T j n)
    (hbest : ∀ T, BestN (trunc E T 0) σ (rT T) (yT T) j (aT T))
    {r : IHist S → ℝ} {y : I → IHist S → ℝ} {a : IHist S → ℝ}
    (hr : ∀ n, Tendsto (fun q => ext (φ q) (rT (φ q)) n) atTop (𝓝 (r n)))
    (hy : ∀ n, Tendsto (fun q => ext (φ q) (yT (φ q) j) n) atTop (𝓝 (y j n)))
    (ha : ∀ n, Tendsto (fun q => ext (φ q) (aT (φ q)) n) atTop (𝓝 (a n)))
    {pl low : IHist S → ℝ} (hpl : Limits E j pl) (hl0 : ∀ n, 0 < low n)
    (hlow : ∀ T n, low (emb T n)
      ≤ rT T n * ain E j pl (emb T n) + yT T j n - pl (emb T n))
    {Q : ℝ} (hQ : Tendsto (fun N => dsum N fun n => E.π j n * low n ^ (1 - σ)) atTop (𝓝 Q)) :
    Limits E j a ∧ (∀ n, 0 < cN E r y j a n) ∧
      ∀ b, Limits E j b → (∀ n, 0 < cN E r y j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
        dsum N (fun n => E.π j n * crraUtility σ (cN E r y j b n))
          ≤ dsum N (fun n => E.π j n * crraUtility σ (cN E r y j a n)) + ε := by
  have hs1 : 0 < σ - 1 := by linarith
  have hw0 : ∀ n, 0 < E.π j n * low n ^ (1 - σ) := fun n =>
    mul_pos (hπ n) (Real.rpow_pos_of_pos (hl0 n) _)
  have hsumQ : ∀ N, dsum N (fun n => E.π j n * low n ^ (1 - σ)) ≤ Q := fun N =>
    dsum_le_lim (fun n => (hw0 n).le) hQ N
  have hain0 : ∀ {p : IHist S → ℝ}, Limits E j p → ∀ n, 0 ≤ ain E j p n := fun hp n => by
    unfold ain
    rcases E.tr.par n with _ | m
    · exact hF
    · exact (hp m).1
  -- a plan of the whole tree, on a cut
  have hLim : ∀ {p : IHist S → ℝ}, Limits E j p → ∀ T,
      Limits (trunc E T 0) j fun ν => p (emb T ν) := fun hp T ν =>
    ⟨(hp _).1, fun hκ => by rw [ain_emb htr]; exact (hp _).2 hκ⟩
  have hcut : ∀ (p : IHist S → ℝ) T ν, cN (trunc E T 0) (rT T) (yT T) j (fun ν => p (emb T ν)) ν
      = rT T ν * ain E j p (emb T ν) + yT T j ν - p (emb T ν) := fun p T ν => by
    unfold cN; rw [ain_emb htr]
  have hπT : ∀ T ν, 0 < (trunc E T 0).π j ν := fun T ν => hπ _
  -- one floor of consumption
  have hQT : ∀ T, ∑ ν, (trunc E T 0).π j ν * low (emb T ν) ^ (1 - σ) ≤ Q := fun T => by
    have := sum_trunc T fun n => E.π j n * low n ^ (1 - σ)
    exact (le_of_eq this).trans (hsumQ _)
  have hQ0 : 0 < Q := by
    refine lt_of_lt_of_le ?_ (hQT 0)
    exact sum_pos (fun ν _ => hw0 _) ⟨⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩, mem_univ _⟩
  have hfl : ∀ T ν, (E.π j (emb T ν) / Q) ^ (1 / (σ - 1))
      ≤ cN (trunc E T 0) (rT T) (yT T) j (aT T) ν := fun T ν =>
    best_low (low := fun ν => low (emb T ν)) hσ (hπT T) (hbest T) (hLim hpl T) (fun _ => hl0 _)
      (fun ν => by rw [hcut]; exact hlow T ν) (hQT T) ν
  have hev : ∀ n : IHist S, ∀ᶠ q in atTop, n.1 ≤ φ q := fun n =>
    hφ.tendsto_atTop.eventually_ge_atTop n.1
  have hext : ∀ (T : ℕ) (f : Hist S T → ℝ) (n : IHist S) (h : n.1 ≤ T),
      ext T f n = f (nodeT T n h) := fun T f n h => ext_emb T f (nodeT T n h)
  have hc : ∀ {pk : ∀ T, IHist S → ℝ} {p : IHist S → ℝ},
      (∀ n, Tendsto (fun q => pk (φ q) n) atTop (𝓝 (p n))) → ∀ n,
      Tendsto (fun q => ext (φ q) (rT (φ q)) n * ain E j (pk (φ q)) n
        + ext (φ q) (yT (φ q) j) n - pk (φ q) n) atTop (𝓝 (cN E r y j p n)) := fun hp n =>
    (((hr n).mul (ain_tend E j n fun q _ => hp q)).add (hy n)).sub (hp n)
  have hca := hc (pk := fun T => ext T (aT T)) ha
  have hcaT : ∀ T (n : IHist S) (h : n.1 ≤ T), ext T (rT T) n * ain E j (ext T (aT T)) n
      + ext T (yT T j) n - ext T (aT T) n
      = cN (trunc E T 0) (rT T) (yT T) j (aT T) (nodeT T n h) := fun T n h => by
    unfold cN
    rw [ain_trunc E htr, hext T _ n h, hext T _ n h, hext T (aT T) n h]
    rfl
  have hpos : ∀ n, 0 < cN E r y j a n := fun n => by
    refine lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos (hπ n) hQ0) (1 / (σ - 1)))
      (ge_of_tendsto (hca n) ?_)
    filter_upwards [hev n] with q hq
    rw [hcaT _ n hq]
    exact hfl _ (nodeT _ n hq)
  have hL : Limits E j a := fun n => by
    refine ⟨ge_of_tendsto (ha n) ?_, fun hκ => le_of_tendsto_of_tendsto (ha n)
      ((ain_tend E j n fun q _ => ha q).const_mul (1 - E.dep)) ?_⟩
    · filter_upwards [hev n] with q hq
      rw [hext _ _ n hq]; exact ((hbest _).1 _).1
    · filter_upwards [hev n] with q hq
      have := ((hbest (φ q)).1 (nodeT _ n hq)).2 hκ
      rw [ain_trunc E htr] at this
      rw [hext _ _ n hq]; exact this
  refine ⟨hL, hpos, fun b hb hbc ε hε => ?_⟩
  set w : ℝ → ℝ := fun c => c ^ (1 - σ) with hw
  have hw1 : ∀ {x x' : ℝ}, 0 < x → x ≤ x' → w x' ≤ w x := fun hx hxx =>
    Real.rpow_le_rpow_of_nonpos hx hxx (by linarith)
  -- the safe plan in the limit
  have hcpl : ∀ n, low n ≤ cN E r y j pl n := fun n => by
    refine ge_of_tendsto (hc (pk := fun _ => pl) (fun n => tendsto_const_nhds) n) ?_
    filter_upwards [hev n] with q hq
    rw [hext _ _ n hq, hext _ _ n hq]
    exact hlow (φ q) (nodeT _ n hq)
  -- the main bound
  have key : ∀ η, 0 < η → η ≤ 1 → ∀ N,
      dsum N (fun n => E.π j n * w (cN E r y j a n))
        ≤ dsum N (fun n => E.π j n * w (cN E r y j b n)) + η * Q
          + η ^ (1 - σ) * (Q - dsum N fun n => E.π j n * low n ^ (1 - σ)) := by
    intro η hη hη1 N
    have h1η : 0 ≤ 1 - η := by linarith
    -- the mixture, and only the safe part from date `N` on
    set p : IHist S → ℝ := fun n => (if n.1 < N then (1 - η) * b n else 0) + η * pl n with hp
    have hplp : ∀ n, η * pl n ≤ p n := fun n => by
      simp only [hp]
      split_ifs
      · linarith [mul_nonneg h1η (hb n).1]
      · linarith
    have hainp : ∀ n, η * ain E j pl n ≤ ain E j p n := fun n => by
      unfold ain
      rcases E.tr.par n with _ | m
      · exact mul_le_of_le_one_left hF hη1
      · exact hplp m
    have hainb : ∀ n : IHist S, n.1 < N →
        ain E j p n = (1 - η) * ain E j b n + η * ain E j pl n := fun n hn => by
      unfold ain
      rcases hm : E.tr.par n with _ | m
      · ring
      · have hr1 : n.1 = m.1 + 1 := by
          rw [htr] at hm
          exact (itree S).rank_par n m hm
        simp only [hp, show m.1 < N by omega, ↓reduceIte]
    have hpL : Limits E j p := fun n => by
      refine ⟨(mul_nonneg hη.le (hpl n).1).trans (hplp n), fun hκ => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left ((hpl n).2 hκ) hη.le
      by_cases hn : n.1 < N
      · have h2 := mul_le_mul_of_nonneg_left ((hb n).2 hκ) h1η
        rw [hainb n hn]
        simp only [hp, hn, ↓reduceIte]
        linarith
      · have h2 := mul_le_mul_of_nonneg_left (hainp n) hd
        simp only [hp, hn, ↓reduceIte]
        linarith
    -- what the mixture consumes on a cut is at least its safe part
    have hpc : ∀ T ν, η * low (emb T ν) + (rT T ν * (ain E j p (emb T ν) - η * ain E j pl (emb T ν))
        - (p (emb T ν) - η * pl (emb T ν)))
        ≤ cN (trunc E T 0) (rT T) (yT T) j (fun ν => p (emb T ν)) ν := fun T ν => by
      rw [hcut]
      have h1 := mul_le_mul_of_nonneg_left (hlow T ν) hη.le
      have h2 := mul_le_mul_of_nonneg_right hη1 (hy0 T ν)
      linarith
    have hpt : ∀ T ν, N ≤ (emb T ν).1 → η * low (emb T ν)
        ≤ cN (trunc E T 0) (rT T) (yT T) j (fun ν => p (emb T ν)) ν := fun T ν hN => by
      refine le_trans ?_ (hpc T ν)
      have h1 := mul_nonneg (hr0 T ν) (sub_nonneg.mpr (hainp (emb T ν)))
      have h2 : p (emb T ν) = η * pl (emb T ν) := by
        simp only [hp, show ¬ (emb T ν).1 < N by omega, ↓reduceIte, zero_add]
      rw [h2]; linarith
    have hcp := hc (pk := fun _ => p) (fun n => tendsto_const_nhds)
    have hpb : ∀ n : IHist S, n.1 < N →
        cN E r y j p n = (1 - η) * cN E r y j b n + η * cN E r y j pl n := fun n hn => by
      unfold cN
      rw [hainb n hn]
      simp only [hp, hn, ↓reduceIte]
      ring
    have hpp : ∀ n : IHist S, n.1 < N → 0 < cN E r y j p n := fun n hn => by
      rw [hpb n hn]
      exact add_pos_of_nonneg_of_pos (mul_nonneg h1η (hbc n).le)
        (mul_pos hη ((hl0 n).trans_le (hcpl n)))
    -- on every late cut
    have hcutb : ∀ᶠ q in atTop, dsum N (fun n => E.π j n * w (ext (φ q) (rT (φ q)) n
          * ain E j (ext (φ q) (aT (φ q))) n + ext (φ q) (yT (φ q) j) n - ext (φ q) (aT (φ q)) n))
        ≤ dsum N (fun n => E.π j n * w (ext (φ q) (rT (φ q)) n * ain E j p n
          + ext (φ q) (yT (φ q) j) n - p n))
          + η ^ (1 - σ) * (Q - dsum N fun n => E.π j n * low n ^ (1 - σ)) := by
      have hposN : ∀ᶠ q in atTop, ∀ t ∈ range N, ∀ h : Fin t → S,
          0 < ext (φ q) (rT (φ q)) ⟨t, h⟩ * ain E j p ⟨t, h⟩
            + ext (φ q) (yT (φ q) j) ⟨t, h⟩ - p ⟨t, h⟩ :=
        (eventually_all_finset _).mpr fun t ht => eventually_all.mpr fun h =>
          (hcp ⟨t, h⟩).eventually_const_lt (hpp ⟨t, h⟩ (mem_range.mp ht))
      filter_upwards [hposN, hφ.tendsto_atTop.eventually_ge_atTop N] with q hq hqN
      set T := φ q
      have hall : ∀ ν, 0 < cN (trunc E T 0) (rT T) (yT T) j (fun ν => p (emb T ν)) ν := fun ν => by
        by_cases hν : (emb T ν).1 < N
        · have := hq _ (mem_range.mpr hν) (emb T ν).2
          rw [hcut]
          have e1 := ext_emb T (rT T) ν
          have e2 := ext_emb T (yT T j) ν
          rw [← e1, ← e2]; exact this
        · exact (mul_pos hη (hl0 _)).trans_le (hpt T ν (not_lt.mp hν))
      have hopt := (hbest T).2.2 _ (hLim hpL T) hall
      have e : ∀ c, crraUtility σ c = 1 / (σ - 1) - w c / (σ - 1) := fun c => by
        simp only [hw]
        unfold crraUtility
        rw [← neg_div_neg_eq, neg_sub, neg_sub, ← sub_div]
      unfold uN at hopt
      simp only [e, mul_sub, sum_sub_distrib, mul_div_assoc', ← sum_div] at hopt
      have h1 := (div_le_div_iff_of_pos_right hs1).mp
        (show (∑ ν, (trunc E T 0).π j ν * w (cN (trunc E T 0) (rT T) (yT T) j (aT T) ν)) / (σ - 1)
          ≤ (∑ ν, (trunc E T 0).π j ν
            * w (cN (trunc E T 0) (rT T) (yT T) j (fun ν => p (emb T ν)) ν)) / (σ - 1) by linarith)
      have f1 : ∑ ν, (trunc E T 0).π j ν * w (cN (trunc E T 0) (rT T) (yT T) j (aT T) ν)
          = dsum (T + 1) (fun n => E.π j n * w (ext T (rT T) n * ain E j (ext T (aT T)) n
            + ext T (yT T j) n - ext T (aT T) n)) := by
        rw [← sum_trunc]
        refine sum_congr rfl fun ν _ => ?_
        rw [hcaT T (emb T ν) (Nat.lt_succ_iff.mp ν.1.2)]
        rfl
      have f2 : ∑ ν, (trunc E T 0).π j ν
            * w (cN (trunc E T 0) (rT T) (yT T) j (fun ν => p (emb T ν)) ν)
          = dsum (T + 1) (fun n => E.π j n * w (ext T (rT T) n * ain E j p n
            + ext T (yT T j) n - p n)) := by
        rw [← sum_trunc]
        refine sum_congr rfl fun ν _ => ?_
        rw [hcut, ext_emb, ext_emb]; rfl
      rw [f1, f2, dsum_split (show N ≤ T + 1 by omega), dsum_split (show N ≤ T + 1 by omega)] at h1
      have h2 : 0 ≤ dIco N (T + 1) (fun n => E.π j n * w (ext T (rT T) n
          * ain E j (ext T (aT T)) n + ext T (yT T j) n - ext T (aT T) n)) := by
        have := dIco_mono_on (N := N) (M := T + 1) (f := fun _ : IHist S => (0 : ℝ))
          (g := fun n => E.π j n * w (ext T (rT T) n
            * ain E j (ext T (aT T)) n + ext T (yT T j) n - ext T (aT T) n)) fun n _ hn => by
          rw [hcaT T n (by omega)]
          exact mul_nonneg (hπ n).le (Real.rpow_nonneg ((hbest T).2.1 _).le _)
        refine le_trans (le_of_eq ?_) this
        unfold dIco; simp
      have h3 : dIco N (T + 1) (fun n => E.π j n * w (ext T (rT T) n * ain E j p n
          + ext T (yT T j) n - p n)) ≤ dIco N (T + 1) (fun n => η ^ (1 - σ)
            * (E.π j n * low n ^ (1 - σ))) := dIco_mono_on fun n hn1 hn2 => by
        have h4 := hpt T (nodeT T n (by omega)) hn1
        rw [hcut] at h4
        rw [hext T _ n (by omega), hext T _ n (by omega)]
        have h5 := mul_le_mul_of_nonneg_left (hw1 (mul_pos hη (hl0 n)) h4) (hπ n).le
        refine h5.trans (le_of_eq ?_)
        simp only [hw]
        rw [Real.mul_rpow hη.le (hl0 n).le]; ring
      rw [dIco_cmul] at h3
      have h4 := mul_le_mul_of_nonneg_left (dIco_le (fun n => (hw0 n).le) hQ
        (show N ≤ T + 1 by omega)) (Real.rpow_nonneg hη.le (1 - σ))
      linarith
    have hlimA : Tendsto (fun q => dsum N (fun n => E.π j n * w (ext (φ q) (rT (φ q)) n
          * ain E j (ext (φ q) (aT (φ q))) n + ext (φ q) (yT (φ q) j) n - ext (φ q) (aT (φ q)) n)))
        atTop (𝓝 (dsum N fun n => E.π j n * w (cN E r y j a n))) :=
      dsum_tend fun n _ => ((hca n).rpow_const (Or.inl (hpos n).ne')).const_mul _
    have hlimP : Tendsto (fun q => dsum N (fun n => E.π j n * w (ext (φ q) (rT (φ q)) n
          * ain E j p n + ext (φ q) (yT (φ q) j) n - p n)))
        atTop (𝓝 (dsum N fun n => E.π j n * w (cN E r y j p n))) :=
      dsum_tend fun n hn => ((hcp n).rpow_const (Or.inl (hpp n hn).ne')).const_mul _
    have h1 := le_of_tendsto_of_tendsto hlimA (hlimP.add_const _) hcutb
    refine h1.trans (add_le_add_left ?_ _)
    have h2 : dsum N (fun n => E.π j n * w (cN E r y j p n))
        ≤ dsum N (fun n => E.π j n * w (cN E r y j b n) + η * (E.π j n * low n ^ (1 - σ))) := by
      unfold dsum
      refine sum_le_sum fun t ht => sum_le_sum fun h _ => ?_
      have hn : (⟨t, h⟩ : IHist S).1 < N := mem_range.mp ht
      set n : IHist S := ⟨t, h⟩
      show E.π j n * w (cN E r y j p n)
        ≤ E.π j n * w (cN E r y j b n) + η * (E.π j n * low n ^ (1 - σ))
      rw [hpb n hn]
      have h3 := w_mix hσ (hbc n) ((hl0 n).trans_le (hcpl n)) hη.le hη1
      have h4 := mul_le_mul_of_nonneg_left (hw1 (hl0 n) (hcpl n)) hη.le
      have h5 := mul_nonneg hη.le (Real.rpow_nonneg (hbc n).le (1 - σ))
      have h6 : w ((1 - η) * cN E r y j b n + η * cN E r y j pl n)
          ≤ w (cN E r y j b n) + η * low n ^ (1 - σ) := by
        simp only [hw] at h4 ⊢
        linarith
      have := mul_le_mul_of_nonneg_left h6 (hπ n).le
      linarith
    refine h2.trans ?_
    have h3 : dsum N (fun n => E.π j n * w (cN E r y j b n) + η * (E.π j n * low n ^ (1 - σ)))
        = dsum N (fun n => E.π j n * w (cN E r y j b n))
          + η * dsum N (fun n => E.π j n * low n ^ (1 - σ)) := by
      rw [← dsum_cmul]
      unfold dsum
      simp only [sum_add_distrib]
    rw [h3]
    linarith [mul_le_mul_of_nonneg_left (hsumQ N) hη.le]
  -- a small part, then a late date
  set ε' := ε * (σ - 1) with hε'
  have hε0 : 0 < ε' := mul_pos hε hs1
  obtain ⟨η, hη, hη1, hηQ⟩ : ∃ η, 0 < η ∧ η ≤ 1 ∧ η * Q ≤ ε' / 2 := by
    refine ⟨min 1 (ε' / 2 / Q), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    rw [← le_div_iff₀ hQ0]; exact min_le_right _ _
  have ht : Tendsto (fun N => η ^ (1 - σ) * (Q - dsum N fun n => E.π j n * low n ^ (1 - σ))) atTop
      (𝓝 0) := by
    simpa using (hQ.const_sub Q).const_mul (η ^ (1 - σ))
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε0))] with N hN
  have h1 := key η hη hη1 N
  have h2 : dsum N (fun n => E.π j n * w (cN E r y j a n))
      ≤ dsum N (fun n => E.π j n * w (cN E r y j b n)) + ε' := by linarith
  have e : ∀ c : IHist S → ℝ, dsum N (fun n => E.π j n * crraUtility σ (c n))
      = dsum N (fun n => 1 / (σ - 1) * E.π j n) - 1 / (σ - 1) * dsum N (fun n => E.π j n * w (c n)) :=
    fun c => by
      rw [← dsum_cmul (S := S), ← dsum_sub]
      refine dsum_congr fun n _ => ?_
      simp only [hw]
      unfold crraUtility
      rw [← neg_div_neg_eq, neg_sub, neg_sub]; ring
  rw [e, e]
  have h3 := mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hs1).le
  have h4 : 1 / (σ - 1) * ε' = ε := by rw [hε']; field_simp
  rw [mul_add, h4] at h3
  linarith

end Catch

end CompleteLoopTreeCatch

#print axioms CompleteLoopTreeCatch.w_mix
#print axioms CompleteLoopTreeCatch.ain_emb
#print axioms CompleteLoopTreeCatch.catch_limit
