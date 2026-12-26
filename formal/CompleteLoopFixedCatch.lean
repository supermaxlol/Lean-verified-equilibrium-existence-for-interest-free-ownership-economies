/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopFixedHouse
import CompleteLoopFixedLoan

/-!
# Best plans with claims and loans, with no last date

This is a step for a comparison. The core has no loan with a fixed interest. A household holds claims and
loans with a fixed payment (`CompleteLoopFixedHouse`). Trees are cut at later and later last dates.

## PROVED

- `catch_loans`: take a best plan on every cut, with a dislike of loans that goes to zero, and let plans, returns,
  pay and prices of loans converge node by node. Then the limit is a best plan of claims and loans with no last
  date and no dislike. As `CompleteLoopTreeCatch.catch_limit`, with loans.
- `rival_bound`: how far a rival plan with loans can be ahead of a best one at a given depth, when pay may differ
  at some nodes. It is at most what the change in pay is worth, and what the best plan still has to come.

## The safe plan

A rival is followed to a date `N`. Then it is left for a small part of a safe plan, which holds claims only. What the rival
owes at `N` is paid from pay. This needs that the limit on what is due is at most the pay at every next node.

## Limits

- Curvature is above one, and financing is open or shut at each node.
-/

namespace CompleteLoopFixedCatch

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CrraGeneralSigma CompleteLoopTreeCatch
open CompleteLoopTreeRangeInfinite (dat dsum_eq)
open CompleteLoopFixedLoan (slope_nonpos)
open CompleteLoopBorrowFloor CompleteLoopFixedHouse

section Finite

variable {Nd I : Type*} [Fintype Nd] {E : TreeEcon Nd I} {σ κ : ℝ} {D U : Nd → ℝ} {r : Nd → ℝ}
  {y : I → Nd → ℝ} {q : Nd → ℝ} {j : I} {x : (Nd → ℝ) × (Nd → ℝ)}

omit [Fintype Nd] in
/-- Utility as a constant less a power. -/
theorem crra_w (σ c : ℝ) : crraUtility σ c = 1 / (σ - 1) - c ^ (1 - σ) / (σ - 1) := by
  unfold crraUtility
  rw [← neg_div_neg_eq, neg_sub, neg_sub, ← sub_div]

/-- A best plan, in powers of meals. -/
theorem best_w (hσ : 1 < σ) (hκ : 0 ≤ κ) (h : BestJ E σ κ D U r y q j x) {b : (Nd → ℝ) × (Nd → ℝ)}
    (hb : Limits E j b.1) (hl : Loan D U b.2) (hc : ∀ n, 0 < ct E r y q j b n) :
    ∑ n, E.π j n * ct E r y q j x n ^ (1 - σ)
      ≤ ∑ n, E.π j n * ct E r y q j b n ^ (1 - σ) + (σ - 1) * (κ * ∑ n, b.2 n ^ 2) := by
  have hs : 0 < σ - 1 := by linarith
  have h1 := h.2.2.2 b hb hl hc
  have h2 : 0 ≤ κ * ∑ n, x.2 n ^ 2 := mul_nonneg hκ (sum_nonneg fun n _ => sq_nonneg _)
  simp only [crra_w σ, mul_sub, sum_sub_distrib, mul_div_assoc', ← sum_div] at h1
  have h3 : (∑ n, E.π j n * ct E r y q j x n ^ (1 - σ)) / (σ - 1)
      ≤ (∑ n, E.π j n * ct E r y q j b n ^ (1 - σ)) / (σ - 1) + κ * ∑ n, b.2 n ^ 2 := by linarith
  rw [div_add' _ _ _ hs.ne', div_le_div_iff_of_pos_right hs] at h3
  linarith

omit [Fintype Nd] in
/-- A meal can't be small when its weight in a bounded sum is not. -/
theorem meal_low {w c B : ℝ} (hσ : 1 < σ) (hw : 0 < w) (hc : 0 < c) (h : w * c ^ (1 - σ) ≤ B) :
    (w / B) ^ (1 / (σ - 1)) ≤ c := by
  have hs : 0 < σ - 1 := by linarith
  have hB0 : 0 < B := (mul_pos hw (Real.rpow_pos_of_pos hc _)).trans_le h
  have hq := div_pos hw hB0
  by_contra hlt
  push Not at hlt
  have h5 := Real.rpow_lt_rpow_of_neg hc hlt (by linarith : 1 - σ < 0)
  rw [← Real.rpow_mul hq.le, show 1 / (σ - 1) * (1 - σ) = -1 by field_simp; ring,
    Real.rpow_neg_one, inv_div, div_lt_iff₀ hw] at h5
  linarith

end Finite

section Catch

variable {S I : Type*} {E : TreeEcon (IHist S) I} {j : I} {σ : ℝ}

/-- Meals on the whole tree, at numbers of a cut that are zero after it. -/
noncomputable def cX (E : TreeEcon (IHist S) I) (j : I) (T : ℕ) (r y q : Hist S T → ℝ) (b e : IHist S → ℝ)
    (n : IHist S) : ℝ :=
  ext T r n * ain E j b n + ext T y n + bef (itree S) (fun _ : I => e) j n - ext T q n * e n - b n

/-- What was lent before, on a cut. -/
theorem bef_emb (T : ℕ) (e : IHist S → ℝ) (n : Hist S T) :
    bef (histTree S T) (fun _ : I => fun ν => e (emb T ν)) j n = bef (itree S) (fun _ : I => e) j (emb T n) := by
  unfold bef
  rw [show (itree S).par (emb T n) = (histPar n).map (emb T) from emb_par T n,
    show (histTree S T).par n = histPar n from rfl]
  rcases histPar n with _ | m <;> rfl

/-- Meals of a plan of the whole tree on a cut. -/
theorem ct_emb (htr : E.tr = itree S) (T : ℕ) (r q : Hist S T → ℝ) (y : I → Hist S T → ℝ) (b e : IHist S → ℝ)
    (n : Hist S T) : ct (trunc E T 0) r y q j (fun ν => b (emb T ν), fun ν => e (emb T ν)) n
      = cX E j T r (y j) q b e (emb T n) := by
  rw [ct_eq, ain_emb htr]
  unfold cX
  rw [ext_emb, ext_emb, ext_emb, ← bef_emb T e n]
  rfl

theorem bef_tend {e : ℕ → IHist S → ℝ} {e0 : IHist S → ℝ} (h : ∀ n, Tendsto (fun q => e q n) atTop (𝓝 (e0 n)))
    (n : IHist S) : Tendsto (fun q => bef (itree S) (fun _ : I => e q) j n) atTop
      (𝓝 (bef (itree S) (fun _ : I => e0) j n)) := by
  unfold bef
  rcases (itree S).par n with _ | m
  · exact tendsto_const_nhds
  · exact h m

/-- Meals of a plan of a cut. -/
theorem ct_cut (htr : E.tr = itree S) (T : ℕ) (r q a d : Hist S T → ℝ) (y : I → Hist S T → ℝ) (n : Hist S T) :
    ct (trunc E T 0) r y q j (a, d) n = cX E j T r (y j) q (ext T a) (ext T d) (emb T n) := by
  have h : ((a, d) : (Hist S T → ℝ) × (Hist S T → ℝ))
      = (fun ν => ext T a (emb T ν), fun ν => ext T d (emb T ν)) :=
    Prod.ext (funext fun ν => (ext_emb T _ ν).symm) (funext fun ν => (ext_emb T _ ν).symm)
  rw [h]; exact ct_emb htr T _ _ _ _ _ n

/-- Meals converge with numbers and plans. -/
theorem cX_tend (htr : E.tr = itree S) {φ : ℕ → ℕ} {rT yT qT : ∀ T, Hist S T → ℝ} {r y q : IHist S → ℝ}
    (hr : ∀ n, Tendsto (fun p => ext (φ p) (rT (φ p)) n) atTop (𝓝 (r n)))
    (hy : ∀ n, Tendsto (fun p => ext (φ p) (yT (φ p)) n) atTop (𝓝 (y n)))
    (hq : ∀ n, Tendsto (fun p => ext (φ p) (qT (φ p)) n) atTop (𝓝 (q n)))
    {pk ek : ℕ → IHist S → ℝ} {p e : IHist S → ℝ} (hp : ∀ n, Tendsto (fun t => pk t n) atTop (𝓝 (p n)))
    (he : ∀ n, Tendsto (fun t => ek t n) atTop (𝓝 (e n))) (n : IHist S) :
    Tendsto (fun t => cX E j (φ t) (rT (φ t)) (yT (φ t)) (qT (φ t)) (pk t) (ek t) n) atTop
      (𝓝 (ct E r (fun _ => y) q j (p, e) n)) := by
  rw [ct_eq, htr]
  exact ((((hr n).mul (ain_tend E j n fun q _ => hp q)).add (hy n)).add (bef_tend he n)).sub
      ((hq n).mul (he n)) |>.sub (hp n)

variable [Fintype S]

/-- Sums of utility, in powers of meals. -/
theorem utility_sum (π x : IHist S → ℝ) (σ : ℝ) (N : ℕ) : dsum N (fun n => π n * crraUtility σ (x n))
    = dsum N (fun n => 1 / (σ - 1) * π n) - 1 / (σ - 1) * dsum N fun n => π n * x n ^ (1 - σ) := by
  rw [← dsum_cmul (S := S), ← dsum_sub]
  refine dsum_congr fun n _ => ?_
  rw [crra_w]; ring

/-- **Best plans with loans on the cuts converge to a best plan (PROVED).** `opn` are the nodes where loans may be made. -/
theorem catch_loans (htr : E.tr = itree S) (hσ : 1 < σ) (hπ : ∀ n, 0 < E.π j n)
    (hF : 0 ≤ E.F0 j) (hd : 0 ≤ 1 - E.dep) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {rT qT aT dT DT UT : ∀ T, Hist S T → ℝ} {yT : ∀ T, I → Hist S T → ℝ} {kT : ℕ → ℝ}
    (hr0 : ∀ T n, 0 ≤ rT T n) (hk0 : ∀ T, 0 ≤ kT T) (hk : Tendsto kT atTop (𝓝 0))
    (hbest : ∀ T, BestJ (trunc E T 0) σ (kT T) (DT T) (UT T) (rT T) (yT T) (qT T) j (aT T, dT T))
    {D : IHist S → ℝ} {opn : IHist S → Prop} (hD0 : ∀ n, 0 ≤ D n)
    (hDo : ∀ T n, n.1.val < T → opn (emb T n) → DT T n = D (emb T n) ∧ (T : ℝ) ≤ UT T n)
    (hDc : ∀ T n, ¬ (n.1.val < T ∧ opn (emb T n)) → DT T n = 0 ∧ UT T n = 0)
    (hpay : ∀ T n, bef (itree S) (fun _ : I => D) j (emb T n) ≤ yT T j n)
    {r y q a d : IHist S → ℝ}
    (hr : ∀ n, Tendsto (fun p => ext (φ p) (rT (φ p)) n) atTop (𝓝 (r n)))
    (hy : ∀ n, Tendsto (fun p => ext (φ p) (yT (φ p) j) n) atTop (𝓝 (y n)))
    (hq : ∀ n, Tendsto (fun p => ext (φ p) (qT (φ p)) n) atTop (𝓝 (q n)))
    (ha : ∀ n, Tendsto (fun p => ext (φ p) (aT (φ p)) n) atTop (𝓝 (a n)))
    (hdl : ∀ n, Tendsto (fun p => ext (φ p) (dT (φ p)) n) atTop (𝓝 (d n)))
    {pl low : IHist S → ℝ} (hpl : Limits E j pl) (hl0 : ∀ n, 0 < low n)
    (hlow : ∀ T n, low (emb T n)
      ≤ rT T n * ain E j pl (emb T n) + yT T j n - pl (emb T n))
    {Q : ℝ} (hQ : Tendsto (fun N => dsum N fun n => E.π j n * low n ^ (1 - σ)) atTop (𝓝 Q)) :
    Limits E j a ∧ (∀ n, -D n ≤ d n ∧ (¬ opn n → d n = 0)) ∧
      (∀ n, 0 < ct E r (fun _ => y) q j (a, d) n) ∧
      ∀ b e, Limits E j b → (∀ n, -D n ≤ e n ∧ (¬ opn n → e n = 0)) →
        (∀ n, 0 < ct E r (fun _ => y) q j (b, e) n) → ∀ ε > 0, ∀ᶠ N in atTop,
        dsum N (fun n => E.π j n * crraUtility σ (ct E r (fun _ => y) q j (b, e) n))
          ≤ dsum N (fun n => E.π j n * crraUtility σ (ct E r (fun _ => y) q j (a, d) n)) + ε := by
  classical
  have hs1 : 0 < σ - 1 := by linarith
  have hw0 : ∀ n, 0 < E.π j n * low n ^ (1 - σ) := fun n =>
    mul_pos (hπ n) (Real.rpow_pos_of_pos (hl0 n) _)
  have hsumQ : ∀ N, dsum N (fun n => E.π j n * low n ^ (1 - σ)) ≤ Q := fun N =>
    dsum_le_lim (fun n => (hw0 n).le) hQ N
  -- meals in the limit
  set C : (IHist S → ℝ) → (IHist S → ℝ) → IHist S → ℝ := fun b e n =>
    r n * ain E j b n + y n + bef (itree S) (fun _ : I => e) j n - q n * e n - b n with hC
  have hCe : ∀ b e n, ct E r (fun _ => y) q j (b, e) n = C b e n := fun b e n => by
    rw [ct_eq, htr]
  simp only [hCe]
  have hLim : ∀ {p : IHist S → ℝ}, Limits E j p → ∀ T,
      Limits (trunc E T 0) j fun ν => p (emb T ν) := fun hp T ν =>
    ⟨(hp _).1, fun hκ => by rw [ain_emb htr]; exact (hp _).2 hκ⟩
  have hπT : ∀ T ν, 0 < (trunc E T 0).π j ν := fun T ν => hπ _
  have hcown : ∀ T ν, ct (trunc E T 0) (rT T) (yT T) (qT T) j (aT T, dT T) ν
      = cX E j T (rT T) (yT T j) (qT T) (ext T (aT T)) (ext T (dT T)) (emb T ν) := fun T ν =>
    ct_cut htr T _ _ _ _ _ ν
  have hD1 : ∀ T n, 0 ≤ DT T n ∧ 0 ≤ UT T n := fun T n => by
    by_cases h : n.1.val < T ∧ opn (emb T n)
    · obtain ⟨h1, h2⟩ := hDo T n h.1 h.2
      exact ⟨h1 ▸ hD0 _, (Nat.cast_nonneg T).trans h2⟩
    · obtain ⟨h1, h2⟩ := hDc T n h
      rw [h1, h2]; exact ⟨le_rfl, le_rfl⟩
  -- one floor of meals
  have hcpl0 : ∀ T ν, low (emb T ν) ≤ cX E j T (rT T) (yT T j) (qT T) pl (fun _ => 0) (emb T ν) := fun T ν => by
    have h1 := hlow T ν
    unfold cX
    rw [ext_emb, ext_emb]
    have h2 : bef (itree S) (fun _ : I => fun _ => (0 : ℝ)) j (emb T ν) = 0 := by
      unfold bef; rcases (itree S).par (emb T ν) with _ | m <;> rfl
    rw [h2]; linarith
  have hQT : ∀ T, ∑ ν, (trunc E T 0).π j ν * low (emb T ν) ^ (1 - σ) ≤ Q := fun T => by
    have := sum_trunc T fun n => E.π j n * low n ^ (1 - σ)
    exact (le_of_eq this).trans (hsumQ _)
  have hQ0 : 0 < Q := by
    refine lt_of_lt_of_le ?_ (hQT 0)
    exact sum_pos (fun ν _ => hw0 _) ⟨⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩, mem_univ _⟩
  have hfl : ∀ T ν, (E.π j (emb T ν) / Q) ^ (1 / (σ - 1))
      ≤ ct (trunc E T 0) (rT T) (yT T) (qT T) j (aT T, dT T) ν := fun T ν => by
    refine meal_low hσ (hπ _) ((hbest T).2.2.1 ν) ?_
    have h1 := best_w hσ (hk0 T) (hbest T) (b := (fun ν => pl (emb T ν), fun ν => (fun _ => (0 : ℝ)) (emb T ν)))
      (hLim hpl T) (fun ν => ⟨neg_nonpos.mpr (hD1 T ν).1, (hD1 T ν).2⟩) (fun ν => by
        have := ct_emb (j := j) htr T (rT T) (qT T) (yT T) pl (fun _ => 0) ν
        rw [this]; exact (hl0 _).trans_le (hcpl0 T ν))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, mul_zero,
      add_zero] at h1
    refine le_trans ?_ (h1.trans (le_trans (sum_le_sum fun ν _ => ?_) (hQT T)))
    · exact single_le_sum (f := fun ν => (trunc E T 0).π j ν
        * ct (trunc E T 0) (rT T) (yT T) (qT T) j (aT T, dT T) ν ^ (1 - σ))
        (fun ν _ => mul_nonneg (hπT T ν).le (Real.rpow_nonneg ((hbest T).2.2.1 ν).le _)) (mem_univ ν)
    · refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hl0 _) ?_ (by linarith)) (hπT T ν).le
      have := ct_emb (j := j) htr T (rT T) (qT T) (yT T) pl (fun _ => 0) ν
      rw [this]; exact hcpl0 T ν
  have hev : ∀ n : IHist S, ∀ᶠ p in atTop, n.1 ≤ φ p := fun n =>
    hφ.tendsto_atTop.eventually_ge_atTop n.1
  have hc : ∀ {pk ek : ℕ → IHist S → ℝ} {p e : IHist S → ℝ},
      (∀ n, Tendsto (fun q => pk q n) atTop (𝓝 (p n))) → (∀ n, Tendsto (fun q => ek q n) atTop (𝓝 (e n))) → ∀ n,
      Tendsto (fun t => cX E j (φ t) (rT (φ t)) (yT (φ t) j) (qT (φ t)) (pk t) (ek t) n) atTop (𝓝 (C p e n)) :=
    fun hp he n => by rw [← hCe]; exact cX_tend htr (yT := fun T => yT T j) hr hy hq hp he n
  have hca := hc (pk := fun t => ext (φ t) (aT (φ t))) (ek := fun t => ext (φ t) (dT (φ t))) ha hdl
  have hpos : ∀ n, 0 < C a d n := fun n => by
    refine lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos (hπ n) hQ0) (1 / (σ - 1)))
      (ge_of_tendsto (hca n) ?_)
    filter_upwards [hev n] with p hp
    have h1 := hfl (φ p) (nodeT _ n hp)
    rw [hcown] at h1
    exact h1
  have hext : ∀ (T : ℕ) (f : Hist S T → ℝ) (n : IHist S) (h : n.1 ≤ T),
      ext T f n = f (nodeT T n h) := fun T f n h => ext_emb T f (nodeT T n h)
  have hL : Limits E j a := fun n => by
    refine ⟨ge_of_tendsto (ha n) ?_, fun hκ => le_of_tendsto_of_tendsto (ha n)
      ((ain_tend E j n fun q _ => ha q).const_mul (1 - E.dep)) ?_⟩
    · filter_upwards [hev n] with p hp
      rw [hext _ _ n hp]; exact ((hbest _).1 _).1
    · filter_upwards [hev n] with p hp
      have := ((hbest (φ p)).1 (nodeT _ n hp)).2 hκ
      rw [ain_trunc E htr] at this
      rw [hext _ _ n hp]; exact this
  have hDl : ∀ n, -D n ≤ d n ∧ (¬ opn n → d n = 0) := fun n => by
    refine ⟨ge_of_tendsto (hdl n) ?_, fun hn => tendsto_nhds_unique (hdl n) (tendsto_const_nhds.congr' ?_)⟩
    · filter_upwards [hev n] with p hp
      rw [hext _ _ n hp]
      refine le_trans ?_ ((hbest (φ p)).2.1 (nodeT _ n hp)).1
      by_cases h : (nodeT (φ p) n hp).1.val < φ p ∧ opn (emb (φ p) (nodeT (φ p) n hp))
      · rw [(hDo _ _ h.1 h.2).1]; exact le_rfl
      · rw [(hDc _ _ h).1, neg_zero]; exact neg_nonpos.mpr (hD0 n)
    · filter_upwards [hev n] with p hp
      rw [hext _ _ n hp]
      have h1 := (hbest (φ p)).2.1 (nodeT _ n hp)
      obtain ⟨h2, h3⟩ := hDc (φ p) (nodeT (φ p) n hp) fun h => hn h.2
      rw [h2, h3] at h1
      have h4 : -(0 : ℝ) ≤ dT (φ p) (nodeT (φ p) n hp) := h1.1
      have h5 : dT (φ p) (nodeT (φ p) n hp) ≤ 0 := h1.2
      linarith
  refine ⟨hL, hDl, hpos, fun b e hb he hbc ε hε => ?_⟩
  set w : ℝ → ℝ := fun c => c ^ (1 - σ) with hw
  have hw1 : ∀ {x x' : ℝ}, 0 < x → x ≤ x' → w x' ≤ w x := fun hx hxx =>
    Real.rpow_le_rpow_of_nonpos hx hxx (by linarith)
  -- the safe plan in the limit
  have hcpl : ∀ n, low n ≤ C pl (fun _ => 0) n := fun n => by
    refine ge_of_tendsto (hc (pk := fun _ => pl) (ek := fun _ _ => 0) (fun n => tendsto_const_nhds)
      (fun n => tendsto_const_nhds) n) ?_
    filter_upwards [hev n] with p hp
    exact hcpl0 (φ p) (nodeT _ n hp)
  -- the main bound
  have key : ∀ η, 0 < η → η ≤ 1 → ∀ N,
      dsum N (fun n => E.π j n * w (C a d n))
        ≤ dsum N (fun n => E.π j n * w (C b e n)) + η * Q
          + η ^ (1 - σ) * (Q - dsum N fun n => E.π j n * low n ^ (1 - σ)) := by
    intro η hη hη1 N
    have h1η : 0 ≤ 1 - η := by linarith
    set p : IHist S → ℝ := fun n => (if n.1 < N then (1 - η) * b n else 0) + η * pl n with hp
    set pe : IHist S → ℝ := fun n => if n.1 < N then (1 - η) * e n else 0 with hpe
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
    have hbefb : ∀ n : IHist S, n.1 < N → bef (itree S) (fun _ : I => pe) j n
        = (1 - η) * bef (itree S) (fun _ : I => e) j n := fun n hn => by
      unfold bef
      rcases hm : (itree S).par n with _ | m
      · simp
      · have hr1 : n.1 = m.1 + 1 := (itree S).rank_par n m hm
        simp only [hpe, show m.1 < N by omega, ↓reduceIte]
    have hbefD : ∀ n : IHist S, -((1 - η) * bef (itree S) (fun _ : I => D) j n)
        ≤ bef (itree S) (fun _ : I => pe) j n := fun n => by
      unfold bef
      rcases hm : (itree S).par n with _ | m
      · simp
      · simp only [hpe]
        split_ifs
        · have := mul_le_mul_of_nonneg_left (he m).1 h1η; linarith
        · linarith [mul_nonneg h1η (hD0 m)]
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
    -- from date `N` on, the mixture eats at least its safe part
    have hpt : ∀ T ν, N ≤ (emb T ν).1 → η * low (emb T ν)
        ≤ cX E j T (rT T) (yT T j) (qT T) p pe (emb T ν) := fun T ν hN => by
      have h1 := mul_le_mul_of_nonneg_left (hlow T ν) hη.le
      have h2 := mul_nonneg (hr0 T ν) (sub_nonneg.mpr (hainp (emb T ν)))
      have h3 := mul_le_mul_of_nonneg_left (hpay T ν) h1η
      have h4 := hbefD (emb T ν)
      have h5 : p (emb T ν) = η * pl (emb T ν) := by
        simp only [hp, show ¬ (emb T ν).1 < N by omega, ↓reduceIte, zero_add]
      have h6 : pe (emb T ν) = 0 := by simp only [hpe, show ¬ (emb T ν).1 < N by omega, ↓reduceIte]
      unfold cX
      rw [ext_emb, ext_emb, h5, h6]
      linarith
    have hcp := hc (pk := fun _ => p) (ek := fun _ => pe) (fun n => tendsto_const_nhds)
      (fun n => tendsto_const_nhds)
    have hpb : ∀ n : IHist S, n.1 < N →
        C p pe n = (1 - η) * C b e n + η * C pl (fun _ => 0) n := fun n hn => by
      have h2 : bef (itree S) (fun _ : I => fun _ => (0 : ℝ)) j n = 0 := by
        unfold bef; rcases (itree S).par n with _ | m <;> rfl
      simp only [hC]
      rw [hainb n hn, hbefb n hn, h2]
      simp only [hp, hpe, hn, ↓reduceIte]
      ring
    have hpp : ∀ n : IHist S, n.1 < N → 0 < C p pe n := fun n hn => by
      rw [hpb n hn]
      exact add_pos_of_nonneg_of_pos (mul_nonneg h1η (hbc n).le)
        (mul_pos hη ((hl0 n).trans_le (hcpl n)))
    set B := dsum N (fun n => pe n ^ 2) with hB
    -- on every late cut
    have hcutb : ∀ᶠ t in atTop, dsum N (fun n => E.π j n * w (cX E j (φ t) (rT (φ t)) (yT (φ t) j) (qT (φ t))
          (ext (φ t) (aT (φ t))) (ext (φ t) (dT (φ t))) n))
        ≤ dsum N (fun n => E.π j n * w (cX E j (φ t) (rT (φ t)) (yT (φ t) j) (qT (φ t)) p pe n))
          + (σ - 1) * (kT (φ t) * B)
          + η ^ (1 - σ) * (Q - dsum N fun n => E.π j n * low n ^ (1 - σ)) := by
      have hposN : ∀ᶠ t in atTop, ∀ s ∈ range N, ∀ h : Fin s → S,
          0 < cX E j (φ t) (rT (φ t)) (yT (φ t) j) (qT (φ t)) p pe ⟨s, h⟩ :=
        (eventually_all_finset _).mpr fun s hs => eventually_all.mpr fun h =>
          (hcp ⟨s, h⟩).eventually_const_lt (hpp ⟨s, h⟩ (mem_range.mp hs))
      have hcapN : ∀ᶠ t in atTop, ∀ s ∈ range N, ∀ h : Fin s → S, pe ⟨s, h⟩ ≤ (φ t : ℝ) :=
        (eventually_all_finset _).mpr fun s _ => eventually_all.mpr fun h =>
          (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually_ge_atTop _
      filter_upwards [hposN, hcapN, hφ.tendsto_atTop.eventually_ge_atTop N] with t ht htc htN
      set T := φ t
      have hall : ∀ ν, 0 < ct (trunc E T 0) (rT T) (yT T) (qT T) j
          (fun ν => p (emb T ν), fun ν => pe (emb T ν)) ν := fun ν => by
        rw [ct_emb htr]
        by_cases hν : (emb T ν).1 < N
        · exact ht _ (mem_range.mpr hν) (emb T ν).2
        · exact (mul_pos hη (hl0 _)).trans_le (hpt T ν (not_lt.mp hν))
      have hLn : Loan (DT T) (UT T) fun ν => pe (emb T ν) := fun ν => by
        by_cases hν : (emb T ν).1 < N
        · have hνT : ν.1.val < T := lt_of_lt_of_le hν htN
          have e1 : pe (emb T ν) = (1 - η) * e (emb T ν) := by simp only [hpe, hν, ↓reduceIte]
          by_cases ho : opn (emb T ν)
          · obtain ⟨h1, h2⟩ := hDo T ν hνT ho
            refine ⟨?_, (htc _ (mem_range.mpr hν) (emb T ν).2).trans h2⟩
            show -DT T ν ≤ pe (emb T ν)
            rw [h1, e1]
            have h3 := mul_le_mul_of_nonneg_left (he (emb T ν)).1 h1η
            have h4 := mul_nonneg hη.le (hD0 (emb T ν))
            linarith
          · obtain ⟨h1, h2⟩ := hDc T ν fun h => ho h.2
            show -DT T ν ≤ pe (emb T ν) ∧ pe (emb T ν) ≤ UT T ν
            rw [h1, h2, e1, (he (emb T ν)).2 ho]; simp
        · have e1 : pe (emb T ν) = 0 := by simp only [hpe, hν, ↓reduceIte]
          show -DT T ν ≤ pe (emb T ν) ∧ pe (emb T ν) ≤ UT T ν
          rw [e1]; exact ⟨neg_nonpos.mpr (hD1 T ν).1, (hD1 T ν).2⟩
      have h1 := best_w hσ (hk0 T) (hbest T) (b := (fun ν => p (emb T ν), fun ν => pe (emb T ν)))
        (hLim hpL T) hLn hall
      have f1 : ∑ ν, (trunc E T 0).π j ν * ct (trunc E T 0) (rT T) (yT T) (qT T) j (aT T, dT T) ν ^ (1 - σ)
          = dsum (T + 1) (fun n => E.π j n * w (cX E j T (rT T) (yT T j) (qT T) (ext T (aT T))
            (ext T (dT T)) n)) := by
        rw [← sum_trunc]
        exact sum_congr rfl fun ν _ => by rw [hcown]; rfl
      have f2 : ∑ ν, (trunc E T 0).π j ν * ct (trunc E T 0) (rT T) (yT T) (qT T) j
            (fun ν => p (emb T ν), fun ν => pe (emb T ν)) ν ^ (1 - σ)
          = dsum (T + 1) (fun n => E.π j n * w (cX E j T (rT T) (yT T j) (qT T) p pe n)) := by
        rw [← sum_trunc]
        exact sum_congr rfl fun ν _ => by rw [ct_emb htr]; rfl
      have f3 : ∑ ν : Hist S T, pe (emb T ν) ^ 2 = B := by
        rw [sum_trunc T fun n => pe n ^ 2, dsum_split (show N ≤ T + 1 by omega)]
        have : dIco N (T + 1) (fun n => pe n ^ 2) = 0 := by
          unfold dIco
          refine sum_eq_zero fun s hs => sum_eq_zero fun h _ => ?_
          have : ¬ s < N := not_lt.mpr (mem_Ico.mp hs).1
          simp only [hpe, this, ↓reduceIte]; norm_num
        rw [this, add_zero]
      rw [f1, f2, f3, dsum_split (show N ≤ T + 1 by omega), dsum_split (show N ≤ T + 1 by omega)] at h1
      have h2 : 0 ≤ dIco N (T + 1) (fun n => E.π j n * w (cX E j T (rT T) (yT T j) (qT T) (ext T (aT T))
            (ext T (dT T)) n)) := by
        have := dIco_mono_on (N := N) (M := T + 1) (f := fun _ : IHist S => (0 : ℝ))
          (g := fun n => E.π j n * w (cX E j T (rT T) (yT T j) (qT T) (ext T (aT T)) (ext T (dT T)) n))
          fun n _ hn => by
            have h3 := (hbest T).2.2.1 (nodeT T n (by omega))
            rw [hcown] at h3
            exact mul_nonneg (hπ n).le (Real.rpow_nonneg h3.le _)
        refine le_trans (le_of_eq ?_) this
        unfold dIco; simp
      have h3 : dIco N (T + 1) (fun n => E.π j n * w (cX E j T (rT T) (yT T j) (qT T) p pe n))
          ≤ dIco N (T + 1) (fun n => η ^ (1 - σ) * (E.π j n * low n ^ (1 - σ))) :=
        dIco_mono_on fun n hn1 hn2 => by
          have h4 := hpt T (nodeT T n (by omega)) hn1
          have h5 := mul_le_mul_of_nonneg_left (hw1 (mul_pos hη (hl0 n)) h4) (hπ n).le
          refine h5.trans (le_of_eq ?_)
          simp only [hw]
          rw [Real.mul_rpow hη.le (hl0 n).le]; ring
      rw [dIco_cmul] at h3
      have h4 := mul_le_mul_of_nonneg_left (dIco_le (fun n => (hw0 n).le) hQ
        (show N ≤ T + 1 by omega)) (Real.rpow_nonneg hη.le (1 - σ))
      linarith
    have hlimA : Tendsto (fun t => dsum N (fun n => E.π j n * w (cX E j (φ t) (rT (φ t)) (yT (φ t) j)
          (qT (φ t)) (ext (φ t) (aT (φ t))) (ext (φ t) (dT (φ t))) n)))
        atTop (𝓝 (dsum N fun n => E.π j n * w (C a d n))) :=
      dsum_tend fun n _ => ((hca n).rpow_const (Or.inl (hpos n).ne')).const_mul _
    have hlimP : Tendsto (fun t => dsum N (fun n => E.π j n * w (cX E j (φ t) (rT (φ t)) (yT (φ t) j)
          (qT (φ t)) p pe n)))
        atTop (𝓝 (dsum N fun n => E.π j n * w (C p pe n))) :=
      dsum_tend fun n hn => ((hcp n).rpow_const (Or.inl (hpp n hn).ne')).const_mul _
    have hlimK : Tendsto (fun t => (σ - 1) * (kT (φ t) * B)) atTop (𝓝 0) := by
      simpa using ((hk.comp hφ.tendsto_atTop).mul_const B).const_mul (σ - 1)
    have h1 := le_of_tendsto_of_tendsto hlimA ((hlimP.add hlimK).add_const _) hcutb
    rw [add_zero] at h1
    refine h1.trans (add_le_add_left ?_ _)
    have h2 : dsum N (fun n => E.π j n * w (C p pe n))
        ≤ dsum N (fun n => E.π j n * w (C b e n) + η * (E.π j n * low n ^ (1 - σ))) := by
      unfold dsum
      refine sum_le_sum fun t ht => sum_le_sum fun h _ => ?_
      have hn : (⟨t, h⟩ : IHist S).1 < N := mem_range.mp ht
      set n : IHist S := ⟨t, h⟩
      show E.π j n * w (C p pe n) ≤ E.π j n * w (C b e n) + η * (E.π j n * low n ^ (1 - σ))
      rw [hpb n hn]
      have h3 := w_mix hσ (hbc n) ((hl0 n).trans_le (hcpl n)) hη.le hη1
      have h4 := mul_le_mul_of_nonneg_left (hw1 (hl0 n) (hcpl n)) hη.le
      have h5 := mul_nonneg hη.le (Real.rpow_nonneg (hbc n).le (1 - σ))
      have h6 : w ((1 - η) * C b e n + η * C pl (fun _ => 0) n)
          ≤ w (C b e n) + η * low n ^ (1 - σ) := by
        simp only [hw] at h4 ⊢
        linarith
      have := mul_le_mul_of_nonneg_left h6 (hπ n).le
      linarith
    refine h2.trans ?_
    have h3 : dsum N (fun n => E.π j n * w (C b e n) + η * (E.π j n * low n ^ (1 - σ)))
        = dsum N (fun n => E.π j n * w (C b e n))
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
  have h2 : dsum N (fun n => E.π j n * w (C a d n)) ≤ dsum N (fun n => E.π j n * w (C b e n)) + ε' := by linarith
  have e := fun c : IHist S → ℝ => utility_sum (E.π j) c σ N
  rw [e, e]
  have h3 := mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hs1).le
  have h4 : 1 / (σ - 1) * ε' = ε := by rw [hε']; field_simp
  rw [mul_add, h4] at h3
  linarith

/-- **How far a rival with loans can be ahead (PROVED).** `a`, `d` is a best plan at the pay `y`. The rival `b`, `e` keeps
the same limits, and its pay is `y'`. Up to depth `N` it is ahead by no more than what the change in pay is worth and
what the best plan still has to come. No condition on the prices of loans is needed. -/
theorem rival_bound (htr : E.tr = itree S) (hσ : 1 < σ) (hπ : ∀ n, 0 < E.π j n) (hF : 0 ≤ E.F0 j) (hd : 0 ≤ 1 - E.dep)
    {r q y y' a b d e D : IHist S → ℝ} {opn : IHist S → Prop}
    (hr0 : ∀ n, 0 ≤ r n) (hD0 : ∀ n, 0 ≤ D n) (hpay : ∀ n, bef (itree S) (fun _ : I => D) j n ≤ y n)
    (hL : Limits E j a) (hLd : ∀ n, -D n ≤ d n ∧ (¬ opn n → d n = 0))
    (hpos : ∀ n, 0 < ct E r (fun _ => y) q j (a, d) n)
    (hbest : ∀ b e, Limits E j b → (∀ n, -D n ≤ e n ∧ (¬ opn n → e n = 0)) →
        (∀ n, 0 < ct E r (fun _ => y) q j (b, e) n) → ∀ ε > 0, ∀ᶠ N in atTop,
        dsum N (fun n => E.π j n * crraUtility σ (ct E r (fun _ => y) q j (b, e) n))
          ≤ dsum N (fun n => E.π j n * crraUtility σ (ct E r (fun _ => y) q j (a, d) n)) + ε)
    {Q : ℝ} (hQ : Tendsto (fun N => dsum N fun n => E.π j n * ct E r (fun _ => y) q j (a, d) n ^ (1 - σ)) atTop (𝓝 Q))
    (hLb : Limits E j b) (hLe : ∀ n, -D n ≤ e n ∧ (¬ opn n → e n = 0))
    (hc : ∀ n, 0 < ct E r (fun _ => y') q j (b, e) n) (N : ℕ) :
    dsum N (fun n => E.π j n * crraUtility σ (ct E r (fun _ => y') q j (b, e) n))
      ≤ dsum N (fun n => E.π j n * crraUtility σ (ct E r (fun _ => y) q j (a, d) n))
        + (Q - dsum N fun n => E.π j n * ct E r (fun _ => y) q j (a, d) n ^ (1 - σ))
        + dsum N (fun n => E.π j n * ct E r (fun _ => y) q j (a, d) n ^ (-σ) * (y' n - y n)) := by
  have hs1 : 0 < σ - 1 := by linarith
  set ca := ct E r (fun _ => y) q j (a, d) with hca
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
  have hy0 : ∀ n, 0 ≤ y n := fun n => by
    refine le_trans ?_ (hpay n)
    unfold bef
    rcases (itree S).par n with _ | m
    · exact le_rfl
    · exact hD0 m
  -- a small step towards the rival, and back from depth `N` on
  set X : IHist S → ℝ := fun n => r n * ain E j b n + y n + bef (itree S) (fun _ : I => e) j n
    - (if n.1 < N then q n * e n + b n else 0) with hX
  set P : ℝ → IHist S → ℝ := fun t n => (1 - t) * a n + if n.1 < N then t * b n else 0 with hP
  set R : ℝ → IHist S → ℝ := fun t n => (1 - t) * d n + if n.1 < N then t * e n else 0 with hR
  have hroot : ∀ n : IHist S, E.tr.par n = none → n.1 = 0 := fun n hm => by
    rw [htr] at hm
    by_contra h
    obtain ⟨k, v⟩ := n
    cases k with
    | zero => exact h rfl
    | succ k => simp [itree, ipar] at hm
  have hup : ∀ n m : IHist S, E.tr.par n = some m → n.1 = m.1 + 1 := fun n m hm => by
    rw [htr] at hm; exact (itree S).rank_par n m hm
  have hainP : ∀ t (n : IHist S), ain E j (P t) n
      = if n.1 ≤ N then (1 - t) * ain E j a n + t * ain E j b n else (1 - t) * ain E j a n := by
    intro t n
    unfold ain
    rcases hm : E.tr.par n with _ | m
    · rw [hroot n hm]; simp only [Nat.zero_le, ↓reduceIte]; ring
    · have hr1 := hup n m hm
      simp only [hP]
      by_cases h : n.1 ≤ N
      · simp only [h, show m.1 < N by omega, ↓reduceIte]
      · simp only [h, show ¬ m.1 < N by omega, ↓reduceIte, add_zero]
  have hbefR : ∀ t (n : IHist S), bef (itree S) (fun _ : I => R t) j n
      = if n.1 ≤ N then (1 - t) * bef (itree S) (fun _ : I => d) j n + t * bef (itree S) (fun _ : I => e) j n
        else (1 - t) * bef (itree S) (fun _ : I => d) j n := by
    intro t n
    unfold bef
    rcases hm : (itree S).par n with _ | m
    · simp
    · have hr1 := hup n m (by rw [htr]; exact hm)
      simp only [hR]
      by_cases h : n.1 ≤ N
      · simp only [h, show m.1 < N by omega, ↓reduceIte]
      · simp only [h, show ¬ m.1 < N by omega, ↓reduceIte, add_zero]
  have hcP : ∀ t (n : IHist S), n.1 ≤ N → ct E r (fun _ => y) q j (P t, R t) n = ca n + t * (X n - ca n) := by
    intro t n hn
    simp only [hca, hX, ct_eq, htr]
    rw [hainP, hbefR]
    simp only [hP, hR, hn, ↓reduceIte]
    split_ifs <;> ring
  have hcP2 : ∀ t (n : IHist S), ¬ n.1 ≤ N →
      ct E r (fun _ => y) q j (P t, R t) n = (1 - t) * ca n + t * y n := by
    intro t n hn
    simp only [hca, ct_eq, htr]
    rw [hainP, hbefR]
    simp only [hP, hR, hn, show ¬ n.1 < N by omega, ↓reduceIte]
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
  have hLR : ∀ t, 0 ≤ t → t ≤ 1 → ∀ n, -D n ≤ R t n ∧ (¬ opn n → R t n = 0) := fun t h0 h1 n => by
    have h1' : 0 ≤ 1 - t := by linarith
    refine ⟨?_, fun ho => ?_⟩
    · have h2 := mul_le_mul_of_nonneg_left (hLd n).1 h1'
      have h3 := mul_le_mul_of_nonneg_left (hLe n).1 h0
      have h4 := mul_nonneg h0 (hD0 n)
      simp only [hR]; split_ifs <;> linarith
    · simp only [hR]; rw [(hLd n).2 ho, (hLe n).2 ho]; simp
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
    have hlate : ∀ n : IHist S, ¬ n.1 ≤ N → (1 - t) * ca n ≤ ct E r (fun _ => y) q j (P t, R t) n := fun n hn => by
      rw [hcP2 t n hn]; linarith [mul_nonneg h2.1.le (hy0 n)]
    have hall : ∀ n, 0 < ct E r (fun _ => y) q j (P t, R t) n := fun n => by
      by_cases hn : n.1 ≤ N
      · rw [hcP t n hn]; exact h1 _ (mem_range.2 (by omega)) n.2
      · exact (mul_pos h1t (hpos n)).trans_le (hlate n hn)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, h3, hM⟩ := ((hbest (P t) (R t) (hLP t h2.1.le h2.2.le) (hLR t h2.1.le h2.2.le) hall ε hε).and
      (eventually_ge_atTop (N + 1))).exists
    rw [dsum_split hM, dsum_split hM] at h3
    have h4 : dsum (N + 1) (fun n => E.π j n * crraUtility σ (ct E r (fun _ => y) q j (P t, R t) n))
        = dsum (N + 1) (fun n => E.π j n * crraUtility σ (ca n + t * (X n - ca n))) :=
      dsum_congr fun n hn => by rw [hcP t n (by omega)]
    have h5 : dIco (N + 1) M (fun n => E.π j n * crraUtility σ (ca n)
          - ((1 - t) ^ (1 - σ) - 1) / (σ - 1) * (E.π j n * w (ca n)))
        ≤ dIco (N + 1) M (fun n => E.π j n * crraUtility σ (ct E r (fun _ => y) q j (P t, R t) n)) :=
      dIco_mono_on fun n hn _ => by
        have h6 : w (ct E r (fun _ => y) q j (P t, R t) n) ≤ (1 - t) ^ (1 - σ) * w (ca n) := by
          simp only [hw]
          rw [← Real.mul_rpow h1t.le (hpos n).le]
          exact Real.rpow_le_rpow_of_nonpos (mul_pos h1t (hpos n)) (hlate n (by omega)) (by linarith)
        rw [crra_w σ, crra_w σ]
        have h7 := div_le_div_of_nonneg_right h6 hs1.le
        have h8 := mul_le_mul_of_nonneg_left h7 (hπ n).le
        have h9 : ((1 - t) ^ (1 - σ) - 1) / (σ - 1) * (E.π j n * w (ca n))
          = E.π j n * ((1 - t) ^ (1 - σ) * w (ca n) / (σ - 1)) - E.π j n * (w (ca n) / (σ - 1)) := by ring
        rw [h9]
        simp only [hw] at h8 ⊢
        linarith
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
        rw [zero_mul, add_zero]; exact CompleteLoopTreeRange.crra_deriv hσ.ne' (hpos n)) g1).const_mul (E.π j n)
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
  have hsuc : ∀ f : IHist S → ℝ, dsum (N + 1) f = dsum N f + dat N f := fun f => by
    rw [dsum_eq, sum_range_succ]; rfl
  have h3 : 0 ≤ dat N (fun n => mu n * X n) := by
    unfold dat
    refine sum_nonneg fun h _ => mul_nonneg (hmu0 _).le ?_
    have g1 := mul_nonneg (hr0 ⟨N, h⟩) (hain0 hLb ⟨N, h⟩)
    have g2 := hpay ⟨N, h⟩
    have g3 : -bef (itree S) (fun _ : I => D) j ⟨N, h⟩ ≤ bef (itree S) (fun _ : I => e) j ⟨N, h⟩ := by
      unfold bef
      rcases (itree S).par ⟨N, h⟩ with _ | m
      · simp
      · exact (hLe m).1
    simp only [hX, lt_irrefl, ↓reduceIte]
    linarith
  have h4 : ∀ n : IHist S, n.1 < N → E.π j n * crraUtility σ (ct E r (fun _ => y') q j (b, e) n)
      ≤ E.π j n * crraUtility σ (ca n) + (mu n * (X n - ca n) + mu n * (y' n - y n)) := fun n hn => by
    have g1 := (crra_supergradient_general (one_pos.trans hσ) hσ.ne' (hpos n)).2 _ (hc n)
    have g2 := mul_le_mul_of_nonneg_left g1 (hπ n).le
    refine g2.trans (le_of_eq ?_)
    simp only [hmu, hX, hn, ↓reduceIte, hca, ct_eq, htr]
    ring
  have h5 : dsum N (fun n => E.π j n * crraUtility σ (ct E r (fun _ => y') q j (b, e) n))
      ≤ dsum N (fun n => E.π j n * crraUtility σ (ca n) + (mu n * (X n - ca n) + mu n * (y' n - y n))) :=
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
  rw [hadd, hadd] at h5
  rw [h6] at h1
  rw [hT, hsuc] at h1
  linarith

end Catch

end CompleteLoopFixedCatch

#print axioms CompleteLoopFixedCatch.crra_w
#print axioms CompleteLoopFixedCatch.best_w
#print axioms CompleteLoopFixedCatch.meal_low
#print axioms CompleteLoopFixedCatch.bef_emb
#print axioms CompleteLoopFixedCatch.ct_emb
#print axioms CompleteLoopFixedCatch.bef_tend
#print axioms CompleteLoopFixedCatch.ct_cut
#print axioms CompleteLoopFixedCatch.cX_tend
#print axioms CompleteLoopFixedCatch.utility_sum
#print axioms CompleteLoopFixedCatch.catch_loans
#print axioms CompleteLoopFixedCatch.rival_bound
