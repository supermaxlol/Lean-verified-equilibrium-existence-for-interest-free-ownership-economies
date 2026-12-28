/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreMargins

/-!
# Late meals are worth little, for all curvatures near one at once

What `CoreAnyCurvature` needs from one household, at given returns and incomes. Nothing here mentions votes or capital.

## PROVED

- `uAny`, `uAny_support`: one utility for every curvature, `log` at one. A unit eaten is worth `c ^ (-σ)`, also at one.
- `small_move`: at a best plan with curvature above one, a small move towards any rival plan before date `N` gains at most what the best plan's meals from date `N` on are worth.
- `late_small`: what is eaten from date `N` on is worth at most `τ N`, and `τ N` goes to zero. One `τ` serves every curvature above one and up to a given one, all returns and
  incomes in the bounds, and all best plans.
- `owner_tail`: the step for somebody with no pay. What they eat from a date on is worth at most a fixed multiple of what they eat at that date.
- `meal_floor`: a floor under each meal that doesn't depend on the curvature.
- `best_limit`: best plans at curvatures that go to `σ` from above one lead to a best plan at `σ`, also when `σ` is one.

## Limits

- Curvature below one is not covered: `small_move` uses that a smaller meal has a larger weight `c ^ (1 - σ)`.
- Somebody has pay at every node, or no pay at any node (`PaidOr`).
- `τ` has no size given.
-/

namespace CoreLateMeals

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich crraE dat dat_succ dat_mono dat_mul)
open CoreMargins (Best wt mv wt_catch deriv_nonneg_right)

/-! ## One utility for every curvature -/

/-- **The worth of a meal at any curvature**: `log` at curvature one, and the core's utility at every other. -/
noncomputable def uAny (σ c : ℝ) : ℝ := if σ = 1 then Real.log c else crraUtility σ c

/-- A unit eaten is worth `c ^ (-σ)`, also at curvature one. -/
theorem uAny_support {σ c x : ℝ} (hσ : 0 < σ) (hc : 0 < c) (hx : 0 < x) : uAny σ x ≤ uAny σ c + c ^ (-σ) * (x - c) := by
  unfold uAny
  by_cases h : σ = 1
  · rw [ite_eq_left h, ite_eq_left h, h, Real.rpow_neg_one]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx hc)
    rw [Real.log_div hx.ne' hc.ne'] at h1
    have h2 : c⁻¹ * (x - c) = x / c - 1 := by field_simp
    linarith
  · rw [ite_eq_right h, ite_eq_right h]
    exact (crra_supergradient_general hσ h hc).2 x hx

/-- Zero where nothing is eaten, a value no plan with positive meals meets. -/
noncomputable def uE (σ c : ℝ) : ℝ := if 0 < c then uAny σ c else 0

theorem uE_eq {σ c : ℝ} (hc : 0 < c) : uE σ c = uAny σ c := ite_eq_left hc

theorem uE_crra {σ : ℝ} (h : σ ≠ 1) : uE σ = crraE σ := by
  funext c; unfold uE crraE uAny; rw [ite_eq_right h]

/-! ## A small move towards another plan -/

section House

variable {S I : Type*} [Fintype S] {E : TreeEcon (IHist S) I} {σ : ℝ} {r : IHist S → ℝ} {y : I → IHist S → ℝ} {j : I} {a : IHist S → ℝ}

/-- Follow `b` before date `N` and carry nothing from then on. -/
def stopAt (N : ℕ) (b : IHist S → ℝ) (n : IHist S) : ℝ := if n.1 < N then b n else 0

omit [Fintype S] in
theorem ain_eq (htr : E.tr = itree S) (b : IHist S → ℝ) (n : IHist S) :
    ain E j b n = match ipar n with | none => E.F0 j | some m => b m := by
  have e : (itree S).par n = ipar n := rfl
  unfold ain; rw [htr, e]
  cases ipar n <;> rfl

omit [Fintype S] in
theorem ain_stop (htr : E.tr = itree S) {N : ℕ} {b : IHist S → ℝ} {n : IHist S} (h : n.1 ≤ N) :
    ain E j (stopAt N b) n = ain E j b n := by
  rw [ain_eq htr, ain_eq htr]
  rcases hp : ipar n with _ | m
  · rfl
  · have : n.1 = m.1 + 1 := (itree S).rank_par n m hp
    exact ite_eq_left (by omega)

omit [Fintype S] in
theorem ain_nonneg (htr : E.tr = itree S) (hF : 0 ≤ E.F0 j) {b : IHist S → ℝ} (hb : ∀ n, 0 ≤ b n) (n : IHist S) : 0 ≤ ain E j b n := by
  rw [ain_eq htr]
  rcases ipar n with _ | m
  · exact hF
  · exact hb m

omit [Fintype S] in
theorem stop_limits (htr : E.tr = itree S) (hF : 0 ≤ E.F0 j) (hd : 0 ≤ 1 - E.dep) {b : IHist S → ℝ} (hb : Limits E j b) (N : ℕ) :
    Limits E j (stopAt N b) := fun n => by
  have h0 : ∀ m, 0 ≤ stopAt N b m := fun m => by
    unfold stopAt; split_ifs
    · exact (hb m).1
    · exact le_rfl
  refine ⟨h0 n, fun hk => ?_⟩
  by_cases h : n.1 < N
  · rw [ain_stop htr h.le]
    exact (show stopAt N b n = b n from ite_eq_left h).trans_le ((hb n).2 hk)
  · rw [show stopAt N b n = 0 from ite_eq_right h]
    exact mul_nonneg hd (ain_nonneg htr hF h0 n)

omit [Fintype S] in
theorem stop_eats (htr : E.tr = itree S) {N : ℕ} {b : IHist S → ℝ} {n : IHist S} (h : n.1 < N) :
    cN E r y j (stopAt N b) n = cN E r y j b n := by
  unfold cN; rw [ain_stop htr h.le, show stopAt N b n = b n from ite_eq_left h]

omit [Fintype S] in
/-- The mix of two plans. -/
theorem mix_limits (htr : E.tr = itree S) {b : IHist S → ℝ} (ha : Limits E j a) (hb : Limits E j b) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Limits E j (fun n => (1 - ε) * a n + ε * b n) ∧
      ∀ n, cN E r y j (fun n => (1 - ε) * a n + ε * b n) n = (1 - ε) * cN E r y j a n + ε * cN E r y j b n := by
  have e : ∀ n, ain E j (fun n => (1 - ε) * a n + ε * b n) n = (1 - ε) * ain E j a n + ε * ain E j b n := fun n => by
    rw [ain_eq htr, ain_eq htr, ain_eq htr]
    rcases ipar n with _ | m
    · show _ = _; ring
    · rfl
  have h2 := sub_nonneg.2 h1
  refine ⟨fun n => ⟨add_nonneg (mul_nonneg h2 (ha n).1) (mul_nonneg h0 (hb n).1), fun hk => ?_⟩, fun n => ?_⟩
  · rw [e]
    have := add_le_add (mul_le_mul_of_nonneg_left ((ha n).2 hk) h2) (mul_le_mul_of_nonneg_left ((hb n).2 hk) h0)
    refine this.trans (le_of_eq ?_); ring
  · unfold cN; rw [e]; ring

/-- **A small move towards another plan (PROVED).** Follow any rival plan before date `N` and carry nothing after. At a best plan
the first gain from moving that way, valued at marginal utility, is at most the worth `τ` of what the best plan eats from
date `N` on. Nothing is asked of what the rival does later. -/
theorem small_move (hu : E.u j = crraE σ) (hσ : 1 < σ) (hπ : ∀ n, 0 < E.π j n) (htr : E.tr = itree S) (hF : 0 ≤ E.F0 j)
    (hd : 0 ≤ 1 - E.dep) (hr : ∀ n, 0 ≤ r n) (hy : ∀ n, 0 ≤ y j n) (h : Best E r y j a) {N : ℕ} {τ : ℝ}
    (hτ : ∀ M, N ≤ M → dIco N M (wt E σ r y j a) ≤ τ) {b : IHist S → ℝ} (hb : Limits E j b) :
    dsum N (fun n => mv E σ r y j a n * (cN E r y j b n - cN E r y j a n)) ≤ τ := by
  set c := cN E r y j a
  set d : IHist S → ℝ := fun n => cN E r y j b n - c n with hdd
  have hs := stop_limits htr hF hd hb N
  have hs0 : ∀ n : IHist S, N ≤ n.1 → 0 ≤ cN E r y j (stopAt N b) n := fun n hn => by
    unfold cN
    rw [show stopAt N b n = 0 from ite_eq_right (not_lt.2 hn), sub_zero]
    exact add_nonneg (mul_nonneg (hr n) (ain_nonneg htr hF (fun m => (hs m).1) n)) (hy n)
  set g : ℝ → ℝ := fun ε => dsum N (fun n => E.π j n * (c n + ε * d n) ^ (1 - σ)) + (1 - ε) ^ (1 - σ) * τ with hg
  have hD : HasDerivAt g ((1 - σ) * dsum N (fun n => mv E σ r y j a n * d n) + (σ - 1) * τ) 0 := by
    have e1 : ∀ n, HasDerivAt (fun ε : ℝ => E.π j n * (c n + ε * d n) ^ (1 - σ)) ((1 - σ) * (mv E σ r y j a n * d n)) 0 := fun n => by
      have f1 : HasDerivAt (fun ε : ℝ => c n + ε * d n) (d n) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d n)).const_add (c n)
      have f2 := (f1.rpow_const (p := 1 - σ) (Or.inl (by simpa using (h.pos n).ne'))).const_mul (E.π j n)
      simp only [zero_mul, add_zero, show 1 - σ - 1 = -σ by ring] at f2
      convert f2 using 1; unfold mv; ring
    have e2 : HasDerivAt (fun ε : ℝ => (1 - ε) ^ (1 - σ) * τ) ((σ - 1) * τ) 0 := by
      have f1 : HasDerivAt (fun ε : ℝ => 1 - ε) (-1) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
      have f2 := (f1.rpow_const (p := 1 - σ) (Or.inl (by norm_num))).mul_const τ
      simp only [sub_zero, Real.one_rpow, mul_one] at f2
      convert f2 using 1; ring
    have e3 : HasDerivAt (fun ε : ℝ => dsum N (fun n => E.π j n * (c n + ε * d n) ^ (1 - σ)))
        (dsum N fun n => (1 - σ) * (mv E σ r y j a n * d n)) 0 := by
      unfold dsum
      exact HasDerivAt.fun_sum fun t _ => HasDerivAt.fun_sum fun v _ => e1 _
    rw [dsum_cmul] at e3
    exact e3.add e2
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ range N, ∀ v : Fin t → S, 0 < c ⟨t, v⟩ + ε * d ⟨t, v⟩ := by
    refine (eventually_all_finset _).2 fun t _ => eventually_all.2 fun v => ?_
    have e : Continuous fun ε : ℝ => c ⟨t, v⟩ + ε * d ⟨t, v⟩ := by fun_prop
    exact ((e.tendsto 0).eventually_const_lt (by simpa using h.pos _)).filter_mono nhdsWithin_le_nhds
  have hnn := deriv_nonneg_right hD (by
    filter_upwards [hp, Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε h1 ⟨h2, h3⟩
    have h3' : 0 < 1 - ε := sub_pos.2 h3
    obtain ⟨q1, q2⟩ := mix_limits (r := r) (y := y) htr h.limits hs h2.le h3.le
    have q3 : ∀ n : IHist S, n.1 < N → cN E r y j (fun n => (1 - ε) * a n + ε * stopAt N b n) n = c n + ε * d n := fun n hn => by
      rw [q2, stop_eats htr hn]; simp only [hdd]; ring
    have q4 : ∀ n : IHist S, N ≤ n.1 → (1 - ε) * c n ≤ cN E r y j (fun n => (1 - ε) * a n + ε * stopAt N b n) n := fun n hn => by
      rw [q2]; linarith [mul_nonneg h2.le (hs0 n hn)]
    have q5 : ∀ n, 0 < cN E r y j (fun n => (1 - ε) * a n + ε * stopAt N b n) n := fun n => by
      rcases lt_or_ge n.1 N with hn | hn
      · rw [q3 n hn]; exact h1 n.1 (mem_range.2 hn) n.2
      · exact (mul_pos h3' (h.pos n)).trans_le (q4 n hn)
    simp only [hg, zero_mul, add_zero, sub_zero, Real.one_rpow, one_mul]
    set q := (1 - ε) ^ (1 - σ) with hq
    have hq1 : 0 ≤ q - 1 := sub_nonneg.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h3' (by linarith) (by linarith))
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨M, k1, k2⟩ := ((wt_catch hu hσ h q1 q5 hη).and (eventually_ge_atTop N)).exists
    rw [dsum_split k2, dsum_split k2] at k1
    have k3 : dsum N (wt E σ r y j fun n => (1 - ε) * a n + ε * stopAt N b n) = dsum N (fun n => E.π j n * (c n + ε * d n) ^ (1 - σ)) :=
      dsum_congr fun n hn => by unfold wt; rw [q3 n hn]
    have k4 : dIco N M (wt E σ r y j fun n => (1 - ε) * a n + ε * stopAt N b n) ≤ q * dIco N M (wt E σ r y j a) := by
      rw [← dIco_cmul]
      refine dIco_mono_on fun n hn _ => ?_
      have := Real.rpow_le_rpow_of_nonpos (mul_pos h3' (h.pos n)) (q4 n hn) (by linarith : 1 - σ ≤ 0)
      rw [Real.mul_rpow h3'.le (h.pos n).le] at this
      unfold wt
      linarith [mul_le_mul_of_nonneg_left this (hπ n).le]
    have k5 := mul_le_mul_of_nonneg_left (hτ M k2) hq1
    show dsum N (wt E σ r y j a) + τ ≤ _
    linarith)
  have hs1 : 0 < σ - 1 := by linarith
  have : 0 ≤ (σ - 1) * (τ - dsum N (fun n => mv E σ r y j a n * d n)) := by linarith
  linarith [nonneg_of_mul_nonneg_right this hs1]

/-! ## What is eaten late is worth little, for all curvatures near one at once -/

/-- If a rival that follows the best plan before date `N` has weights of at most `τ` after it, so has the best plan. -/
theorem tail_rival (hu : E.u j = crraE σ) (hσ : 1 < σ) (hπ : ∀ n, 0 < E.π j n) (h : Best E r y j a) {p : IHist S → ℝ}
    (hp : Limits E j p) (hpp : ∀ n, 0 < cN E r y j p n) {N : ℕ} (he : ∀ n : IHist S, n.1 < N → cN E r y j p n = cN E r y j a n) {τ : ℝ}
    (hτ : ∀ M, N ≤ M → dIco N M (wt E σ r y j p) ≤ τ) : ∀ M, N ≤ M → dIco N M (wt E σ r y j a) ≤ τ := fun M hM => by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨M', k1, k2⟩ := ((wt_catch hu hσ h hp hpp hη).and (eventually_ge_atTop M)).exists
  have h0 : ∀ n, 0 ≤ wt E σ r y j a n := fun n => mul_nonneg (hπ n).le (Real.rpow_nonneg (h.pos n).le _)
  have k3 := dsum_mono h0 k2
  simp only at k3
  have k4 := hτ M' (hM.trans k2)
  rw [dsum_split (hM.trans k2) (wt E σ r y j p)] at k1
  rw [dsum_split hM] at k3
  have k5 : dsum N (wt E σ r y j p) = dsum N (wt E σ r y j a) := dsum_congr fun n hn => by unfold wt; rw [he n hn]
  linarith

/-- Keep the part `θ` of all claims from date `N` on. -/
def keepF (E : TreeEcon (IHist S) I) (j : I) (a : IHist S → ℝ) (θ : ℝ) (N : ℕ) : (t : ℕ) → (Fin t → S) → ℝ
  | 0, v => if 0 < N then a ⟨0, v⟩ else θ * E.F0 j
  | t + 1, v => if t + 1 < N then a ⟨t + 1, v⟩ else θ * keepF E j a θ N t fun i => v (Fin.castLE (Nat.le_succ t) i)

/-- The plan that keeps the part `θ`. -/
def keep (E : TreeEcon (IHist S) I) (j : I) (a : IHist S → ℝ) (θ : ℝ) (N : ℕ) (n : IHist S) : ℝ := keepF E j a θ N n.1 n.2

omit [Fintype S] in
theorem keep_eq (htr : E.tr = itree S) (θ : ℝ) (N : ℕ) (n : IHist S) :
    keep E j a θ N n = if n.1 < N then a n else θ * ain E j (keep E j a θ N) n := by
  rw [ain_eq htr]
  obtain ⟨t, v⟩ := n
  cases t with
  | zero => rfl
  | succ t => rfl

omit [Fintype S] in
theorem ain_keep (htr : E.tr = itree S) {θ : ℝ} {N : ℕ} {n : IHist S} (h : n.1 ≤ N) : ain E j (keep E j a θ N) n = ain E j a n := by
  rw [ain_eq htr, ain_eq htr]
  rcases hp : ipar n with _ | m
  · rfl
  · have : n.1 = m.1 + 1 := (itree S).rank_par n m hp
    show keep E j a θ N m = a m
    rw [keep_eq htr]; exact ite_eq_left (by omega)

/-- What the powers with curvature up to `s` are at most. -/
noncomputable def topPow (s x : ℝ) : ℝ := max 1 (x ^ (1 - s))

theorem pow_le_top {s σ x : ℝ} (hx : 0 < x) (h1 : 1 ≤ σ) (h2 : σ ≤ s) : x ^ (1 - σ) ≤ topPow s x := by
  rcases le_total 1 x with h | h
  · exact (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hx h (by linarith)).trans (le_max_right _ _)

/-- **Somebody with no income from work (PROVED).** From any date on, what it eats is worth at most a fixed multiple of what it eats at that date. -/
theorem owner_tail (hu : E.u j = crraE σ) (hσ : 1 < σ) (hπ : ∀ n, 0 < E.π j n) (htr : E.tr = itree S)
    {β : ℝ} (hch : ∀ n, ∑ s, E.π j (ich n s) = β * E.π j n) (hF : 0 < E.F0 j) {θ Rb : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1 - E.dep)
    (hr : ∀ n, 1 - E.dep ≤ r n ∧ r n ≤ Rb) (hy : ∀ n, y j n = 0) (hρ : β * θ ^ (1 - σ) < 1) (h : Best E r y j a) (N : ℕ) :
    ∀ M, N ≤ M → dIco N M (wt E σ r y j a) ≤ (1 - E.dep - θ) ^ (1 - σ) / (1 - β * θ ^ (1 - σ)) * dat N fun n => E.π j n * ain E j a n ^ (1 - σ) := by
  set p := keep E j a θ N with hpd
  have hd : 0 < 1 - E.dep := hθ.trans hθ1
  have hain : ∀ n, 0 < ain E j a n := fun n => by
    have h1 := h.pos n
    unfold cN at h1
    rw [hy, add_zero] at h1
    exact pos_of_mul_pos_right (h1.trans_le (sub_le_self _ (h.limits n).1)) (hd.le.trans (hr n).1)
  have hpar : ∀ n m : IHist S, ipar n = some m → n.1 = m.1 + 1 := fun n m hp => (itree S).rank_par n m hp
  have hp0 : ∀ (t : ℕ) (n : IHist S), n.1 = t → 0 < ain E j p n := fun t => by
    induction t with
    | zero => intro n hn; rw [hpd, ain_keep htr (by omega)]; exact hain n
    | succ t ih =>
      intro n hn
      by_cases hN : n.1 ≤ N
      · rw [hpd, ain_keep htr hN]; exact hain n
      · rw [ain_eq htr]
        rcases hp : ipar n with _ | m
        · exact hF
        · have e := hpar n m hp
          show 0 < p m
          rw [hpd, keep_eq htr, ite_eq_right (by omega)]
          exact mul_pos hθ (ih m (by omega))
  have hp1 := fun n => hp0 n.1 n rfl
  have hc1 : ∀ n : IHist S, n.1 < N → cN E r y j p n = cN E r y j a n := fun n hn => by
    unfold cN; rw [hpd, ain_keep htr hn.le, keep_eq htr, ite_eq_left hn]
  have hc2 : ∀ n : IHist S, N ≤ n.1 → (1 - E.dep - θ) * ain E j p n ≤ cN E r y j p n := fun n hn => by
    have e : p n = θ * ain E j p n := by rw [hpd, keep_eq htr, ite_eq_right (not_lt.2 hn)]
    unfold cN
    rw [e, hy]
    linarith [mul_le_mul_of_nonneg_right (hr n).1 (hp1 n).le]
  have hs : 0 < 1 - E.dep - θ := by linarith
  have hpp : ∀ n, 0 < cN E r y j p n := fun n => by
    rcases lt_or_ge n.1 N with hn | hn
    · rw [hc1 n hn]; exact h.pos n
    · exact (mul_pos hs (hp1 n)).trans_le (hc2 n hn)
  have hpl : Limits E j p := fun n => by
    rcases lt_or_ge n.1 N with hn | hn
    · have e : p n = a n := by rw [hpd, keep_eq htr, ite_eq_left hn]
      rw [e, hpd, ain_keep htr hn.le]; exact h.limits n
    · have e : p n = θ * ain E j p n := by rw [hpd, keep_eq htr, ite_eq_right (not_lt.2 hn)]
      rw [e]
      exact ⟨mul_nonneg hθ.le (hp1 n).le, fun _ => mul_le_mul_of_nonneg_right hθ1.le (hp1 n).le⟩
  refine tail_rival hu hσ hπ h hpl hpp hc1 fun M hM => ?_
  set f : IHist S → ℝ := fun n => E.π j n * ain E j p n ^ (1 - σ) with hf
  set ρ := β * θ ^ (1 - σ) with hρd
  have hf0 : ∀ n, 0 ≤ f n := fun n => mul_nonneg (hπ n).le (Real.rpow_nonneg (hp1 n).le _)
  have hstep : ∀ t, N ≤ t → dat (t + 1) f = ρ * dat t f := fun t ht => by
    rw [dat_succ, ← dat_mul]
    refine le_antisymm (dat_mono fun n hn => le_of_eq ?_) (dat_mono fun n hn => le_of_eq (Eq.symm ?_)) <;>
    · have e : ∀ s, ain E j p (ich n s) = θ * ain E j p n := fun s => by
        rw [ain_eq htr, ipar_ich]
        show p n = _
        rw [hpd, keep_eq htr, ite_eq_right (by omega)]
      simp only [hf, e]
      rw [← sum_mul, hch, Real.mul_rpow hθ.le (hp1 n).le]; ring
  have hsum : ∀ M, N ≤ M → (1 - ρ) * dIco N M f + dat M f = dat N f := fun M hM => by
    induction M, hM using Nat.le_induction with
    | base => simp [dIco]
    | succ M hM ih =>
      have e : dIco N (M + 1) f = dIco N M f + dat M f := by unfold dIco; rw [sum_Ico_succ_top hM]; rfl
      rw [e, hstep M hM]; linarith
  have hdat : ∀ t, 0 ≤ dat t f := fun t => sum_nonneg fun _ _ => hf0 _
  have e0 : dat N f = dat N fun n => E.π j n * ain E j a n ^ (1 - σ) :=
    le_antisymm (dat_mono fun n hn => by simp only [hf]; rw [hpd, ain_keep htr hn.le])
      (dat_mono fun n hn => by simp only [hf]; rw [hpd, ain_keep htr hn.le])
  rw [← e0]
  have k1 : dIco N M (wt E σ r y j p) ≤ (1 - E.dep - θ) ^ (1 - σ) * dIco N M f := by
    rw [← dIco_cmul]
    refine dIco_mono_on fun n hn _ => ?_
    have := Real.rpow_le_rpow_of_nonpos (mul_pos hs (hp1 n)) (hc2 n hn) (by linarith : 1 - σ ≤ 0)
    rw [Real.mul_rpow hs.le (hp1 n).le] at this
    simp only [hf]; unfold wt
    linarith [mul_le_mul_of_nonneg_left this (hπ n).le]
  have k2 : dIco N M f ≤ dat N f / (1 - ρ) := by
    rw [le_div_iff₀ (by linarith)]; linarith [hsum M hM, hdat M]
  refine k1.trans ((mul_le_mul_of_nonneg_left k2 (Real.rpow_nonneg hs.le _)).trans (le_of_eq ?_))
  ring

/-- The household has pay of at least `w` at every node, or no pay at all and some first claims, and then it is impatient enough. -/
def PaidOr (F0 dep β s w : ℝ) (yj : IHist S → ℝ) : Prop :=
  (∀ n, w ≤ yj n) ∨ (∀ n, yj n = 0) ∧ 0 < F0 ∧ β * (1 - dep) ^ (1 - s) < 1

/-- **What is eaten late is worth little (PROVED)**, by one bound `τ` for all curvatures above one and up to `s`, all prices in the
bounds, and all best plans. -/
theorem late_small (hπ : ∀ n, 0 < E.π j n) (htr : E.tr = itree S) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hch : ∀ n, ∑ s, E.π j (ich n s) = β * E.π j n) (h0 : dat 0 (E.π j) ≤ 1) (hF : 0 ≤ E.F0 j) (hd : 0 < 1 - E.dep) (hd1 : 1 - E.dep ≤ 1)
    {s Rb w : ℝ} (hRb : 0 < Rb) (hw : 0 < w) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ ∀ (σ : ℝ) (u : I → ℝ → ℝ) (r : IHist S → ℝ) (y : I → IHist S → ℝ) (a : IHist S → ℝ),
      1 < σ → σ ≤ s → u j = crraE σ → (∀ n, 1 - E.dep ≤ r n ∧ r n ≤ Rb) → PaidOr (E.F0 j) E.dep β s w (y j) →
      Best { E with u := u } r y j a → ∀ N M, N ≤ M → dIco N M (wt E σ r y j a) ≤ τ N := by
  have hπt : ∀ t, dat t (E.π j) ≤ β ^ t := fun t => by
    induction t with
    | zero => simpa using h0
    | succ t ih =>
      rw [dat_succ]
      simp only [hch]
      rw [dat_mul, pow_succ]
      linarith [mul_le_mul_of_nonneg_left ih hβ.le]
  have hgeo : ∀ N M, N ≤ M → dIco N M (E.π j) ≤ β ^ N / (1 - β) := fun N M hM => by
    have h1 : 0 < 1 - β := by linarith
    suffices h2 : (1 - β) * dIco N M (E.π j) + β ^ M ≤ β ^ N by
      rw [le_div_iff₀ h1]; linarith [pow_pos hβ M]
    induction M, hM using Nat.le_induction with
    | base => simp [dIco]
    | succ M hM ih =>
      have e : dIco N (M + 1) (E.π j) = dIco N M (E.π j) + dat M (E.π j) := by unfold dIco; rw [sum_Ico_succ_top hM]; rfl
      rw [e, pow_succ]
      linarith [mul_le_mul_of_nonneg_left (hπt M) h1.le]
  -- pay
  have hpaid : ∀ (σ : ℝ) (u : I → ℝ → ℝ) (r : IHist S → ℝ) (y : I → IHist S → ℝ) (a : IHist S → ℝ), 1 < σ → σ ≤ s → u j = crraE σ →
      (∀ n, 1 - E.dep ≤ r n ∧ r n ≤ Rb) → (∀ n, w ≤ y j n) → Best { E with u := u } r y j a → ∀ N M, N ≤ M →
        dIco N M (wt E σ r y j a) ≤ topPow s w * (β ^ N / (1 - β)) := fun σ u r y a h1 h2 hu hr hy h N => by
    have hs := stop_limits (E := { E with u := u }) htr hF hd.le h.limits N
    have hl : ∀ n : IHist S, N ≤ n.1 → w ≤ cN E r y j (stopAt N a) n := fun n hn => by
      unfold cN
      rw [show stopAt N a n = 0 from ite_eq_right (not_lt.2 hn), sub_zero]
      linarith [hy n, mul_nonneg (hd.le.trans (hr n).1) (ain_nonneg (E := E) (j := j) htr hF (fun m => (hs m).1) n)]
    refine tail_rival (E := { E with u := u }) hu h1 hπ h hs (fun n => ?_) (fun n hn => stop_eats (E := { E with u := u }) htr hn) fun M hM => ?_
    · rcases lt_or_ge n.1 N with hn | hn
      · rw [stop_eats (E := { E with u := u }) htr hn]; exact h.pos n
      · exact hw.trans_le (hl n hn)
    · refine (dIco_mono_on (g := fun n => topPow s w * E.π j n) fun n hn _ => ?_).trans ?_
      · have k1 := (Real.rpow_le_rpow_of_nonpos hw (hl n hn) (by linarith : 1 - σ ≤ 0)).trans (pow_le_top hw h1.le h2)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left k1 (hπ n).le
      · rw [dIco_cmul]
        exact mul_le_mul_of_nonneg_left (hgeo N M hM) (zero_le_one.trans (le_max_left _ _))
  have ht1 : Tendsto (fun N : ℕ => topPow s w * (β ^ N / (1 - β))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).div_const (1 - β)).const_mul (topPow s w)
  have ht1p : ∀ N : ℕ, 0 ≤ topPow s w * (β ^ N / (1 - β)) := fun N =>
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (div_nonneg (pow_pos hβ N).le (by linarith))
  by_cases hown : 0 < E.F0 j ∧ β * (1 - E.dep) ^ (1 - s) < 1
  swap
  · refine ⟨_, ht1, fun σ u r y a h1 h2 hu hr hy h => ?_⟩
    rcases hy with hy | ⟨-, hy⟩
    · exact hpaid σ u r y a h1 h2 hu hr hy h
    · exact absurd hy hown
  obtain ⟨hF0, hc⟩ := hown
  obtain ⟨θ, hθ, hθ1, hθc⟩ : ∃ θ, 0 < θ ∧ θ < 1 - E.dep ∧ β * θ ^ (1 - s) < 1 := by
    have h1 : Tendsto (fun q : ℝ => β * q ^ (1 - s)) (𝓝[<] (1 - E.dep)) (𝓝 (β * (1 - E.dep) ^ (1 - s))) :=
      ((Real.continuousAt_rpow_const _ _ (Or.inl hd.ne')).tendsto.mono_left nhdsWithin_le_nhds).const_mul _
    have h2 : ∀ᶠ q in 𝓝[<] (1 - E.dep), 0 < q := (eventually_gt_nhds hd).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ q in 𝓝[<] (1 - E.dep), q < 1 - E.dep := self_mem_nhdsWithin
    exact (h2.and (h3.and (h1.eventually_lt_const hc))).exists
  have hs0 : 0 < 1 - E.dep - θ := by linarith
  set ρ := β * θ ^ (1 - s)
  set A := topPow s (1 - E.dep - θ) / (1 - ρ)
  have h1ρ : 0 < 1 - ρ := by linarith
  have hρ0 : 0 < ρ := mul_pos hβ (Real.rpow_pos_of_pos hθ _)
  have hT1 : ∀ x, 1 ≤ topPow s x := fun x => le_max_left _ _
  have hA1 : 1 ≤ A := (one_le_div h1ρ).2 (by linarith [hT1 (1 - E.dep - θ)])
  set G := A * topPow s (1 / Rb)
  have hG1 : 1 ≤ G := one_le_mul_of_one_le_of_one_le hA1 (hT1 _)
  have hG0 : 0 < G := by linarith
  set g := 1 - 1 / G
  have hg0 : 0 ≤ g := sub_nonneg.2 ((div_le_one hG0).2 hG1)
  have hg1 : g < 1 := by linarith [one_div_pos.2 hG0]
  set K := A * topPow s (E.F0 j)
  have hK0 : 0 ≤ K := mul_nonneg (by linarith) (zero_le_one.trans (hT1 _))
  refine ⟨fun N => topPow s w * (β ^ N / (1 - β)) + K * g ^ N, ?_, fun σ u r y a h1 h2 hu hr hy h => ?_⟩
  · simpa using ht1.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hg0 hg1).const_mul K)
  rcases hy with hy | ⟨hy, -⟩
  · exact fun N M hM => (hpaid σ u r y a h1 h2 hu hr hy h N M hM).trans (le_add_of_nonneg_right (mul_nonneg hK0 (pow_nonneg hg0 N)))
  suffices hmain : ∀ N M, N ≤ M → dIco N M (wt E σ r y j a) ≤ K * g ^ N from
    fun N M hM => (hmain N M hM).trans (le_add_of_nonneg_left (ht1p N))
  have hρσ : β * θ ^ (1 - σ) ≤ ρ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hθ (by linarith) (by linarith)) hβ.le
  have hApos : ∀ x, 0 ≤ x → (1 - E.dep - θ) ^ (1 - σ) / (1 - β * θ ^ (1 - σ)) * x ≤ A * x := fun x hx =>
    mul_le_mul_of_nonneg_right (div_le_div₀ (zero_le_one.trans (hT1 _)) (pow_le_top hs0 h1.le h2) h1ρ (by linarith)) hx
  have hcp : ∀ n, 0 < cN E r y j a n := h.pos
  have hain : ∀ n, 1 / Rb * cN E r y j a n ≤ ain E j a n ∧ 0 < ain E j a n := fun n => by
    have k0 : 0 ≤ ain E j a n := ain_nonneg htr hF (fun m => (h.limits m).1) n
    have k1 : cN E r y j a n ≤ Rb * ain E j a n := by
      unfold cN; rw [hy, add_zero]
      exact (sub_le_self _ (h.limits n).1).trans (mul_le_mul_of_nonneg_right (hr n).2 k0)
    refine ⟨by rw [one_div, inv_mul_le_iff₀ hRb]; exact k1, pos_of_mul_pos_right ((h.pos n).trans_le k1) hRb.le⟩
  have hot := fun N M hM => owner_tail (E := { E with u := u }) hu h1 hπ htr hch hF0 hθ hθ1 hr hy (hρσ.trans_lt hθc) h N M hM
  have hdat : ∀ N M, N ≤ M → dIco N M (wt E σ r y j a) ≤ G * dat N (wt E σ r y j a) := fun N M hM => by
    have k1 : dat N (fun n => E.π j n * ain E j a n ^ (1 - σ)) ≤ topPow s (1 / Rb) * dat N (wt E σ r y j a) := by
      rw [← dat_mul]
      refine dat_mono fun n _ => ?_
      have k2 := Real.rpow_le_rpow_of_nonpos (mul_pos (one_div_pos.2 hRb) (hcp n)) (hain n).1 (by linarith : 1 - σ ≤ 0)
      rw [Real.mul_rpow (one_div_pos.2 hRb).le (hcp n).le] at k2
      have k3 := k2.trans (mul_le_mul_of_nonneg_right (pow_le_top (one_div_pos.2 hRb) h1.le h2) (Real.rpow_nonneg (hcp n).le _))
      refine (mul_le_mul_of_nonneg_left k3 (hπ n).le).trans (le_of_eq ?_)
      unfold wt; ring
    have k0 : 0 ≤ dat N (fun n => E.π j n * ain E j a n ^ (1 - σ)) :=
      sum_nonneg fun _ _ => mul_nonneg (hπ _).le (Real.rpow_nonneg (hain _).2.le _)
    refine ((hot N M hM).trans (hApos _ k0)).trans ((mul_le_mul_of_nonneg_left k1 (by linarith)).trans (le_of_eq ?_))
    simp only [G]; ring
  intro N
  induction N with
  | zero =>
    intro M hM
    have k0 : dat 0 (fun n => E.π j n * ain E j a n ^ (1 - σ)) ≤ topPow s (E.F0 j) := by
      have k1 : dat 0 (fun n => E.π j n * ain E j a n ^ (1 - σ)) ≤ topPow s (E.F0 j) * dat 0 (E.π j) := by
        rw [← dat_mul]
        refine dat_mono fun n hn => ?_
        have e : ain E j a n = E.F0 j := by
          rw [ain_eq htr]; unfold ipar; rw [ite_eq_left hn]
        rw [e, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_top hF0 h1.le h2) (hπ n).le
      exact k1.trans (mul_le_of_le_one_right (zero_le_one.trans (hT1 _)) h0)
    have k2 : 0 ≤ dat 0 (fun n => E.π j n * ain E j a n ^ (1 - σ)) :=
      sum_nonneg fun _ _ => mul_nonneg (hπ _).le (Real.rpow_nonneg (hain _).2.le _)
    rw [pow_zero, mul_one]
    exact ((hot 0 M hM).trans (hApos _ k2)).trans (mul_le_mul_of_nonneg_left k0 (by linarith))
  | succ N ih =>
    intro M hM
    have hN : N ≤ M := by omega
    have e : dIco N M (wt E σ r y j a) = dat N (wt E σ r y j a) + dIco (N + 1) M (wt E σ r y j a) := by
      unfold dIco; rw [sum_eq_sum_Ico_succ_bot (by omega)]; rfl
    have k1 := hdat N M hN
    have k2 := mul_le_mul_of_nonneg_left (ih M hN) hg0
    have k3 : dIco N M (wt E σ r y j a) / G ≤ dat N (wt E σ r y j a) := by rw [div_le_iff₀ hG0]; linarith
    have k4 : g * dIco N M (wt E σ r y j a) = dIco N M (wt E σ r y j a) - dIco N M (wt E σ r y j a) / G := by simp only [g]; ring
    rw [pow_succ]
    linarith

/-- **One floor under each meal (PROVED)**: the small move towards a plan that eats at least `low` bounds what one unit is worth. -/
theorem meal_floor (hσ : 1 ≤ σ) (hπ : ∀ n, 0 < E.π j n) (hc : ∀ n, 0 < cN E r y j a n) {pl low : IHist S → ℝ} {n : IHist S} {τ τ0 : ℝ}
    (hm : dsum (n.1 + 1) (fun n => mv E σ r y j a n * (cN E r y j pl n - cN E r y j a n)) ≤ τ)
    (h0 : dIco 0 (n.1 + 1) (wt E σ r y j a) ≤ τ0) (hl0 : ∀ n, 0 < low n) (hlow : ∀ n, low n ≤ cN E r y j pl n) :
    1 / max 1 ((τ + τ0) / (E.π j n * low n)) ≤ cN E r y j a n := by
  set N := n.1 + 1
  set B := max 1 ((τ + τ0) / (E.π j n * low n))
  have hB : 0 < B := one_pos.trans_le (le_max_left _ _)
  have hmv : ∀ m, 0 ≤ mv E σ r y j a m := fun m => mul_nonneg (hπ m).le (Real.rpow_nonneg (hc m).le _)
  have e1 : dsum N (fun n => mv E σ r y j a n * (cN E r y j pl n - cN E r y j a n))
      = dsum N (fun n => mv E σ r y j a n * cN E r y j pl n) - dsum N (wt E σ r y j a) := by
    rw [← dsum_sub]
    refine dsum_congr fun m _ => ?_
    have : cN E r y j a m ^ (1 - σ) = cN E r y j a m ^ (-σ) * cN E r y j a m := by
      rw [show 1 - σ = -σ + 1 by ring, Real.rpow_add_one (hc m).ne']
    unfold wt mv
    rw [this]; ring
  have k2 : dsum N (wt E σ r y j a) ≤ τ0 := by
    unfold dIco at h0; rw [← range_eq_Ico] at h0; exact h0
  have h1 : ∀ m, 0 ≤ mv E σ r y j a m * cN E r y j pl m := fun m => mul_nonneg (hmv m) ((hl0 m).le.trans (hlow m))
  have h2 : mv E σ r y j a n * cN E r y j pl n ≤ dsum N (fun m => mv E σ r y j a m * cN E r y j pl m) := by
    refine (single_le_sum (f := fun v : Fin n.1 → S => mv E σ r y j a ⟨n.1, v⟩ * cN E r y j pl ⟨n.1, v⟩)
      (fun v _ => h1 _) (mem_univ n.2)).trans ?_
    exact single_le_sum (f := fun t => ∑ v : Fin t → S, mv E σ r y j a ⟨t, v⟩ * cN E r y j pl ⟨t, v⟩)
      (fun t _ => sum_nonneg fun v _ => h1 _) (mem_range.2 (Nat.lt_succ_self n.1))
  have h3 := mul_le_mul_of_nonneg_left (hlow n) (hmv n)
  have k3 : mv E σ r y j a n * low n ≤ τ + τ0 := by linarith
  have k4 : cN E r y j a n ^ (-σ) ≤ B := by
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ (mul_pos (hπ n) (hl0 n))]
    unfold mv at k3
    linarith
  by_contra hlt
  have h5 : B < (cN E r y j a n)⁻¹ := by rw [lt_inv_comm₀ hB (hc n), ← one_div]; exact not_le.1 hlt
  have h6 : (cN E r y j a n)⁻¹ ≤ cN E r y j a n ^ (-σ) := by
    rw [Real.rpow_neg (hc n).le, ← Real.inv_rpow (hc n).le]
    exact Real.self_le_rpow_of_one_le ((le_max_left _ _).trans h5.le) hσ
  linarith

/-- **Best plans at curvatures that go to `σ` lead to a best plan at `σ` (PROVED)**, also when `σ` is one. The step for one small move is
carried to the limit at finitely many nodes, and the worth of late meals is bounded for all curvatures at once. Then
one unit more is worth `c ^ (-σ)`, so no rival is ahead, not even one whose claims grow without bound. -/
theorem best_limit (hπ : ∀ n, 0 < E.π j n) (htr : E.tr = itree S) (hF : 0 ≤ E.F0 j) (hd : 0 ≤ 1 - E.dep)
    {σq : ℕ → ℝ} {σ : ℝ} (hq1 : ∀ q, 1 < σq q) (hσ1 : 1 ≤ σ) (hσl : Tendsto σq atTop (𝓝 σ))
    {uq : ℕ → I → ℝ → ℝ} (hu : ∀ q, uq q j = crraE (σq q))
    {rq : ℕ → IHist S → ℝ} {yq : ℕ → I → IHist S → ℝ} {aq : ℕ → IHist S → ℝ} (hr0 : ∀ q n, 0 ≤ rq q n) (hy0 : ∀ q n, 0 ≤ yq q j n)
    (hb : ∀ q, Best { E with u := uq q } (rq q) (yq q) j (aq q))
    (hr : ∀ n, Tendsto (fun q => rq q n) atTop (𝓝 (r n))) (hy : ∀ n, Tendsto (fun q => yq q j n) atTop (𝓝 (y j n)))
    (ha : ∀ n, Tendsto (fun q => aq q n) atTop (𝓝 (a n)))
    {pl low : IHist S → ℝ} (hpl : Limits E j pl) (hl0 : ∀ n, 0 < low n) (hlow : ∀ q n, low n ≤ cN E (rq q) (yq q) j pl n)
    {τ : ℕ → ℝ} (hτ0 : Tendsto τ atTop (𝓝 0)) (hτ : ∀ q N M, N ≤ M → dIco N M (wt E (σq q) (rq q) (yq q) j (aq q)) ≤ τ N) :
    Limits E j a ∧ (∀ n, 0 < cN E r y j a n) ∧ ∀ b, Limits E j b → (∀ n, 0 < cN E r y j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
      dsum N (fun n => E.π j n * uAny σ (cN E r y j b n)) ≤ dsum N (fun n => E.π j n * uAny σ (cN E r y j a n)) + ε := by
  have hτp : ∀ N, 0 ≤ τ N := fun N => by simpa [dIco] using hτ 0 N N le_rfl
  have haint : ∀ {bq : ℕ → IHist S → ℝ} {b : IHist S → ℝ}, (∀ n, Tendsto (fun q => bq q n) atTop (𝓝 (b n))) →
      ∀ n, Tendsto (fun q => ain E j (bq q) n) atTop (𝓝 (ain E j b n)) := fun hb n => by
    simp only [ain_eq htr]
    rcases ipar n with _ | m
    · exact tendsto_const_nhds
    · exact hb m
  have hct : ∀ {bq : ℕ → IHist S → ℝ} {b : IHist S → ℝ}, (∀ n, Tendsto (fun q => bq q n) atTop (𝓝 (b n))) →
      ∀ n, Tendsto (fun q => cN E (rq q) (yq q) j (bq q) n) atTop (𝓝 (cN E r y j b n)) := fun hb n =>
    (((hr n).mul (haint hb n)).add (hy n)).sub (hb n)
  have hbl0 : ∀ q, Limits E j (aq q) := fun q => (hb q).limits
  have hbp0 : ∀ q n, 0 < cN E (rq q) (yq q) j (aq q) n := fun q => (hb q).pos
  have hmove : ∀ q N b, Limits E j b → dsum N (fun n => mv E (σq q) (rq q) (yq q) j (aq q) n
      * (cN E (rq q) (yq q) j b n - cN E (rq q) (yq q) j (aq q) n)) ≤ τ N := fun q N b hbl =>
    small_move (E := { E with u := uq q }) (hu q) (hq1 q) hπ htr hF hd (hr0 q) (hy0 q) (hb q) (hτ q N) hbl
  have hlim : Limits E j a := fun n => ⟨ge_of_tendsto' (ha n) fun q => (hbl0 q n).1, fun hk =>
    le_of_tendsto_of_tendsto' (ha n) ((haint ha n).const_mul _) fun q => (hbl0 q n).2 hk⟩
  have hfloor : ∀ n, ∃ f, 0 < f ∧ ∀ q, f ≤ cN E (rq q) (yq q) j (aq q) n := fun n =>
    ⟨_, one_div_pos.2 (one_pos.trans_le (le_max_left 1 ((τ (n.1 + 1) + τ 0) / (E.π j n * low n)))), fun q =>
      meal_floor (E := E) (hq1 q).le hπ (hbp0 q) (hmove q (n.1 + 1) pl hpl) (hτ q 0 _ (Nat.zero_le _)) hl0 (hlow q)⟩
  have hpos : ∀ n, 0 < cN E r y j a n := fun n => by
    obtain ⟨f, h1, h2⟩ := hfloor n
    exact h1.trans_le (ge_of_tendsto' (hct ha n) h2)
  refine ⟨hlim, hpos, fun b hbl hbp ε hε => ?_⟩
  have hbt : ∀ n, Tendsto (fun q => cN E (rq q) (yq q) j b n) atTop (𝓝 (cN E r y j b n)) :=
    hct (bq := fun _ => b) fun _ => tendsto_const_nhds
  have hmt : ∀ n, Tendsto (fun q => mv E (σq q) (rq q) (yq q) j (aq q) n) atTop (𝓝 (mv E σ r y j a n)) := fun n =>
    ((hct ha n).rpow hσl.neg (Or.inl (hpos n).ne')).const_mul (E.π j n)
  have hfin : ∀ N, dsum N (fun n => mv E σ r y j a n * (cN E r y j b n - cN E r y j a n)) ≤ τ N := fun N =>
    le_of_tendsto' (dsum_tend (f := fun q n => mv E (σq q) (rq q) (yq q) j (aq q) n
      * (cN E (rq q) (yq q) j b n - cN E (rq q) (yq q) j (aq q) n))
      fun n _ => (hmt n).mul ((hbt n).sub (hct ha n))) fun q => hmove q N b hbl
  filter_upwards [hτ0.eventually (gt_mem_nhds hε)] with N hN
  have k : dsum N (fun n => E.π j n * uAny σ (cN E r y j b n))
      ≤ dsum N (fun n => E.π j n * uAny σ (cN E r y j a n) + mv E σ r y j a n * (cN E r y j b n - cN E r y j a n)) := dsum_mono' (fun n => by
    have := mul_le_mul_of_nonneg_left (uAny_support (by linarith : 0 < σ) (hpos n) (hbp n)) (hπ n).le
    refine this.trans (le_of_eq ?_)
    unfold mv; ring) N
  rw [CompleteLoopTreeGain.dsum_add] at k
  linarith [hfin N]

end House

end CoreLateMeals

#print axioms CoreLateMeals.uAny_support
#print axioms CoreLateMeals.uE_eq
#print axioms CoreLateMeals.uE_crra
#print axioms CoreLateMeals.ain_eq
#print axioms CoreLateMeals.ain_stop
#print axioms CoreLateMeals.ain_nonneg
#print axioms CoreLateMeals.stop_limits
#print axioms CoreLateMeals.stop_eats
#print axioms CoreLateMeals.mix_limits
#print axioms CoreLateMeals.small_move
#print axioms CoreLateMeals.tail_rival
#print axioms CoreLateMeals.keep_eq
#print axioms CoreLateMeals.ain_keep
#print axioms CoreLateMeals.pow_le_top
#print axioms CoreLateMeals.owner_tail
#print axioms CoreLateMeals.late_small
#print axioms CoreLateMeals.meal_floor
#print axioms CoreLateMeals.best_limit
