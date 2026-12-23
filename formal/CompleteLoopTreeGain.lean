/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopTreeInfinite

/-!
# What a finite change in incomes can gain, on the infinite tree

Work in progress.
-/

namespace CompleteLoopTreeGain

open CompleteLoopTree CompleteLoopTreeInf Filter Topology
open Finset (range Ico)

variable {Nd I : Type*}

/-- The economy with household `j`'s income raised by `g n` at node `n`. -/
abbrev incomeUp [DecidableEq I] (E : TreeEcon Nd I) (j : I) (g : Nd → ℝ) : TreeEcon Nd I :=
  { E with y := fun i n K => E.y i n K + if i = j then g n else 0 }

/-- The mixture of two plans. -/
def mix (a b : Nd → ℝ) (t : ℝ) (n : Nd) : ℝ := (1 - t) * a n + t * b n

section Mix

variable [DecidableEq I] (E : TreeEcon Nd I) (X : Nd → ℝ) (j : I) (a b g : Nd → ℝ) (t : ℝ)

omit [DecidableEq I] in
theorem ain_mix (n : Nd) :
    ain E j (mix a b t) n = (1 - t) * ain E j a n + t * ain E j b n := by
  unfold ain mix
  rcases E.tr.par n with _ | m
  · ring
  · rfl

theorem cns_up (h : Nd → ℝ) (p : Nd → ℝ) (n : Nd) :
    cnsA (incomeUp E j h) X j p n = cnsA E X j p n + h n := by
  have e : cnsA (incomeUp E j h) X j p n = E.R n (Kof E X n) * ain E j p n
      + (E.y j n (Kof E X n) + if j = j then h n else 0) - p n := rfl
  rw [e]
  simp only [ite_true]
  unfold cnsA VA Vof
  ring

theorem cns_mix (n : Nd) : cnsA E X j (mix a b t) n
    = (1 - t) * cnsA E X j a n + t * (cnsA (incomeUp E j g) X j b n - g n) := by
  rw [cns_up]
  unfold cnsA VA Vof
  rw [ain_mix]
  unfold mix
  ring

/-- **A mixture is feasible at a node** where income does not rise, or where
it rises and the closure limit does not depend on income (`κ n` is `0` or
`1`) and consumption stays non-negative. -/
theorem mix_feasible_at (ha : Feasible E X j a) (hb : Feasible (incomeUp E j g) X j b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : Nd) (hκ0 : 0 ≤ E.κ n)
    (hcase : g n ≤ 0 ∨ ((E.κ n = 0 ∨ E.κ n = 1) ∧ 0 ≤ cnsA E X j (mix a b t) n)) :
    0 ≤ mix a b t n ∧ mix a b t n ≤ capA E X j (mix a b t) n := by
  obtain ⟨ha0, ha1⟩ := ha n
  obtain ⟨hb0, hb1⟩ := hb n
  have hz0 : 0 ≤ mix a b t n :=
    add_nonneg (mul_nonneg (by linarith) ha0) (mul_nonneg ht0 hb0)
  refine ⟨hz0, ?_⟩
  set R := E.R n (Kof E X n) with hR
  set y := E.y j n (Kof E X n) with hy
  set κ := E.κ n with hκ
  set d := E.dep with hd
  set xa := ain E j a n with hxa
  set xb := ain E j b n with hxb
  have ha1' : a n ≤ min (κ * (R * xa + y) + (1 - κ) * (1 - d) * xa) (R * xa + y) := ha1
  have hb1' : b n ≤ min (κ * (R * xb + (y + g n)) + (1 - κ) * (1 - d) * xb) (R * xb + (y + g n)) := by
    have := hb1
    simp only [capA, capOf, Vof, ite_true] at this
    exact this
  have hc : cnsA E X j (mix a b t) n = R * ((1 - t) * xa + t * xb) + y - mix a b t n := by
    unfold cnsA VA Vof; rw [ain_mix]
  show mix a b t n ≤ min (κ * (R * ain E j (mix a b t) n + y)
    + (1 - κ) * (1 - d) * ain E j (mix a b t) n) (R * ain E j (mix a b t) n + y)
  rw [ain_mix]
  have hA1 := (le_min_iff.mp ha1').1
  have hA2 := (le_min_iff.mp ha1').2
  have hB1 := (le_min_iff.mp hb1').1
  have hB2 := (le_min_iff.mp hb1').2
  have h1t : 0 ≤ 1 - t := by linarith
  have e1 := mul_le_mul_of_nonneg_left hA1 h1t
  have e2 := mul_le_mul_of_nonneg_left hA2 h1t
  have e3 := mul_le_mul_of_nonneg_left hB1 ht0
  have e4 := mul_le_mul_of_nonneg_left hB2 ht0
  have hmix : mix a b t n = (1 - t) * a n + t * b n := rfl
  rcases hcase with hg | ⟨hk, hcns⟩
  · have f1 : t * (κ * g n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0
      (mul_nonpos_of_nonneg_of_nonpos hκ0 hg)
    have f2 : t * g n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hg
    refine le_min ?_ ?_ <;> nlinarith
  · rw [hc] at hcns
    rcases hk with hk | hk
    · rw [hk] at e1 e3 ⊢
      refine le_min ?_ ?_ <;> nlinarith
    · rw [hk] at e1 e3 ⊢
      refine le_min ?_ ?_ <;> nlinarith

end Mix


/-! ## Sums to a depth -/

section Sums

variable {S : Type*} [Fintype S]

theorem dsum_add (N : ℕ) (f g : IHist S → ℝ) :
    dsum N (fun n => f n + g n) = dsum N f + dsum N g := by
  unfold dsum; simp [Finset.sum_add_distrib]

/-- A sum to depth `N` of terms that vanish from depth `N0` on is the sum to `N0`. -/
theorem dsum_stop {f : IHist S → ℝ} {N0 N : ℕ} (hf : ∀ n : IHist S, N0 ≤ n.1 → f n = 0)
    (h : N0 ≤ N) : dsum N f = dsum N0 f := by
  rw [dsum_split h]
  have : dIco N0 N f = 0 :=
    Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun h' _ =>
      hf ⟨t, h'⟩ (Finset.mem_Ico.1 ht).1
  rw [this, add_zero]

/-- A property of each history of length below `N0` that holds eventually
holds eventually for all of them at once. -/
theorem eventually_all_depth {α : Type*} {l : Filter α} {N0 : ℕ} {P : α → IHist S → Prop}
    (h : ∀ n : IHist S, n.1 < N0 → ∀ᶠ x in l, P x n) :
    ∀ᶠ x in l, ∀ n : IHist S, n.1 < N0 → P x n := by
  have h2 : ∀ t ∈ range N0, ∀ᶠ x in l, ∀ h' : Fin t → S, P x ⟨t, h'⟩ := fun t ht =>
    Filter.eventually_all.2 fun h' => h ⟨t, h'⟩ (Finset.mem_range.1 ht)
  filter_upwards [(Filter.eventually_all_finset (range N0)).2 h2] with x hx n hn
  exact hx n.1 (Finset.mem_range.2 hn) n.2

end Sums

/-! ## The gain bound -/

section Gain

variable {S : Type*} [Fintype S] [DecidableEq I]

/-- **What a finite change in incomes can gain (PROVED).** Let `a` be
feasible for household `j`, with positive consumption, and catch up with
every feasible plan with positive consumption. Raise `j`'s income by `g n`,
nonzero only at nodes of depth below `N0`, and where `g n > 0` let the
closure limit not depend on income (`κ n` is `0` or `1`). Then every
feasible plan `b` with positive consumption in the new economy gains, in
the catching-up sense, at most the change in income valued at `j`'s own
marginal utility under `a`: `Σ π(n) u'(c_a(n)) g(n)`. Utility needs only a
supergradient `du`, continuous at `a`'s consumption where income changes. -/
theorem gain_bound {E : TreeEcon (IHist S) I} {X : IHist S → ℝ} {j : I} {a g : IHist S → ℝ}
    {N0 : ℕ} {du : ℝ → ℝ}
    (hπ : ∀ n, 0 < E.π j n) (hκ0 : ∀ n, 0 ≤ E.κ n)
    (hsg : ∀ c, 0 < c → ∀ x, 0 < x → E.u j x ≤ E.u j c + du c * (x - c))
    (hdu : ∀ n : IHist S, n.1 < N0 → ContinuousAt du (cnsA E X j a n))
    (hg0 : ∀ n : IHist S, N0 ≤ n.1 → g n = 0)
    (hgk : ∀ n, 0 < g n → E.κ n = 0 ∨ E.κ n = 1)
    (ha : Feasible E X j a) (hapos : ∀ n, 0 < cnsA E X j a n)
    (hopt : ∀ b, Feasible E X j b → (∀ n, 0 < cnsA E X j b n) →
      ∀ ε > 0, ∀ᶠ N in atTop, valN E X j b N ≤ valN E X j a N + ε)
    {b : IHist S → ℝ} (hb : Feasible (incomeUp E j g) X j b)
    (hbpos : ∀ n, 0 < cnsA (incomeUp E j g) X j b n) :
    ∀ ε > 0, ∀ᶠ N in atTop, valN (incomeUp E j g) X j b N
      ≤ valN E X j a N + dsum N0 (fun n => E.π j n * (du (cnsA E X j a n) * g n)) + ε := by
  intro ε hε
  set cz : ℝ → IHist S → ℝ := fun t n =>
    (1 - t) * cnsA E X j a n + t * (cnsA (incomeUp E j g) X j b n - g n) with hcz
  set Err : ℝ → ℝ := fun t => dsum N0 (fun n => E.π j n * (du (cz t n) * g n)) with hErr
  have hcz0 : ∀ n, Tendsto (fun t => cz t n) (𝓝[>] 0) (𝓝 (cnsA E X j a n)) := fun n => by
    have hc : Continuous fun t : ℝ => cz t n := by simp only [hcz]; fun_prop
    have := hc.tendsto 0
    simp only [hcz, sub_zero, one_mul, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hErrt : Tendsto Err (𝓝[>] 0)
      (𝓝 (dsum N0 (fun n => E.π j n * (du (cnsA E X j a n) * g n)))) :=
    dsum_tend fun n hn => tendsto_const_nhds.mul
      (((hdu n hn).tendsto.comp (hcz0 n)).mul tendsto_const_nhds)
  have hposev : ∀ᶠ t in 𝓝[>] 0, ∀ n : IHist S, n.1 < N0 → 0 < cz t n :=
    eventually_all_depth fun n _ => (hcz0 n).eventually (lt_mem_nhds (hapos n))
  have hlt1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have herr : ∀ᶠ t in 𝓝[>] 0,
      Err t < dsum N0 (fun n => E.π j n * (du (cnsA E X j a n) * g n)) + ε / 2 :=
    hErrt.eventually (gt_mem_nhds (by linarith))
  obtain ⟨t, ⟨⟨⟨hpt, ht1⟩, hert⟩, ht0⟩⟩ :=
    (((hposev.and hlt1).and herr).and self_mem_nhdsWithin).exists
  have ht0' : (0 : ℝ) < t := ht0
  set z := mix a b t with hz
  have hzc : ∀ n, cnsA E X j z n = cz t n := fun n => cns_mix E X j a b g t n
  have hzpos : ∀ n, 0 < cnsA E X j z n := fun n => by
    rw [hzc]
    by_cases hn : n.1 < N0
    · exact hpt n hn
    · simp only [hcz]
      rw [hg0 n (not_lt.1 hn), sub_zero]
      have := hapos n
      have := hbpos n
      have h1 : 0 < (1 - t) * cnsA E X j a n := mul_pos (by linarith) (hapos n)
      have h2 : 0 ≤ t * cnsA (incomeUp E j g) X j b n := mul_nonneg ht0'.le (hbpos n).le
      linarith
  have hzF : Feasible E X j z := fun n => by
    refine mix_feasible_at E X j a b g t ha hb ht0'.le ht1.le n (hκ0 n) ?_
    rcases le_or_gt (g n) 0 with hg | hg
    · exact Or.inl hg
    · exact Or.inr ⟨hgk n hg, (hzpos n).le⟩
  have hcatch := hopt z hzF hzpos (t * (ε / 2)) (by positivity)
  filter_upwards [hcatch, eventually_ge_atTop N0] with N hN hN0
  -- the mixture in the economy with income raised by `t g`
  have hmid : ∀ n, cnsA (incomeUp E j (fun n => t * g n)) X j z n
      = (1 - t) * cnsA E X j a n + t * cnsA (incomeUp E j g) X j b n := fun n => by
    rw [cns_up, hzc]
    simp only [hcz]
    ring
  have hmpos : ∀ n, 0 < cnsA (incomeUp E j (fun n => t * g n)) X j z n := fun n => by
    rw [hmid]
    have h1 : 0 < (1 - t) * cnsA E X j a n := mul_pos (by linarith) (hapos n)
    have h2 : 0 ≤ t * cnsA (incomeUp E j g) X j b n := mul_nonneg ht0'.le (hbpos n).le
    linarith
  -- concavity: the mixture is worth at least the mixture of the values
  have h1 : (1 - t) * valN E X j a N + t * valN (incomeUp E j g) X j b N
      ≤ valN (incomeUp E j (fun n => t * g n)) X j z N := by
    unfold valN
    rw [← dsum_cmul, ← dsum_cmul, ← dsum_add]
    refine dsum_mono' (fun n => ?_) N
    set mm := cnsA (incomeUp E j (fun n => t * g n)) X j z n
    have e1 := hsg mm (hmpos n) _ (hapos n)
    have e2 := hsg mm (hmpos n) _ (hbpos n)
    have hm := hmid n
    have hp := hπ n
    show (1 - t) * (E.π j n * E.u j (cnsA E X j a n))
        + t * (E.π j n * E.u j (cnsA (incomeUp E j g) X j b n)) ≤ E.π j n * E.u j mm
    have k1 := mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ 1 - t)
    have k2 := mul_le_mul_of_nonneg_left e2 ht0'.le
    have k3 : (1 - t) * (E.u j mm + du mm * (cnsA E X j a n - mm))
        + t * (E.u j mm + du mm * (cnsA (incomeUp E j g) X j b n - mm)) = E.u j mm := by
      have hm' : mm = (1 - t) * cnsA E X j a n + t * cnsA (incomeUp E j g) X j b n := hm
      rw [hm']; ring
    have k4 : (1 - t) * E.u j (cnsA E X j a n) + t * E.u j (cnsA (incomeUp E j g) X j b n)
        ≤ E.u j mm := by linarith
    nlinarith
  -- raising income by `t g` gains at most `t` times the error term
  have h2 : valN (incomeUp E j (fun n => t * g n)) X j z N ≤ valN E X j z N + t * Err t := by
    have hstop : dsum N (fun n => E.π j n * (du (cz t n) * g n)) = Err t :=
      dsum_stop (fun n hn => by rw [hg0 n hn]; ring) hN0
    rw [← hstop, ← dsum_cmul]
    unfold valN
    rw [← dsum_add]
    refine dsum_mono' (fun n => ?_) N
    have e := hsg _ (hzpos n) _ (hmpos n)
    rw [cns_up] at e
    rw [cns_up, ← hzc n]
    have hp := hπ n
    show E.π j n * E.u j (cnsA E X j z n + t * g n)
      ≤ E.π j n * E.u j (cnsA E X j z n) + t * (E.π j n * (du (cnsA E X j z n) * g n))
    have := mul_le_mul_of_nonneg_left e hp.le
    nlinarith
  have key : t * (valN (incomeUp E j g) X j b N - valN E X j a N - ε / 2 - Err t) ≤ 0 := by
    nlinarith
  have : valN (incomeUp E j g) X j b N - valN E X j a N - ε / 2 - Err t ≤ 0 := by
    by_contra hc
    nlinarith [mul_pos ht0' (lt_of_not_ge hc)]
  linarith

end Gain

end CompleteLoopTreeGain
