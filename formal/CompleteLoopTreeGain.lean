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
  simp only [eq_self_iff_true, ite_true]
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
    simp only [capA, capOf, Vof, eq_self_iff_true, ite_true] at this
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

end CompleteLoopTreeGain
