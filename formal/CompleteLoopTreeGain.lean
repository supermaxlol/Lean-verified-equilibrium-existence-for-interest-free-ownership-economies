/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopTreeInfinite

/-!
# What a finite change in incomes can gain, on the infinite tree

**Status: PROVED.**

A vote changes household incomes at one node and its children. To go from
the slope form of the votes to "no coalition gains" on the tree with no last
date, one needs a bound on what a household can gain from a finite change in
its incomes, in the catching-up sense. This is that bound.

## Results

- PROVED `gain_bound`: let `a` be feasible with positive consumption and
  catch up with every feasible plan with positive consumption. Raise the
  household's income by `g`, zero from depth `N0` on, and where `g n > 0`
  let the closure limit not depend on income (`κ n` is `0` or `1`). Then
  every feasible plan with positive consumption in the new economy is worth,
  from some depth on, at most `a`'s value plus `Σ π(n) u'(c_a(n)) g(n)` plus
  any `ε > 0`. Utility needs only a supergradient `u'`, continuous at `a`'s
  consumption where income changes. The proof mixes the rival with `a` by a
  small weight `t`, uses `a`'s catching up against the mixture at `tε`, and
  lets `t` fall to zero; no transversality condition is used.
- PROVED `gain_witness`: the bound applies to an explicit economy on the
  line tree when the root's income falls by `1/10`.
- NEGATIVE `gain_NEGATIVE`: drop the condition on `κ` where income rises. In
  the same economy half of wealth can be carried at the root, the best plan
  carries all it may, and raising the root's income by `1/10` lets a rival
  gain `18/11` from the second date on, above the bound `2/5` plus `1`. The
  rise in income also raises what may be carried, and that is worth more
  than its value at marginal utility.

## Gaps, named

- Only incomes change here; a vote that also moves the return on claims at
  a node is not covered.
- The household's capital profile and returns are held fixed; prices do not
  respond to the change.
- The join to the votes' slopes in the limit is the next step.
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


/-! ## Witness and NEGATIVE: a closure limit that grows with income -/

section Example

/-- The root and the node after it, on the line tree. -/
def r0 : IHist Unit := ⟨0, default⟩
def n1 : IHist Unit := ⟨1, default⟩

theorem ipar_r0 : ipar r0 = none := by unfold ipar r0; simp

theorem ipar_one (n : IHist Unit) (h : n.1 = 1) : ipar n = some r0 := by
  unfold ipar r0
  simp only [h, one_ne_zero, ↓reduceIte, Option.some.injEq]
  refine Sigma.ext (by simp [h]) ?_
  apply Function.hfunext (by simp [h])
  intro _ _ _; exact heq_of_eq (Subsingleton.elim _ _)

theorem ipar_ge_one (n : IHist Unit) (h : 2 ≤ n.1) : ∃ m, ipar n = some m ∧ 1 ≤ m.1 := by
  refine ⟨⟨n.1 - 1, fun i => n.2 (Fin.castLE (Nat.sub_le _ _) i)⟩, ?_, by simp only; omega⟩
  unfold ipar
  simp only [show ¬ n.1 = 0 by omega, ↓reduceIte]

theorem dsum_two (f : IHist Unit → ℝ) : dsum 2 f = f r0 + f n1 := by
  unfold dsum r0 n1
  simp [Finset.sum_range_succ]

theorem dsum_one (f : IHist Unit → ℝ) : dsum 1 f = f r0 := by
  unfold dsum r0
  simp

/-- The example: return one; income one, except zero at the node after the
root; weight eight there and one elsewhere; half of wealth can be carried at
the root and all of it after; claims close fully. Utility `-max (1/c) 1`. -/
noncomputable def gE : TreeEcon (IHist Unit) Unit where
  tr := itree Unit
  K0 := 0
  R := fun _ _ => 1
  y := fun _ n _ => if n.1 = 1 then 0 else 1
  F0 := fun _ => 0
  π := fun _ n => if n.1 = 1 then 8 else 1
  u := fun _ c => -max c⁻¹ 1
  κ := fun n => if n.1 = 0 then 1 / 2 else 1
  dep := 1

/-- The supergradient of `-max (1/c) 1`. -/
noncomputable def gdu (c : ℝ) : ℝ := if c < 1 then (c ^ 2)⁻¹ else 0

theorem g_sg (c : ℝ) (hc : 0 < c) (x : ℝ) (hx : 0 < x) :
    -max x⁻¹ 1 ≤ -max c⁻¹ 1 + gdu c * (x - c) := by
  unfold gdu
  split_ifs with hc1
  · rw [max_eq_left ((one_le_inv₀ hc).2 hc1.le)]
    rcases lt_or_ge x 1 with hx1 | hx1
    · rw [max_eq_left ((one_le_inv₀ hx).2 hx1.le)]
      have e : -x⁻¹ - (-c⁻¹ + (c ^ 2)⁻¹ * (x - c)) = -((x - c) ^ 2 / (x * c ^ 2)) := by
        field_simp; ring
      have : 0 ≤ (x - c) ^ 2 / (x * c ^ 2) := by positivity
      linarith
    · rw [max_eq_right (inv_le_one_of_one_le₀ hx1)]
      have h1 : (c ^ 2)⁻¹ * (1 - c) ≤ (c ^ 2)⁻¹ * (x - c) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e : -c⁻¹ + (c ^ 2)⁻¹ * (1 - c) - (-1) = (1 - c) ^ 2 / c ^ 2 := by
        field_simp; ring
      have : 0 ≤ (1 - c) ^ 2 / c ^ 2 := by positivity
      linarith
  · rw [max_eq_right (inv_le_one_of_one_le₀ (not_lt.1 hc1)), zero_mul, add_zero]
    linarith [le_max_right x⁻¹ 1]

theorem gdu_cont : ContinuousAt gdu (1 / 2) := by
  have h : ContinuousAt (fun c : ℝ => (c ^ 2)⁻¹) (1 / 2) :=
    (continuousAt_id.pow 2).inv₀ (by norm_num)
  refine h.congr ?_
  filter_upwards [Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with c hc
  unfold gdu; simp only [show c < 1 from hc, ↓reduceIte]

theorem g_cns (X p : IHist Unit → ℝ) (n : IHist Unit) :
    cnsA gE X () p n = ain gE () p n + (if n.1 = 1 then 0 else 1) - p n := by
  show 1 * ain gE () p n + (if n.1 = 1 then 0 else 1) - p n = _
  ring

theorem g_cap (X p : IHist Unit → ℝ) (n : IHist Unit) :
    capA gE X () p n = min ((if n.1 = 0 then 1 / 2 else 1) * (1 * ain gE () p n
      + (if n.1 = 1 then 0 else 1)) + (1 - (if n.1 = 0 then 1 / 2 else 1)) * (1 - 1)
        * ain gE () p n) (1 * ain gE () p n + (if n.1 = 1 then 0 else 1)) := rfl

theorem g_ain_r0 (p : IHist Unit → ℝ) : ain gE () p r0 = 0 := by
  unfold ain
  rw [show gE.tr.par r0 = ipar r0 from rfl, ipar_r0]
  rfl

theorem g_ain_one (p : IHist Unit → ℝ) (n : IHist Unit) (h : n.1 = 1) :
    ain gE () p n = p r0 := by
  unfold ain
  rw [show gE.tr.par n = ipar n from rfl, ipar_one n h]

/-- The plan: carry half at the root, nothing after. -/
noncomputable def ga (n : IHist Unit) : ℝ := if n.1 = 0 then 1 / 2 else 0

theorem g_ain_nonneg {p : IHist Unit → ℝ} (hp : ∀ n, 0 ≤ p n) (n : IHist Unit) :
    0 ≤ ain gE () p n := by
  unfold ain
  rcases gE.tr.par n with _ | m
  · exact le_rfl
  · exact hp m

theorem ga_cns (X : IHist Unit → ℝ) (n : IHist Unit) :
    cnsA gE X () ga n = if n.1 ≤ 1 then 1 / 2 else 1 := by
  rw [g_cns]
  rcases Nat.lt_or_ge n.1 2 with h | h
  · rcases Nat.lt_succ_iff.1 h |>.lt_or_eq with h0 | h1
    · have h0' : n.1 = 0 := by omega
      have : n = r0 := Sigma.ext h0' (by apply Function.hfunext (by simp [h0', r0]); intro _ _ _; exact heq_of_eq (Subsingleton.elim _ _))
      subst this
      rw [g_ain_r0]; unfold ga r0; norm_num
    · rw [g_ain_one _ n h1]; unfold ga r0; simp [h1]
  · obtain ⟨m, hm, hm1⟩ := ipar_ge_one n h
    have e : ain gE () ga n = ga m := by
      unfold ain
      rw [show gE.tr.par n = ipar n from rfl, hm]
    rw [e]; unfold ga
    simp only [show ¬ m.1 = 0 by omega, show ¬ n.1 = 1 by omega, show ¬ n.1 = 0 by omega,
      show ¬ n.1 ≤ 1 by omega, ↓reduceIte]
    norm_num

theorem ga_feasible (X : IHist Unit → ℝ) : Feasible gE X () ga := fun n => by
  have hg0 : ∀ q, 0 ≤ ga q := fun q => by unfold ga; split_ifs <;> norm_num
  refine ⟨hg0 n, ?_⟩
  rw [g_cap]
  have hx := g_ain_nonneg hg0 n
  by_cases h0 : n.1 = 0
  · have : n = r0 := Sigma.ext h0 (by apply Function.hfunext (by simp [h0, r0]); intro _ _ _; exact heq_of_eq (Subsingleton.elim _ _))
    subst this
    rw [g_ain_r0]; unfold ga r0; norm_num
  · have hz : ga n = 0 := by unfold ga; simp only [h0, ↓reduceIte]
    rw [hz]
    simp only [h0, ↓reduceIte]
    split_ifs <;> refine le_min ?_ ?_ <;> nlinarith

theorem ga_pos (X : IHist Unit → ℝ) (n : IHist Unit) : 0 < cnsA gE X () ga n := by
  rw [ga_cns]; split_ifs <;> norm_num

theorem g_u_at (c : ℝ) (hc : 1 ≤ c) : -max c⁻¹ 1 = -1 := by
  rw [max_eq_right (inv_le_one_of_one_le₀ hc)]

/-- The two-node bound: with at most half carried out of the root and
positive consumption after it, the first two dates are worth at most `-18`. -/
theorem two_bound {s c1 : ℝ} (hs : s ≤ 1 / 2) (hc1 : 0 < c1) (hcs : c1 ≤ s) :
    -max (1 - s)⁻¹ 1 + 8 * -max c1⁻¹ 1 ≤ -18 := by
  have hs0 : 0 < s := hc1.trans_le hcs
  have h1 : -max (1 - s)⁻¹ 1 ≤ -(1 - s)⁻¹ := by linarith [le_max_left (1 - s)⁻¹ 1]
  have h2 : -max c1⁻¹ 1 ≤ -s⁻¹ := by
    have := inv_anti₀ hc1 hcs
    linarith [le_max_left c1⁻¹ 1]
  have e : (1 - s)⁻¹ + 8 * s⁻¹ - 18 = (2 * s - 1) * (9 * s - 8) / (s * (1 - s)) := by
    have : 1 - s ≠ 0 := by linarith
    field_simp; ring
  have hk : 0 ≤ (2 * s - 1) * (9 * s - 8) / (s * (1 - s)) :=
    div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      (mul_pos hs0 (by linarith)).le
  linarith

/-- **The plan `ga` catches up with every feasible plan with positive
consumption** (from the second date on it is worth at least as much). -/
theorem ga_best (X : IHist Unit → ℝ) (b : IHist Unit → ℝ) (hb : Feasible gE X () b)
    (hbpos : ∀ n, 0 < cnsA gE X () b n) (N : ℕ) (hN : 2 ≤ N) :
    valN gE X () b N ≤ valN gE X () ga N := by
  unfold valN
  rw [dsum_split hN, dsum_split hN, dsum_two, dsum_two]
  have hdeep : dIco 2 N (fun n => gE.π () n * gE.u () (cnsA gE X () b n))
      ≤ dIco 2 N (fun n => gE.π () n * gE.u () (cnsA gE X () ga n)) :=
    dIco_mono_on fun n hn _ => by
      rw [ga_cns]
      simp only [show ¬ n.1 ≤ 1 by omega, ↓reduceIte]
      have hp : (0 : ℝ) < gE.π () n := by show (0 : ℝ) < if n.1 = 1 then 8 else 1; split_ifs <;> norm_num
      show gE.π () n * -max _ 1 ≤ gE.π () n * -max (1 : ℝ)⁻¹ 1
      rw [g_u_at 1 le_rfl]
      have := le_max_right (cnsA gE X () b n)⁻¹ 1
      nlinarith
  have hr0 : cnsA gE X () b r0 = 1 - b r0 := by rw [g_cns, g_ain_r0]; simp [r0]
  have hn1 : cnsA gE X () b n1 = b r0 - b n1 := by rw [g_cns, g_ain_one _ n1 rfl]; simp [n1]
  have hcap : b r0 ≤ 1 / 2 := by
    have := (hb r0).2
    rw [g_cap, g_ain_r0] at this
    have e : (if r0.1 = 0 then (1 / 2 : ℝ) else 1) = 1 / 2 := by simp [r0]
    have e2 : (if r0.1 = 1 then (0 : ℝ) else 1) = 1 := by simp [r0]
    rw [e, e2] at this
    norm_num at this
    exact this
  have hb1 := (hb n1).1
  have hc1 := hbpos n1
  rw [hn1] at hc1
  have key := two_bound hcap (by linarith) (by linarith : b r0 - b n1 ≤ b r0)
  have ha0 : cnsA gE X () ga r0 = 1 / 2 := by rw [ga_cns]; simp [r0]
  have ha1 : cnsA gE X () ga n1 = 1 / 2 := by rw [ga_cns]; simp [n1]
  show 1 * -max (cnsA gE X () b r0)⁻¹ 1 + 8 * -max (cnsA gE X () b n1)⁻¹ 1 + _
    ≤ 1 * -max (cnsA gE X () ga r0)⁻¹ 1 + 8 * -max (cnsA gE X () ga n1)⁻¹ 1 + _
  rw [hr0, hn1, ha0, ha1]
  norm_num
  linarith

/-- **Witness (PROVED).** The gain bound applies to the example when the
root's income falls by `1/10`. -/
theorem gain_witness (X : IHist Unit → ℝ) (b : IHist Unit → ℝ)
    (hb : Feasible (incomeUp gE () fun n => if n.1 = 0 then -(1 / 10) else 0) X () b)
    (hbpos : ∀ n, 0 < cnsA (incomeUp gE () fun n => if n.1 = 0 then -(1 / 10) else 0) X () b n) :
    ∀ ε > 0, ∀ᶠ N in atTop,
      valN (incomeUp gE () fun n => if n.1 = 0 then -(1 / 10) else 0) X () b N
        ≤ valN gE X () ga N + dsum 1 (fun n => gE.π () n
          * (gdu (cnsA gE X () ga n) * (if n.1 = 0 then -(1 / 10) else 0))) + ε :=
  gain_bound (fun n => by show (0 : ℝ) < if n.1 = 1 then 8 else 1; split_ifs <;> norm_num)
    (fun n => by show (0 : ℝ) ≤ if n.1 = 0 then 1 / 2 else 1; split_ifs <;> norm_num)
    (fun c hc x hx => g_sg c hc x hx)
    (fun n hn => by rw [ga_cns]; simp only [show n.1 ≤ 1 by omega, ↓reduceIte]; exact gdu_cont)
    (fun n hn => by simp only [show ¬ n.1 = 0 by omega, ↓reduceIte])
    (fun n hg => by split_ifs at hg <;> norm_num at hg)
    (ga_feasible X) (ga_pos X)
    (fun b hb hbpos ε hε => (eventually_ge_atTop 2).mono fun N hN =>
      (ga_best X b hb hbpos N hN).trans (le_add_of_nonneg_right hε.le))
    hb hbpos

theorem dIco_congr_on {S : Type*} [Fintype S] {f g : IHist S → ℝ} {N M : ℕ}
    (h : ∀ n : IHist S, N ≤ n.1 → n.1 < M → f n = g n) : dIco N M f = dIco N M g :=
  le_antisymm (dIco_mono_on fun n h1 h2 => (h n h1 h2).le)
    (dIco_mono_on fun n h1 h2 => (h n h1 h2).ge)

/-- The rival: carry `11/20` out of the root, nothing after. -/
noncomputable def gb (n : IHist Unit) : ℝ := if n.1 = 0 then 11 / 20 else 0

/-- The rise in the root's income. -/
noncomputable def gup (n : IHist Unit) : ℝ := if n.1 = 0 then 1 / 10 else 0

theorem gb_cns (X : IHist Unit → ℝ) (n : IHist Unit) :
    cnsA (incomeUp gE () gup) X () gb n = if n.1 ≤ 1 then 11 / 20 else 1 := by
  rw [cns_up, g_cns]
  rcases Nat.lt_or_ge n.1 2 with h | h
  · rcases Nat.lt_succ_iff.1 h |>.lt_or_eq with h0 | h1
    · have h0' : n.1 = 0 := by omega
      have : n = r0 := Sigma.ext h0' (by apply Function.hfunext (by simp [h0', r0]); intro _ _ _; exact heq_of_eq (Subsingleton.elim _ _))
      subst this
      rw [g_ain_r0]; unfold gb gup r0; norm_num
    · rw [g_ain_one _ n h1]; unfold gb gup r0; simp [h1]
  · obtain ⟨m, hm, hm1⟩ := ipar_ge_one n h
    have e : ain gE () gb n = gb m := by
      unfold ain
      rw [show gE.tr.par n = ipar n from rfl, hm]
    rw [e]; unfold gb gup
    simp only [show ¬ m.1 = 0 by omega, show ¬ n.1 = 1 by omega, show ¬ n.1 = 0 by omega,
      show ¬ n.1 ≤ 1 by omega, ↓reduceIte]
    norm_num

theorem gb_feasible (X : IHist Unit → ℝ) : Feasible (incomeUp gE () gup) X () gb := fun n => by
  have hg0 : ∀ q, 0 ≤ gb q := fun q => by unfold gb; split_ifs <;> norm_num
  refine ⟨hg0 n, ?_⟩
  have hx := g_ain_nonneg hg0 n
  have hcap : capA (incomeUp gE () gup) X () gb n = min ((if n.1 = 0 then 1 / 2 else 1)
      * (1 * ain gE () gb n + ((if n.1 = 1 then 0 else 1) + gup n))
      + (1 - (if n.1 = 0 then 1 / 2 else 1)) * (1 - 1) * ain gE () gb n)
      (1 * ain gE () gb n + ((if n.1 = 1 then 0 else 1) + gup n)) := by
    show min (_ * (1 * ain gE () gb n + ((if n.1 = 1 then 0 else 1) + if () = () then gup n else 0))
      + _) (1 * ain gE () gb n + ((if n.1 = 1 then 0 else 1) + if () = () then gup n else 0)) = _
    simp only [ite_true]
    rfl
  rw [hcap]
  by_cases h0 : n.1 = 0
  · have : n = r0 := Sigma.ext h0 (by apply Function.hfunext (by simp [h0, r0]); intro _ _ _; exact heq_of_eq (Subsingleton.elim _ _))
    subst this
    rw [g_ain_r0]; unfold gb gup r0; norm_num
  · have hz : gb n = 0 := by unfold gb; simp only [h0, ↓reduceIte]
    have hu : gup n = 0 := by unfold gup; simp only [h0, ↓reduceIte]
    rw [hz, hu]
    simp only [h0, ↓reduceIte]
    split_ifs <;> refine le_min ?_ ?_ <;> nlinarith

theorem gb_pos (X : IHist Unit → ℝ) (n : IHist Unit) :
    0 < cnsA (incomeUp gE () gup) X () gb n := by
  rw [gb_cns]; split_ifs <;> norm_num

/-- **NEGATIVE: drop the condition that the closure limit does not depend on
income where income rises.** At the root of the example half of wealth can
be carried (`κ = 1/2`), the plan `ga` carries the most it may, and it is the
best plan in the catching-up sense. Raise the root's income by `1/10`. The
rival `gb` carries `11/20`: it gains `18/11` from the second date on, more
than the bound `2/5` plus `1`. Every other condition of `gain_bound` holds. -/
theorem gain_NEGATIVE (X : IHist Unit → ℝ) :
    gE.κ r0 = 1 / 2 ∧ 0 < gup r0 ∧ Feasible (incomeUp gE () gup) X () gb ∧
    (∀ n, 0 < cnsA (incomeUp gE () gup) X () gb n) ∧
    ¬ ∀ ε > 0, ∀ᶠ N in atTop, valN (incomeUp gE () gup) X () gb N
      ≤ valN gE X () ga N + dsum 1 (fun n => gE.π () n * (gdu (cnsA gE X () ga n) * gup n)) + ε := by
  refine ⟨by simp [gE, r0], by simp [gup, r0], gb_feasible X, gb_pos X, fun h => ?_⟩
  obtain ⟨N, hN, hN2⟩ := ((h 1 one_pos).and (eventually_ge_atTop 2)).exists
  have hbnd : dsum 1 (fun n => gE.π () n * (gdu (cnsA gE X () ga n) * gup n)) = 2 / 5 := by
    rw [dsum_one, ga_cns]
    simp only [gE, gdu, gup, r0]
    norm_num
  have hdeep : dIco 2 N (fun n => (incomeUp gE () gup).π () n
        * (incomeUp gE () gup).u () (cnsA (incomeUp gE () gup) X () gb n))
      = dIco 2 N (fun n => gE.π () n * gE.u () (cnsA gE X () ga n)) :=
    dIco_congr_on fun n h1 _ => by
      rw [gb_cns, ga_cns]
      simp only [show ¬ n.1 ≤ 1 by omega, ↓reduceIte]
  unfold valN at hN
  rw [dsum_split hN2, dsum_split hN2, dsum_two, dsum_two, hdeep, hbnd, gb_cns, gb_cns, ga_cns,
    ga_cns] at hN
  have q0 : gE.π () r0 = 1 := by simp [gE, r0]
  have q1 : gE.π () n1 = 8 := by simp [gE, n1]
  have d0 : r0.1 ≤ 1 := by simp [r0]
  have d1 : n1.1 ≤ 1 := by simp [n1]
  have ub : gE.u () (11 / 20) = -(20 / 11) := by
    show -max (11 / 20 : ℝ)⁻¹ 1 = _; norm_num
  have ua : gE.u () (1 / 2) = -2 := by
    show -max (1 / 2 : ℝ)⁻¹ 1 = _; norm_num
  simp only [d0, d1, ↓reduceIte, q0, q1, ua] at hN
  linarith
end Example

end CompleteLoopTreeGain

#print axioms CompleteLoopTreeGain.ain_mix
#print axioms CompleteLoopTreeGain.cns_up
#print axioms CompleteLoopTreeGain.cns_mix
#print axioms CompleteLoopTreeGain.mix_feasible_at
#print axioms CompleteLoopTreeGain.dsum_add
#print axioms CompleteLoopTreeGain.dsum_stop
#print axioms CompleteLoopTreeGain.eventually_all_depth
#print axioms CompleteLoopTreeGain.gain_bound
#print axioms CompleteLoopTreeGain.ipar_r0
#print axioms CompleteLoopTreeGain.ipar_one
#print axioms CompleteLoopTreeGain.ipar_ge_one
#print axioms CompleteLoopTreeGain.dsum_two
#print axioms CompleteLoopTreeGain.dsum_one
#print axioms CompleteLoopTreeGain.g_sg
#print axioms CompleteLoopTreeGain.gdu_cont
#print axioms CompleteLoopTreeGain.g_cns
#print axioms CompleteLoopTreeGain.g_cap
#print axioms CompleteLoopTreeGain.g_ain_r0
#print axioms CompleteLoopTreeGain.g_ain_one
#print axioms CompleteLoopTreeGain.g_ain_nonneg
#print axioms CompleteLoopTreeGain.ga_cns
#print axioms CompleteLoopTreeGain.ga_feasible
#print axioms CompleteLoopTreeGain.ga_pos
#print axioms CompleteLoopTreeGain.g_u_at
#print axioms CompleteLoopTreeGain.two_bound
#print axioms CompleteLoopTreeGain.ga_best
#print axioms CompleteLoopTreeGain.gain_witness
#print axioms CompleteLoopTreeGain.dIco_congr_on
#print axioms CompleteLoopTreeGain.gb_cns
#print axioms CompleteLoopTreeGain.gb_feasible
#print axioms CompleteLoopTreeGain.gb_pos
#print axioms CompleteLoopTreeGain.gain_NEGATIVE
