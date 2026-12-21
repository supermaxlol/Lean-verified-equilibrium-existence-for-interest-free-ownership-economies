import Mathlib

/-! Stage 716: resale of units of hidden quality (lemons; 701/710's open item).

701/710 treat installed units as identical to new ones. Here installed units differ in quality `v_k` (what the unit
is worth to its holder), which the holder knows and a buyer does not. A buyer pays for the AVERAGE quality of the
units offered, valued at `g ≥ 0` per unit of quality (`g > 1`: the buyer can use the unit better, a gain from
trade). A seller receives `(1 − f) p` (710's friction `f`) and sells only if that beats keeping the unit:
`v_k < (1 − f) p`.

(i)   `trade_needs_gains`: a pooling resale price `p > 0` at which a nonempty set of units is sold exists ONLY if
      `g (1 − f) > 1`. The units offered are worth less than `(1 − f) p` each, so their average is too; buyers pay
      `p = g · average`, so `p < g (1 − f) p`.
(ii)  `unravel`: with no gain from trade (`g ≤ 1`) and any friction `f ≥ 0`, the resale market for units of hidden
      quality shuts down completely: no positive price clears it with any units sold.

For the loops: when installed units differ in quality known only to their holders, resale works only if buyers
gain enough from trade to cover the friction; otherwise installed units are held to the end of their life, and
the no-resale loops of 678–703 are the relevant ones.
Not claimed: separating mechanisms (warranties, certification, retained stakes); dynamic lemons markets.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators
open Finset

namespace Lemons

variable {ι : Type*}

/-- (i) Trade at a positive pooling price needs gains from trade that beat the friction. -/
theorem trade_needs_gains {A : Finset ι} (hA : A.Nonempty) {w v : ι → ℝ} (hw : ∀ k ∈ A, 0 < w k)
    {p f g : ℝ} (hp : 0 < p) (hg0 : 0 ≤ g) (hsell : ∀ k ∈ A, v k < (1 - f) * p)
    (hprice : p * ∑ k ∈ A, w k = g * ∑ k ∈ A, w k * v k) : 1 < g * (1 - f) := by
  have hW : 0 < ∑ k ∈ A, w k := sum_pos hw hA
  have hpW : 0 < p * ∑ k ∈ A, w k := mul_pos hp hW
  have hg : 0 < g := by
    rcases eq_or_lt_of_le hg0 with h | h
    · rw [← h, zero_mul] at hprice; linarith
    · exact h
  have hlt : ∑ k ∈ A, w k * v k < ∑ k ∈ A, w k * ((1 - f) * p) :=
    sum_lt_sum_of_nonempty hA fun k hk => mul_lt_mul_of_pos_left (hsell k hk) (hw k hk)
  rw [← sum_mul] at hlt
  have a := mul_lt_mul_of_pos_left hlt hg
  have e : g * ((∑ k ∈ A, w k) * ((1 - f) * p)) = (g * (1 - f)) * (p * ∑ k ∈ A, w k) := by ring
  have h2 : 1 * (p * ∑ k ∈ A, w k) < (g * (1 - f)) * (p * ∑ k ∈ A, w k) := by linarith
  exact lt_of_mul_lt_mul_right h2 hpW.le

/-- (ii) Without gains from trade the market unravels. -/
theorem unravel {A : Finset ι} (hA : A.Nonempty) {w v : ι → ℝ} (hw : ∀ k ∈ A, 0 < w k)
    {p f g : ℝ} (hp : 0 < p) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hf : 0 ≤ f)
    (hsell : ∀ k ∈ A, v k < (1 - f) * p)
    (hprice : p * ∑ k ∈ A, w k = g * ∑ k ∈ A, w k * v k) : False := by
  have h := trade_needs_gains hA hw hp hg0 hsell hprice
  rcases le_total 0 (1 - f) with h1 | h1
  · have : g * (1 - f) ≤ 1 * 1 := mul_le_mul hg1 (by linarith) h1 zero_le_one
    linarith
  · have : g * (1 - f) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg0 h1
    linarith

/-- Witness: one unit of quality `1 / 2`, weight `1`, price `p = 1`, no
friction `f = 0` and buyer valuation `g = 2`. The seller sells since
`1 / 2 < (1 - 0) * 1`, buyers pay twice the average quality offered, and
`trade_needs_gains` gives `1 < g * (1 - f)`. -/
theorem trade_witness :
    ∃ p f g : ℝ, 0 < p ∧ 0 ≤ g ∧
      (∀ k ∈ ({()} : Finset Unit), (fun _ : Unit => (1 / 2 : ℝ)) k < (1 - f) * p) ∧
      p * ∑ k ∈ ({()} : Finset Unit), (fun _ : Unit => (1 : ℝ)) k =
        g * ∑ k ∈ ({()} : Finset Unit),
          (fun _ : Unit => (1 : ℝ)) k * (fun _ : Unit => (1 / 2 : ℝ)) k ∧
      1 < g * (1 - f) := by
  refine ⟨1, 0, 2, one_pos, by norm_num, fun k _ => ?_, ?_, ?_⟩
  · show (1 / 2 : ℝ) < (1 - 0) * 1
    norm_num
  · simp only [Finset.sum_singleton]
    norm_num
  · exact trade_needs_gains (ι := Unit) (A := {()}) (w := fun _ : Unit => (1 : ℝ))
      (v := fun _ : Unit => (1 / 2 : ℝ)) (p := 1) (f := 0) (g := 2)
      ⟨(), Finset.mem_singleton_self ()⟩ (fun k _ => one_pos) one_pos (by norm_num)
      (fun k _ => by show (1 / 2 : ℝ) < (1 - 0) * 1; norm_num)
      (by simp only [Finset.sum_singleton]; norm_num)

/-- NEGATIVE: dropping the named hypothesis `hg0 : 0 ≤ g` in the same
one-unit model. With `g = -1`, quality `v = -1`, weight `1`, `p = 1` and
`f = 0`, the seller still sells (`-1 < (1 - 0) * 1`) and the pooling price
equation still holds (`1 = (-1) * (-1)`), but the conclusion
`1 < g * (1 - f)` fails. -/
theorem trade_without_nonneg_g_NEGATIVE :
    (∀ k ∈ ({()} : Finset Unit), (fun _ : Unit => (-1 : ℝ)) k < (1 - (0 : ℝ)) * 1) ∧
      (1 : ℝ) * ∑ k ∈ ({()} : Finset Unit), (fun _ : Unit => (1 : ℝ)) k =
        (-1) * ∑ k ∈ ({()} : Finset Unit),
          (fun _ : Unit => (1 : ℝ)) k * (fun _ : Unit => (-1 : ℝ)) k ∧
      ¬ (1 : ℝ) < (-1) * (1 - 0) := by
  refine ⟨fun k _ => ?_, ?_, by norm_num⟩
  · show (-1 : ℝ) < (1 - (0 : ℝ)) * 1
    norm_num
  · simp only [Finset.sum_singleton]
    norm_num

end Lemons

end

#print axioms Lemons.trade_needs_gains
#print axioms Lemons.unravel
#print axioms Lemons.trade_witness
#print axioms Lemons.trade_without_nonneg_g_NEGATIVE
