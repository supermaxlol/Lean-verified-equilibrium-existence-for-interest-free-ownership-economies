import Mathlib

/-!

**Status: PROVED.**
Stage 269: every division of ownership is Pareto efficient (homothetic utility).

Setting of stage 268: states `S`, probabilities `π`, output `Y`, felicity `u` with a
homogeneous supergradient `m`.  Household `i` holds the share `w i` of output in every
state, shares summing to one.

* `share_gap` — the utility gain of any bundle over the share bundle is at most `h w` times
  its extra cost at the state prices `π s * m (Y s)`;
* `ownership_pareto` — no feasible allocation makes every household at least as well off
  as under the share allocation and one household strictly better off.

Together with `share_optimal` of stage 268 this is the second welfare theorem within the
class: each division of ownership is efficient and is supported by the same state prices.
-/

noncomputable section

open Finset BigOperators

namespace OwnershipEfficiency

variable {I S : Type*} [Fintype I] [Fintype S]

theorem share_gap (π Y x : S → ℝ) (u m h : ℝ → ℝ) (w : ℝ) (hπ : ∀ s, 0 ≤ π s)
    (hY : ∀ s, 0 < Y s) (hw : 0 < w)
    (hsg : ∀ a b : ℝ, 0 < a → 0 < b → u a ≤ u b + m b * (a - b))
    (hhom : ∀ y : ℝ, 0 < y → m (w * y) = h w * m y) (hx : ∀ s, 0 < x s) :
    ∑ s, π s * u (x s) - ∑ s, π s * u (w * Y s)
      ≤ h w * (∑ s, π s * m (Y s) * x s - w * ∑ s, π s * m (Y s) * Y s) := by
  have hterm : ∀ s, π s * u (x s) ≤ π s * u (w * Y s)
      + h w * (π s * m (Y s) * x s - w * (π s * m (Y s) * Y s)) := by
    intro s
    have h1 := hsg (x s) (w * Y s) (hx s) (mul_pos hw (hY s))
    rw [hhom (Y s) (hY s)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hπ s)
    have e : π s * (u (w * Y s) + h w * m (Y s) * (x s - w * Y s))
        = π s * u (w * Y s) + h w * (π s * m (Y s) * x s - w * (π s * m (Y s) * Y s)) := by
      ring
    linarith
  have hsum := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hterm s)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hsum
  linarith

/-- **Every division of ownership is Pareto efficient.** -/
theorem ownership_pareto (π Y : S → ℝ) (u m h : ℝ → ℝ) (w : I → ℝ) (hπ : ∀ s, 0 ≤ π s)
    (hY : ∀ s, 0 < Y s) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hm : ∀ y : ℝ, 0 < y → 0 ≤ m y)
    (hsg : ∀ a b : ℝ, 0 < a → 0 < b → u a ≤ u b + m b * (a - b))
    (hhom : ∀ v y : ℝ, 0 < v → 0 < y → m (v * y) = h v * m y)
    (hh : ∀ v : ℝ, 0 < v → 0 < h v)
    (x' : I → S → ℝ) (hx' : ∀ i s, 0 < x' i s) (hfeas : ∀ s, ∑ i, x' i s ≤ Y s)
    (hweak : ∀ i, ∑ s, π s * u (w i * Y s) ≤ ∑ s, π s * u (x' i s)) (k : I) :
    ¬ ∑ s, π s * u (w k * Y s) < ∑ s, π s * u (x' k s) := by
  intro hk
  have hgap : ∀ i, ∑ s, π s * u (x' i s) - ∑ s, π s * u (w i * Y s)
      ≤ h (w i) * (∑ s, π s * m (Y s) * x' i s - w i * ∑ s, π s * m (Y s) * Y s) :=
    fun i => share_gap π Y (x' i) u m h (w i) hπ hY (hw i) hsg
      (fun y hy => hhom (w i) y (hw i) hy) (hx' i)
  have hg0 : ∀ i, 0 ≤ ∑ s, π s * m (Y s) * x' i s - w i * ∑ s, π s * m (Y s) * Y s := by
    intro i
    by_contra hc
    have := mul_neg_of_pos_of_neg (hh _ (hw i)) (lt_of_not_ge hc)
    have := hgap i
    have := hweak i
    linarith
  have hgk : 0 < ∑ s, π s * m (Y s) * x' k s - w k * ∑ s, π s * m (Y s) * Y s := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (hh _ (hw k)).le (le_of_not_gt hc)
    have := hgap k
    linarith
  have hpos : 0 < ∑ i, (∑ s, π s * m (Y s) * x' i s - w i * ∑ s, π s * m (Y s) * Y s) :=
    Finset.sum_pos' (fun i _ => hg0 i) ⟨k, Finset.mem_univ k, hgk⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, Finset.sum_comm] at hpos
  have hle : ∑ s, ∑ i, π s * m (Y s) * x' i s ≤ ∑ s, π s * m (Y s) * Y s :=
    Finset.sum_le_sum (fun s _ => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hfeas s) (mul_nonneg (hπ s) (hm _ (hY s))))
  linarith

/-- Non-vacuity witness for `ownership_pareto`: log utility with
`m y = 1 / y`, `h v = 1 / v`, probabilities `1/2, 1/2`, output `2` in both
states, two households with shares `1/2` each, and the share allocation
itself as the rival allocation. Every hypothesis holds and the headline
is applied at household `0`. -/
theorem witness_ownership_pareto :
    (∀ s, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) ∧
    (∀ s, 0 < (![2, 2] : Fin 2 → ℝ) s) ∧
    (∀ i, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) ∧
    (∑ i, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1) ∧
    (∀ y : ℝ, 0 < y → 0 ≤ 1 / y) ∧
    (∀ a b : ℝ, 0 < a → 0 < b →
      Real.log a ≤ Real.log b + 1 / b * (a - b)) ∧
    (∀ v y : ℝ, 0 < v → 0 < y → 1 / (v * y) = 1 / v * (1 / y)) ∧
    (∀ v : ℝ, 0 < v → 0 < 1 / v) ∧
    (∀ i s, 0 < (![![1, 1], ![1, 1]] : Fin 2 → Fin 2 → ℝ) i s) ∧
    (∀ s, ∑ i, (![![1, 1], ![1, 1]] : Fin 2 → Fin 2 → ℝ) i s
      ≤ (![2, 2] : Fin 2 → ℝ) s) ∧
    (∀ i, ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
        * Real.log ((![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (![2, 2] : Fin 2 → ℝ) s)
      ≤ ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
        * Real.log ((![![1, 1], ![1, 1]] : Fin 2 → Fin 2 → ℝ) i s)) ∧
    ¬ ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
        * Real.log ((![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 * (![2, 2] : Fin 2 → ℝ) s)
      < ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
        * Real.log ((![![1, 1], ![1, 1]] : Fin 2 → Fin 2 → ℝ) 0 s) := by
  have hπ : ∀ s, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) s := by
    intro s; fin_cases s <;> norm_num
  have hY : ∀ s, 0 < (![2, 2] : Fin 2 → ℝ) s := by
    intro s; fin_cases s <;> norm_num
  have hw : ∀ i, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hw1 : ∑ i, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1 := by
    norm_num [Fin.sum_univ_two]
  have hm : ∀ y : ℝ, 0 < y → 0 ≤ 1 / y :=
    fun y hy => (one_div_pos.2 hy).le
  have hsg : ∀ a b : ℝ, 0 < a → 0 < b →
      Real.log a ≤ Real.log b + 1 / b * (a - b) := by
    intro a b ha hb
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h1
    have e : 1 / b * (a - b) = a / b - 1 := by field_simp
    linarith
  have hhom : ∀ v y : ℝ, 0 < v → 0 < y → 1 / (v * y) = 1 / v * (1 / y) := by
    intro v y hv hy
    field_simp
  have hh : ∀ v : ℝ, 0 < v → 0 < 1 / v := fun v hv => one_div_pos.2 hv
  have hx' : ∀ i s, 0 < (![![1, 1], ![1, 1]] : Fin 2 → Fin 2 → ℝ) i s := by
    intro i s; fin_cases i <;> fin_cases s <;> norm_num
  have hfeas : ∀ s, ∑ i, (![![1, 1], ![1, 1]] : Fin 2 → Fin 2 → ℝ) i s
      ≤ (![2, 2] : Fin 2 → ℝ) s := by
    intro s; fin_cases s <;> norm_num [Fin.sum_univ_two]
  have hweak : ∀ i, ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
        * Real.log ((![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (![2, 2] : Fin 2 → ℝ) s)
      ≤ ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
        * Real.log ((![![1, 1], ![1, 1]] : Fin 2 → Fin 2 → ℝ) i s) := by
    intro i; fin_cases i <;> simp [Fin.sum_univ_two]
  exact ⟨hπ, hY, hw, hw1, hm, hsg, hhom, hh, hx', hfeas, hweak,
    ownership_pareto _ _ Real.log (fun y => 1 / y) (fun v => 1 / v) _
      hπ hY hw hw1 hm hsg hhom hh _ hx' hfeas hweak 0⟩

/-- NEGATIVE for `ownership_pareto`, dropping the named hypothesis `hfeas`
that the rival allocation is feasible. Giving each household the whole
output `2` in both states keeps every other hypothesis in the same log
model, but household `0` is then strictly better off than under its share,
so the headline conclusion fails. -/
theorem ownership_pareto_NEGATIVE :
    (∀ s, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) ∧
    (∀ s, 0 < (![2, 2] : Fin 2 → ℝ) s) ∧
    (∀ i, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) ∧
    (∑ i, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1) ∧
    (∀ y : ℝ, 0 < y → 0 ≤ 1 / y) ∧
    (∀ a b : ℝ, 0 < a → 0 < b →
      Real.log a ≤ Real.log b + 1 / b * (a - b)) ∧
    (∀ v y : ℝ, 0 < v → 0 < y → 1 / (v * y) = 1 / v * (1 / y)) ∧
    (∀ v : ℝ, 0 < v → 0 < 1 / v) ∧
    (∀ i s, 0 < (![![2, 2], ![2, 2]] : Fin 2 → Fin 2 → ℝ) i s) ∧
    ¬ (∀ s, ∑ i, (![![2, 2], ![2, 2]] : Fin 2 → Fin 2 → ℝ) i s
      ≤ (![2, 2] : Fin 2 → ℝ) s) ∧
    (∀ i, ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
        * Real.log ((![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (![2, 2] : Fin 2 → ℝ) s)
      ≤ ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
        * Real.log ((![![2, 2], ![2, 2]] : Fin 2 → Fin 2 → ℝ) i s)) ∧
    ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
        * Real.log ((![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 * (![2, 2] : Fin 2 → ℝ) s)
      < ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
        * Real.log ((![![2, 2], ![2, 2]] : Fin 2 → Fin 2 → ℝ) 0 s) := by
  have hsg : ∀ a b : ℝ, 0 < a → 0 < b →
      Real.log a ≤ Real.log b + 1 / b * (a - b) := by
    intro a b ha hb
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h1
    have e : 1 / b * (a - b) = a / b - 1 := by field_simp
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun s => by fin_cases s <;> norm_num,
    fun s => by fin_cases s <;> norm_num,
    fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two],
    fun y hy => (one_div_pos.2 hy).le, hsg,
    fun v y hv hy => by field_simp, fun v hv => one_div_pos.2 hv,
    fun i s => by fin_cases i <;> fin_cases s <;> norm_num, ?_, ?_, ?_⟩
  · intro hfeas
    have h0 := hfeas 0
    norm_num [Fin.sum_univ_two] at h0
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_two, hlog2.le]
  · simp [Fin.sum_univ_two, hlog2]

end OwnershipEfficiency

end

#print axioms OwnershipEfficiency.share_gap
#print axioms OwnershipEfficiency.ownership_pareto
#print axioms OwnershipEfficiency.witness_ownership_pareto
#print axioms OwnershipEfficiency.ownership_pareto_NEGATIVE
