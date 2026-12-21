import CorrelatedFailure

/-! Stage 596: correlated failure pricing with many households of different wealth.

Stage 595 prices several projects with correlated failures for one representative log household. Here there are
finitely many households `i` with wealth `w i > 0`, total `W = ∑ w i`, the same beliefs `p` and log utility.
At the stage 595 prices:

(i)  `scale`: a household with wealth `w` holding `b` has final wealth `(w/W) ×` the representative wealth from holding
     `b / (w/W)`.
(ii) `split_optimal`: holding the fraction `w/W` of every project is optimal for a household of wealth `w`.
(iii) `split_clears`: these fractions sum to one, so every project market clears with heterogeneous wealth.

So the prices, the covariance formula and the aggregate discount of stage 595 hold unchanged when ownership is spread
over households of any wealth. Status: PARTIAL. Integrated and compiled in the library. Different beliefs across
households with correlated projects (incomplete markets) and CRRA remain OPEN. -/
noncomputable section
open Finset

namespace WealthSplit
open CorrelatedFailure

variable {S J I : Type*} [Fintype S] [Fintype J] [Fintype I]

omit [Fintype S] in
/-- (i) Wealth scaling. -/
theorem scale {W w : ℝ} (hW : 0 < W) (hw : 0 < w) (q : J → ℝ) (X : J → S → ℝ) (b : J → ℝ) (s : S) :
    wealth w q X b s = (w / W) * wealth W q X (fun j => b j / (w / W)) s := by
  have hW' := hW.ne'
  have hw' := hw.ne'
  unfold wealth
  have e1 : w / W * W = w := by field_simp
  have e2 : ∑ j, w / W * (q j * (b j / (w / W))) = ∑ j, q j * b j :=
    sum_congr rfl fun j _ => by field_simp
  have e3 : ∑ j, w / W * (b j / (w / W) * X j s) = ∑ j, b j * X j s :=
    sum_congr rfl fun j _ => by field_simp
  rw [mul_add, mul_sub, mul_sum, mul_sum, e1, e2, e3]

/-- (ii) Holding the wealth share of every project is optimal. -/
theorem split_optimal {p : S → ℝ} {W m : ℝ} {X : J → S → ℝ} (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hW : 0 < W) (hc : ∀ s, 0 < m + D X s) (hr : phi p W X m = 0) {w : ℝ} (hw : 0 < w) {b : J → ℝ}
    (hb : ∀ s, 0 < wealth w (price p W X m) X b s) :
    U p w (price p W X m) X b ≤ U p w (price p W X m) X (fun _ => w / W) := by
  set q := price p W X m with hq
  have hl : 0 < w / W := div_pos hw hW
  have hs : ∀ (a : J → ℝ) s, wealth w q X a s = (w / W) * wealth W q X (fun j => a j / (w / W)) s :=
    fun a s => scale hW hw q X a s
  have hpos : ∀ (a : J → ℝ), (∀ s, 0 < wealth w q X a s) →
      ∀ s, 0 < wealth W q X (fun j => a j / (w / W)) s := by
    intro a ha s
    have := ha s
    rw [hs a s] at this
    exact (mul_pos_iff_of_pos_left hl).mp this
  have hU : ∀ (a : J → ℝ), (∀ s, 0 < wealth W q X (fun j => a j / (w / W)) s) →
      U p w q X a = Real.log (w / W) + U p W q X (fun j => a j / (w / W)) := by
    intro a ha
    unfold U
    have e : ∀ s, p s * Real.log (wealth w q X a s)
        = Real.log (w / W) * p s + p s * Real.log (wealth W q X (fun j => a j / (w / W)) s) := by
      intro s
      rw [hs a s, Real.log_mul hl.ne' (ha s).ne']; ring
    rw [sum_congr rfl fun s _ => e s, sum_add_distrib, ← mul_sum, hp1, mul_one]
  have hone : (fun j : J => (fun _ : J => w / W) j / (w / W)) = fun _ => 1 :=
    funext fun _ => div_self hl.ne'
  have h1pos : ∀ s, 0 < wealth W q X (fun j => (fun _ : J => w / W) j / (w / W)) s := by
    intro s; rw [hone, hq, wealth_one hp1 hW hc hr s]; exact hc s
  rw [hU b (hpos b hb), hU _ h1pos, hone]
  have := optimal hp hp1 hW hc hr (hpos b hb)
  rw [← hq] at this
  linarith

/-- (iii) Wealth shares sum to one: every project market clears. -/
theorem split_clears {w : I → ℝ} {W : ℝ} (hW : 0 < W) (hsum : ∑ i, w i = W) :
    ∑ i, w i / W = 1 := by
  rw [← sum_div, hsum, div_self hW.ne']

/-! ## Concrete witness and NEGATIVE for `split_optimal`

The stage 595 model: two states with probabilities `![1 / 2, 1 / 2]`,
two projects `![![0, 1], ![0, 2]]` failing together in state `0`,
total wealth `W = 8 / 5`, clearing cash `m = 1`, prices
`![1 / 5, 2 / 5]`, and a household of wealth `w = 4 / 5`, half the
total. The NEGATIVE keeps the same model and prices and drops `hb`. -/

/-- Non-vacuity witness. Every hypothesis of `split_optimal` holds
for the concrete model (`hp`, `hp1`, `hW`, `hc`, `hr : phi … 1 = 0`,
`hw`, and `hb`, final wealth `![3 / 5, 8 / 5]` from holding
`![1, 0]`, are checked in the proof), and the headline is applied by
name: holding `![1, 0]` is no better than holding the wealth share
`1 / 2` of every project. -/
theorem split_optimal_witness :
    U ![1 / 2, 1 / 2] (4 / 5) (price ![1 / 2, 1 / 2] (8 / 5) ![![0, 1], ![0, 2]] 1)
        ![![0, 1], ![0, 2]] ![1, 0]
      ≤ U ![1 / 2, 1 / 2] (4 / 5) (price ![1 / 2, 1 / 2] (8 / 5) ![![0, 1], ![0, 2]] 1)
        ![![0, 1], ![0, 2]] (fun _ => 1 / 2) := by
  have h := split_optimal (p := ![1 / 2, 1 / 2]) (W := 8 / 5) (m := 1)
    (X := ![![0, 1], ![0, 2]]) (w := 4 / 5) (b := ![1, 0])
    (fun s => by fin_cases s <;> norm_num) (by norm_num [Fin.sum_univ_two])
    (by norm_num) (fun s => by fin_cases s <;> norm_num [D, Fin.sum_univ_two])
    (by norm_num [phi, D, Fin.sum_univ_two]) (by norm_num)
    (fun s => by fin_cases s <;> norm_num [wealth, price, D, Fin.sum_univ_two])
  have e : (4 / 5 : ℝ) / (8 / 5) = 1 / 2 := by norm_num
  rw [e] at h
  exact h

/-- NEGATIVE. The same model and prices with the named hypothesis
`hb : ∀ s, 0 < wealth w (price p W X m) X b s` dropped for the
holding `![10, 10]`; `hp`, `hp1`, `hW`, `hc`, `hr` and `hw` are
retained. Final wealth is `![-26 / 5, 124 / 5]`, so `hb` indeed
fails, and since `Real.log` of a negative number is the log of its
absolute value, the formal utility of `![10, 10]` is positive while
that of the wealth share `1 / 2` of every project (final wealth
`![1 / 2, 2]`) is `0`: the optimality conclusion fails without
`hb`. -/
theorem split_optimal_hb_drop_NEGATIVE :
    (∀ s, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) ∧
      (∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) = 1 ∧
      (0 : ℝ) < 8 / 5 ∧
      (∀ s, 0 < 1 + D (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → ℝ) s) ∧
      phi ![1 / 2, 1 / 2] (8 / 5) ![![0, 1], ![0, 2]] 1 = 0 ∧
      (0 : ℝ) < 4 / 5 ∧
      ¬ (∀ s, 0 < wealth (4 / 5) (price ![1 / 2, 1 / 2] (8 / 5) ![![0, 1], ![0, 2]] 1)
          ![![0, 1], ![0, 2]] ![10, 10] s) ∧
      ¬ U ![1 / 2, 1 / 2] (4 / 5) (price ![1 / 2, 1 / 2] (8 / 5) ![![0, 1], ![0, 2]] 1)
          ![![0, 1], ![0, 2]] ![10, 10]
        ≤ U ![1 / 2, 1 / 2] (4 / 5) (price ![1 / 2, 1 / 2] (8 / 5) ![![0, 1], ![0, 2]] 1)
          ![![0, 1], ![0, 2]] (fun _ => 1 / 2) := by
  refine ⟨fun s => by fin_cases s <;> norm_num, by norm_num [Fin.sum_univ_two],
    by norm_num, fun s => by fin_cases s <;> norm_num [D, Fin.sum_univ_two],
    by norm_num [phi, D, Fin.sum_univ_two], by norm_num, fun hb => ?_, fun hle => ?_⟩
  · have h := hb 0
    norm_num [wealth, price, D, Fin.sum_univ_two] at h
  · have hL : 0
        < U ![1 / 2, 1 / 2] (4 / 5) (price ![1 / 2, 1 / 2] (8 / 5) ![![0, 1], ![0, 2]] 1)
          ![![0, 1], ![0, 2]] ![10, 10] := by
      have e : U ![1 / 2, 1 / 2] (4 / 5)
            (price ![1 / 2, 1 / 2] (8 / 5) ![![0, 1], ![0, 2]] 1)
            ![![0, 1], ![0, 2]] ![10, 10]
          = (1 / 2) * Real.log (26 / 5) + (1 / 2) * Real.log (124 / 5) := by
        norm_num [U, wealth, price, D, Fin.sum_univ_two, Real.log_neg_eq_log]
      rw [e]
      have h1 : 0 < Real.log (26 / 5) := Real.log_pos (by norm_num)
      have h2 : 0 < Real.log (124 / 5) := Real.log_pos (by norm_num)
      linarith
    have hR : U ![1 / 2, 1 / 2] (4 / 5)
          (price ![1 / 2, 1 / 2] (8 / 5) ![![0, 1], ![0, 2]] 1)
          ![![0, 1], ![0, 2]] (fun _ => 1 / 2) = 0 := by
      have e : U ![1 / 2, 1 / 2] (4 / 5)
            (price ![1 / 2, 1 / 2] (8 / 5) ![![0, 1], ![0, 2]] 1)
            ![![0, 1], ![0, 2]] (fun _ => 1 / 2)
          = (1 / 2) * Real.log (1 / 2) + (1 / 2) * Real.log 2 := by
        norm_num [U, wealth, price, D, Fin.sum_univ_two]
      rw [e, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      ring
    rw [hR] at hle
    linarith

end WealthSplit

end

#print axioms WealthSplit.scale
#print axioms WealthSplit.split_optimal
#print axioms WealthSplit.split_clears
#print axioms WealthSplit.split_optimal_witness
#print axioms WealthSplit.split_optimal_hb_drop_NEGATIVE
