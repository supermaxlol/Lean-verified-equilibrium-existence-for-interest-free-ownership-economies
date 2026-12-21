import FailurePricing

/-! Stage 562: failure pricing with households who disagree.

Stage 556 has one representative household. Here there are any number of log households `i` with wealth `W i > 0`
and their own success probabilities `π i ∈ (0, 1)` for the same project.

(i) `demand_sum`: total demand equals the demand of one household holding all the wealth and believing the
    wealth-weighted average success probability `π̄ = ∑ W i π i / ∑ W i`.
(ii) `avg_mem`: `π̄ ∈ (0, 1)`.
(iii) `clearing_hetero`: so a clearing price exists, in `(0, π̄ X)`: the market prices failure at the wealth-weighted
      average belief, below the expected payoff under that belief.

Status: PROVED for log utility and one project. Individual holdings may be negative (short positions) when a
household's belief is below the price; whether shorting is allowed is a design choice not modelled here. Several
projects with correlated failures remain OPEN. -/
noncomputable section
open scoped BigOperators
open Set

namespace BeliefAggregation
open FailurePricing

variable {I : Type*} [Fintype I] [Nonempty I]

/-- Wealth-weighted average belief. -/
def avg (W π : I → ℝ) : ℝ := (∑ i, W i * π i) / ∑ i, W i

/-- (i) Aggregation. -/
theorem demand_sum {W π : I → ℝ} (hW : ∀ i, 0 < W i) (X q : ℝ) :
    ∑ i, astar (π i) (W i) X q = astar (avg W π) (∑ i, W i) X q := by
  have hS : (∑ i, W i) ≠ 0 := (Finset.sum_pos (fun i _ => hW i) Finset.univ_nonempty).ne'
  unfold astar avg
  rw [← Finset.sum_div]
  congr 1
  have e1 : ∑ i, W i * (π i * X - q) = (∑ i, W i * π i) * X - (∑ i, W i) * q := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  field_simp

/-- (ii) The average belief is a probability strictly between 0 and 1. -/
theorem avg_mem {W π : I → ℝ} (hW : ∀ i, 0 < W i) (hπ0 : ∀ i, 0 < π i) (hπ1 : ∀ i, π i < 1) :
    0 < avg W π ∧ avg W π < 1 := by
  have hS : 0 < ∑ i, W i := Finset.sum_pos (fun i _ => hW i) Finset.univ_nonempty
  have hN : 0 < ∑ i, W i * π i :=
    Finset.sum_pos (fun i _ => mul_pos (hW i) (hπ0 i)) Finset.univ_nonempty
  have hL : ∑ i, W i * π i < ∑ i, W i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by
      nlinarith [hW i, hπ1 i]
  exact ⟨div_pos hN hS, (div_lt_one hS).2 hL⟩

/-- (iii) A clearing price with disagreeing households. -/
theorem clearing_hetero {W π : I → ℝ} (hW : ∀ i, 0 < W i) (hπ0 : ∀ i, 0 < π i)
    (hπ1 : ∀ i, π i < 1) {X : ℝ} (hX : 0 < X) :
    ∃ q ∈ Ioo 0 (avg W π * X), ∑ i, astar (π i) (W i) X q = 1 := by
  obtain ⟨h0, h1⟩ := avg_mem hW hπ0 hπ1
  have hS : 0 < ∑ i, W i := Finset.sum_pos (fun i _ => hW i) Finset.univ_nonempty
  obtain ⟨q, hq, hc⟩ := clearing_exists h0 h1 hS hX
  exact ⟨q, hq, by rw [demand_sum hW]; exact hc⟩

/-- Witness for `clearing_hetero` and `demand_sum`: wealths `![1, 3]`, beliefs
`![1 / 4, 3 / 4]`, payoff `4`; a clearing price exists below the wealth-weighted
average belief times payoff, and total demand at price `1` aggregates. -/
theorem clearing_hetero_witness :
    (∃ q ∈ Ioo 0 (avg ![1, 3] ![1 / 4, 3 / 4] * 4),
      ∑ i, astar (![1 / 4, 3 / 4] i) (![1, 3] i) 4 q = 1) ∧
      ∑ i, astar (![1 / 4, 3 / 4] i) (![1, 3] i) 4 1
        = astar (avg ![1, 3] ![1 / 4, 3 / 4]) (∑ i, (![1, 3] : Fin 2 → ℝ) i) 4 1 := by
  have hW : ∀ i, 0 < (![1, 3] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  refine ⟨clearing_hetero hW ?_ ?_ (by norm_num), demand_sum hW 4 1⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num

/-- NEGATIVE for `clearing_hetero`, dropping the named hypothesis `hπ1` (beliefs
below `1`) in the same model with beliefs `![1 / 4, 2]`: the wealth-weighted
average belief is `25 / 16`, aggregate demand never equals the one share, and no
clearing price exists. -/
theorem clearing_hetero_NEGATIVE :
    ¬ (∀ i, (![1 / 4, 2] : Fin 2 → ℝ) i < 1) ∧
      ¬ ∃ q ∈ Ioo 0 (avg ![1, 3] ![1 / 4, 2] * 4),
        ∑ i, astar (![1 / 4, 2] i) (![1, 3] i) 4 q = 1 := by
  constructor
  · intro h
    have h1 := h 1
    norm_num at h1
  · rintro ⟨q, hq, hsum⟩
    have hW : ∀ i, 0 < (![1, 3] : Fin 2 → ℝ) i := by
      intro i
      fin_cases i <;> norm_num
    rw [demand_sum hW] at hsum
    have havg : avg ![1, 3] ![1 / 4, 2] = 25 / 16 := by
      norm_num [avg, Fin.sum_univ_two]
    rw [havg] at hsum hq
    norm_num [Fin.sum_univ_two] at hsum
    unfold astar at hsum
    by_cases hq4 : q = 4
    · rw [hq4] at hsum
      norm_num at hsum
    · have hden : q * (4 - q) ≠ 0 := mul_ne_zero hq.1.ne' (sub_ne_zero.mpr (Ne.symm hq4))
      rw [div_eq_one_iff_eq hden] at hsum
      nlinarith [sq_nonneg (q - 4)]

end BeliefAggregation

end

#print axioms BeliefAggregation.demand_sum
#print axioms BeliefAggregation.avg_mem
#print axioms BeliefAggregation.clearing_hetero
#print axioms BeliefAggregation.clearing_hetero_witness
#print axioms BeliefAggregation.clearing_hetero_NEGATIVE
