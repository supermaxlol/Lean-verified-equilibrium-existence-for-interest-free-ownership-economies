import OverlapUniqueness

/-! Stage 728: why reserve income breaks the planner route to equilibrium (A3, 713's open item).

Without income, a log (Kelly) household's spending at its reservation prices is exactly its savings
(`Σ_j u_j · resv_j = S`, OverlapUniqueness/`resv_budget`), because `Σ_s π_s W_s / W_s = 1`. That identity is what
lets 492's planner with fixed weights `S_h` be decentralised (prices = reservation prices with multiplier `1/S`).
With a reserve paying `y > 0` in every state, wealth is `W_s + y` and:
(i)   `spend_resvY`: spending at the income-adjusted reservation prices is `S · φ`, with
      `φ = Σ_s π_s W_s / (W_s + y)`.
(ii)  `phi_lt_one`, `spend_lt`: `φ < 1`, so spending falls short of savings: the multiplier is NOT `1/S`.
(iii) `spend_scaled`: the correct prices are the reservation prices divided by `φ`, and they exhaust the budget.
So with income, decentralising the planner needs household weights `S_h / φ_h`, where `φ_h` depends on the
allocation: a fixed point in the weights (Negishi), not 492's direct argument. Equilibrium existence with reserve
income therefore stays OPEN; the storage asset (698/JointFailure) remains the proved route. This stage records the
exact obstruction.
Status: PARTIAL. Integrated and compiled in the library.
Update 2026-12-02: closed by later stages: A3 equilibrium with reserve income (748, 749).
Update 2026-12-02: equilibrium with reserve income is proved in 748/749. Storage is no longer the only proved route.
-/
noncomputable section
open scoped BigOperators
open Finset

namespace IncomeMultiplier
open OverlapUniqueness

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

/-- Income-adjusted reservation price. -/
def resvY (π : Sx → ℝ) (R : Sx → J → ℝ) (S y : ℝ) (u : J → ℝ) (j : J) : ℝ :=
  S * ∑ s, π s * R s j / (W R u s + y)

/-- The spending share. -/
def phi (π : Sx → ℝ) (R : Sx → J → ℝ) (y : ℝ) (u : J → ℝ) : ℝ :=
  ∑ s, π s * (W R u s / (W R u s + y))

/-- (i) Spending at income-adjusted reservation prices. -/
theorem spend_resvY (π : Sx → ℝ) (R : Sx → J → ℝ) (S y : ℝ) (u : J → ℝ) :
    ∑ j, u j * resvY π R S y u j = S * phi π R y u := by
  unfold resvY phi
  calc ∑ j, u j * (S * ∑ s, π s * R s j / (W R u s + y))
      = ∑ j, ∑ s, S * (π s * (R s j * u j / (W R u s + y))) := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun s _ => by ring
    _ = ∑ s, ∑ j, S * (π s * (R s j * u j / (W R u s + y))) := sum_comm
    _ = S * ∑ s, π s * (W R u s / (W R u s + y)) := by
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        unfold W
        rw [sum_div, mul_sum, mul_sum]

/-- (ii) With positive income the share is below one. -/
theorem phi_lt_one [Nonempty Sx] {π : Sx → ℝ} {R : Sx → J → ℝ} {y : ℝ} {u : J → ℝ}
    (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hy : 0 < y) (hW : ∀ s, 0 ≤ W R u s) :
    phi π R y u < 1 := by
  unfold phi
  rw [← hπ1]
  refine sum_lt_sum_of_nonempty univ_nonempty fun s _ => ?_
  have hD : 0 < W R u s + y := by linarith [hW s]
  have : W R u s / (W R u s + y) < 1 := (div_lt_one hD).2 (by linarith)
  simpa using mul_lt_mul_of_pos_left this (hπ s)

/-- (ii) Spending falls short of savings. -/
theorem spend_lt [Nonempty Sx] {π : Sx → ℝ} {R : Sx → J → ℝ} {S y : ℝ} {u : J → ℝ}
    (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hS : 0 < S) (hy : 0 < y) (hW : ∀ s, 0 ≤ W R u s) :
    ∑ j, u j * resvY π R S y u j < S := by
  rw [spend_resvY]
  have := phi_lt_one hπ hπ1 hy hW
  nlinarith

/-- (iii) Rescaled reservation prices exhaust the budget. -/
theorem spend_scaled {π : Sx → ℝ} {R : Sx → J → ℝ} {S y : ℝ} {u : J → ℝ} (hφ : 0 < phi π R y u) :
    ∑ j, u j * (resvY π R S y u j / phi π R y u) = S := by
  have h := spend_resvY π R S y u
  calc ∑ j, u j * (resvY π R S y u j / phi π R y u)
      = (∑ j, u j * resvY π R S y u j) / phi π R y u := by
        rw [sum_div]; exact sum_congr rfl fun j _ => by ring
    _ = S := by rw [h, mul_div_assoc, div_self hφ.ne', mul_one]

/-- Witness: one state and one project (`Fin 1`), belief `1`, payoff `1`,
savings `S = 2`, reserve income `y = 1`, holdings `u = 1`, so state wealth
is `W = 1` and `phi = 1 / (1 + 1) = 1 / 2`. `spend_lt` gives spending at
the income-adjusted reservation prices below savings `2`, and
`spend_scaled` gives that the prices divided by `phi` exhaust the budget. -/
theorem spend_lt_witness :
    phi (fun _ : Fin 1 => (1 : ℝ)) (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
        1 (fun _ : Fin 1 => (1 : ℝ)) = 1 / 2 ∧
      (∑ j : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) j *
        resvY (fun _ : Fin 1 => (1 : ℝ)) (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
          2 1 (fun _ : Fin 1 => (1 : ℝ)) j) < 2 ∧
      (∑ j : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) j *
        (resvY (fun _ : Fin 1 => (1 : ℝ)) (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
            2 1 (fun _ : Fin 1 => (1 : ℝ)) j /
          phi (fun _ : Fin 1 => (1 : ℝ)) (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
            1 (fun _ : Fin 1 => (1 : ℝ)))) = 2 := by
  have hphi : phi (fun _ : Fin 1 => (1 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) 1 (fun _ : Fin 1 => (1 : ℝ))
      = 1 / 2 := by
    unfold phi OverlapUniqueness.W
    simp only [Fin.sum_univ_one]
    norm_num
  have hW : ∀ s : Fin 1, 0 ≤ OverlapUniqueness.W
      (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) s := by
    intro s
    unfold OverlapUniqueness.W
    simp only [Fin.sum_univ_one]
    norm_num
  refine ⟨hphi, ?_, ?_⟩
  · exact spend_lt (Sx := Fin 1) (J := Fin 1)
      (π := fun _ : Fin 1 => (1 : ℝ))
      (R := fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) (S := (2 : ℝ)) (y := (1 : ℝ))
      (u := fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => one_pos)
      (by simp only [Fin.sum_univ_one]) (by norm_num) one_pos hW
  · exact spend_scaled (Sx := Fin 1) (J := Fin 1)
      (π := fun _ : Fin 1 => (1 : ℝ))
      (R := fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) (S := (2 : ℝ)) (y := (1 : ℝ))
      (u := fun _ : Fin 1 => (1 : ℝ)) (by rw [hphi]; norm_num)

/-- NEGATIVE: dropping the named hypothesis `hy : 0 < y` in `spend_lt`, in
the same one-state/one-project model but with reserve income `y = 0`
(belief, payoff, savings and wealth hypotheses retained). Then
`phi = 1 / (1 + 0) = 1` and, by `spend_resvY`, spending at the reservation
prices is exactly savings `2`, not below it: the shortfall is entirely
due to positive reserve income. -/
theorem spend_lt_without_pos_income_NEGATIVE :
    phi (fun _ : Fin 1 => (1 : ℝ)) (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
        0 (fun _ : Fin 1 => (1 : ℝ)) = 1 ∧
      ¬ (∑ j : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) j *
        resvY (fun _ : Fin 1 => (1 : ℝ)) (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
          2 0 (fun _ : Fin 1 => (1 : ℝ)) j) < 2 := by
  have hphi : phi (fun _ : Fin 1 => (1 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) 0 (fun _ : Fin 1 => (1 : ℝ))
      = 1 := by
    unfold phi OverlapUniqueness.W
    simp only [Fin.sum_univ_one]
    norm_num
  refine ⟨hphi, ?_⟩
  rw [spend_resvY, hphi]
  norm_num

end IncomeMultiplier

end

#print axioms IncomeMultiplier.spend_lt
#print axioms IncomeMultiplier.spend_scaled
#print axioms IncomeMultiplier.spend_lt_witness
#print axioms IncomeMultiplier.spend_lt_without_pos_income_NEGATIVE
