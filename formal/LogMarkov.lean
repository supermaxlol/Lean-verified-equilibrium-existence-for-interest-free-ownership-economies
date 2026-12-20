import ValueCoeff

/-! Stage 732: log utility gives a closed form under ANY reaction, including random (Markov) reaction
(725's open item, log case).

(i)   `aeff_log`: at `ρ = 0` the effective discount factor is `β`, whatever the return `m`: reaction of returns to
      choices or states does not enter the coefficient.
(ii)  `Am`: with log utility and a Markov environment `e` (transition weights `P e e'`, rows summing to one), the
      wealth coefficient solves `A_{n+1}(e) = 1 + β Σ_{e'} P e e' A_n(e')`, `A_0 = 1` (on paper from 695: log value
      is `A_n(e) log W + h_n(e)`, the reaction only moves `h_n`).
      `Am_closed`: `A_n(e) = 1 + β + … + βⁿ` in EVERY state.
So under log utility the consumption share is `1 / (1 + β + … + β^{n+1})` for every environment process: the
closed form survives any reaction. For `ρ ≠ 0` with random reaction it stays OPEN.
Status: PARTIAL. Integrated and compiled in the library.
Update 2026-12-02: closed by later stages: persistent Markov ρ≠0 (741, 743).
-/
noncomputable section
open scoped BigOperators
open Finset

namespace LogMarkov
open ValueCoeff

/-- (i) Log case: the effective discount factor is `β`. -/
lemma aeff_log (β m : ℝ) : aeff 0 β m = β := by
  unfold aeff; simp

variable {E : Type*} [Fintype E]

/-- (ii) The log wealth coefficient in a Markov environment. -/
def Am (β : ℝ) (P : E → E → ℝ) : ℕ → E → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun e => 1 + β * ∑ e', P e e' * Am β P n e'

/-- (ii) It does not depend on the state. -/
theorem Am_closed {β : ℝ} {P : E → E → ℝ} (hP : ∀ e, ∑ e', P e e' = 1) (n : ℕ) (e : E) :
    Am β P n e = ∑ k ∈ range (n + 1), β ^ k := by
  induction n generalizing e with
  | zero => simp [Am]
  | succ n ih =>
    show 1 + β * ∑ e', P e e' * Am β P n e' = _
    simp only [ih]
    rw [← sum_mul, hP e, one_mul, geom_succ]

/-- Witness: two states (`Fin 2`), `β = 1 / 2`, uniform transitions
`P e e' = 1 / 2` (rows sum to `1`). `Am_closed` is applied by name at
`n = 2`, `e = 0`, giving `Am (1 / 2) P 2 0 = 1 + 1 / 2 + 1 / 4 = 7 / 4`;
`aeff_log` is applied by name at `β = 1 / 2`, `m = 3`. -/
theorem Am_closed_witness :
    Am (1 / 2 : ℝ) (fun (_ : Fin 2) (_ : Fin 2) => (1 / 2 : ℝ)) 2 0 = 7 / 4 ∧
      aeff 0 (1 / 2 : ℝ) 3 = 1 / 2 := by
  have hP : ∀ e : Fin 2, ∑ e' : Fin 2, (1 / 2 : ℝ) = 1 := by
    intro _e
    norm_num [Fin.sum_univ_two]
  have h := Am_closed (E := Fin 2) (β := (1 / 2 : ℝ))
    (P := fun (_ : Fin 2) (_ : Fin 2) => (1 / 2 : ℝ)) hP 2 0
  refine ⟨?_, aeff_log (1 / 2 : ℝ) 3⟩
  rw [h]
  norm_num [Finset.sum_range_succ]

/-- NEGATIVE: dropping the named hypothesis `hP` (transition rows sum to
`1`) in `Am_closed`, in the same two-state model with `β = 1 / 2` but
with `P e e' = 1`, so every row sums to `2`, not `1`. Then
`Am (1 / 2) P 1 0 = 1 + (1 / 2) * 2 = 2`, whereas the closed form would
give `1 + 1 / 2 = 3 / 2`, so the closed form fails. -/
theorem Am_closed_without_row_sum_NEGATIVE :
    (¬ ∀ e : Fin 2, ∑ _e' : Fin 2, (1 : ℝ) = 1) ∧
      Am (1 / 2 : ℝ) (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) 1 0 = 2 ∧
      Am (1 / 2 : ℝ) (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) 1 0 ≠
        ∑ k : ℕ ∈ Finset.range (1 + 1), (1 / 2 : ℝ) ^ k := by
  have hAm : Am (1 / 2 : ℝ) (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) 1 0 = 2 := by
    norm_num [Am, Fin.sum_univ_two]
  refine ⟨?_, hAm, ?_⟩
  · intro hrow
    have h := hrow 0
    norm_num [Fin.sum_univ_two] at h
  · rw [hAm]
    norm_num [Finset.sum_range_succ]

end LogMarkov

end

#print axioms LogMarkov.Am_closed
#print axioms LogMarkov.Am_closed_witness
#print axioms LogMarkov.Am_closed_without_row_sum_NEGATIVE
