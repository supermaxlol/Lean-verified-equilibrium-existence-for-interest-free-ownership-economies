/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import TieConvergence

/-!
# Without equal issuance, the starting split persists (Stage 942)

**Status: NEGATIVE.**

Stage 940's convergence needs the equal part of issuance, `c = (1 - λ) γ / n > 0`. This stage
shows that it is needed.

* `gap_frozen`: if `λ = 1` (all new shares pro rata), the gap between any two tied savers after
  date one never changes: `s_{t+1,i} - s_{t+1,j} = s_{1,i} - s_{1,j}` for every `t`.
* `no_convergence`: so if two tied savers differ at date one, their shares never come together.

So it is the equal part of issuance, not saving or the tie itself, that pulls the tied savers to
equal ownership. With purely pro-rata issuance the split they start from lasts forever.

**Not claimed here.** Anything about unequal saving fractions.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace TieNoMixing
open VotedOwnership ConstrainedShares TieEqualStep TieConvergence

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem gap_frozen (γ : ℝ) (S : Finset I) (q : ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ) (hq : 0 < q)
    (h0 : 0 < ∑ j ∈ S, s0 j) (i j : I) (hi : i ∈ S) (hj : j ∈ S) (t : ℕ) :
    pathK γ 1 (fun _ => kS S q) s0 (t + 1) i - pathK γ 1 (fun _ => kS S q) s0 (t + 1) j =
      pathK γ 1 (fun _ => kS S q) s0 1 i - pathK γ 1 (fun _ => kS S q) s0 1 j := by
  have h1 : (1 + γ) ≠ 0 := by linarith
  rw [gap_decay γ 1 S q s0 hγ zero_le_one le_rfl hq h0 i j hi hj t]
  simp [h1]

theorem no_convergence (γ : ℝ) (S : Finset I) (q : ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ) (hq : 0 < q)
    (h0 : 0 < ∑ j ∈ S, s0 j) (i j : I) (hi : i ∈ S) (hj : j ∈ S)
    (hne : pathK γ 1 (fun _ => kS S q) s0 1 i ≠ pathK γ 1 (fun _ => kS S q) s0 1 j) :
    ¬ Tendsto (fun t : ℕ => pathK γ 1 (fun _ => kS S q) s0 (t + 1) i -
      pathK γ 1 (fun _ => kS S q) s0 (t + 1) j) atTop (𝓝 0) := by
  intro h
  have e : (fun t : ℕ => pathK γ 1 (fun _ => kS S q) s0 (t + 1) i -
      pathK γ 1 (fun _ => kS S q) s0 (t + 1) j) =
      fun _ => pathK γ 1 (fun _ => kS S q) s0 1 i - pathK γ 1 (fun _ => kS S q) s0 1 j :=
    funext (gap_frozen γ S q s0 hγ hq h0 i j hi hj)
  rw [e] at h
  exact hne (sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h))

/-- Concrete witness. Two savers, `γ = 1`, `λ = 1`, `q = 1 / 2`, starting
shares `3 / 4` and `1 / 4`: the date-one shares are `3 / 4` and `1 / 4` by
`step_in`, so by `no_convergence` the gap does not tend to zero. -/
theorem no_convergence_witness :
    ¬ Tendsto (fun t : ℕ => pathK 1 1 (fun _ : ℕ => kS (Finset.univ : Finset (Fin 2)) (1 / 2))
        ![(3 / 4 : ℝ), (1 / 4 : ℝ)] (t + 1) 0 -
      pathK 1 1 (fun _ : ℕ => kS (Finset.univ : Finset (Fin 2)) (1 / 2))
        ![(3 / 4 : ℝ), (1 / 4 : ℝ)] (t + 1) 1) atTop (𝓝 0) := by
  have h0v : pathK 1 1 (fun _ : ℕ => kS (Finset.univ : Finset (Fin 2)) (1 / 2))
      ![(3 / 4 : ℝ), (1 / 4 : ℝ)] 1 0 = 3 / 4 := by
    have h := step_in (I := Fin 2) 1 1 Finset.univ (1 / 2) ![(3 / 4 : ℝ), (1 / 4 : ℝ)]
      (by norm_num) 0 (Finset.mem_univ 0)
    norm_num [Fin.sum_univ_two] at h
    exact h
  have h1v : pathK 1 1 (fun _ : ℕ => kS (Finset.univ : Finset (Fin 2)) (1 / 2))
      ![(3 / 4 : ℝ), (1 / 4 : ℝ)] 1 1 = 1 / 4 := by
    have h := step_in (I := Fin 2) 1 1 Finset.univ (1 / 2) ![(3 / 4 : ℝ), (1 / 4 : ℝ)]
      (by norm_num) 1 (Finset.mem_univ 1)
    norm_num [Fin.sum_univ_two] at h
    exact h
  exact no_convergence (I := Fin 2) 1 Finset.univ (1 / 2) ![(3 / 4 : ℝ), (1 / 4 : ℝ)]
    (by norm_num) (by norm_num) (by norm_num [Fin.sum_univ_two]) 0 1
    (Finset.mem_univ 0) (Finset.mem_univ 1) (by rw [h0v, h1v]; norm_num)

/-- NEGATIVE. Drop the hypothesis `hne` that the two date-one shares
differ: same numbers, but both sides of the gap are saver `0`. The gap is
identically zero and tends to zero, so the `no_convergence` conclusion
fails. -/
theorem no_convergence_NEGATIVE :
    Tendsto (fun t : ℕ => pathK 1 1 (fun _ : ℕ => kS (Finset.univ : Finset (Fin 2)) (1 / 2))
        ![(3 / 4 : ℝ), (1 / 4 : ℝ)] (t + 1) 0 -
      pathK 1 1 (fun _ : ℕ => kS (Finset.univ : Finset (Fin 2)) (1 / 2))
        ![(3 / 4 : ℝ), (1 / 4 : ℝ)] (t + 1) 0) atTop (𝓝 0) := by
  simp only [sub_self]
  exact tendsto_const_nhds

end TieNoMixing

#print axioms TieNoMixing.gap_frozen
#print axioms TieNoMixing.no_convergence
#print axioms TieNoMixing.no_convergence_witness
#print axioms TieNoMixing.no_convergence_NEGATIVE
