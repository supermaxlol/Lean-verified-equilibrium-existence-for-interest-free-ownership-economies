/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import TieEqualStep

/-!
# Tied savers converge to equal ownership (Stage 940)

**Status: PROVED.**

Take Stage 939's path: savers in `S` save the same fraction `q > 0`, others save nothing, then
issuance `(γ, λ)` with `0 ≤ γ`, `0 ≤ λ ≤ 1`. Start from any shares `s_0` with `Σ_{j ∈ S} s_{0,j} > 0`.
Write `a = 1 + λ γ`, `c = (1 - λ) γ / n`, `k = |S|`, and `ρ = a / (a + k c)`.

* `mass_pos`, `mass_val`: the savers' total stays positive, and from date one equals
  `M = (a + k c) / (1 + γ)`.
* `gap_decay`: for any two savers `i, j ∈ S` and every date `t`,
  `s_{t+1,i} - s_{t+1,j} = ρ^t (s_{1,i} - s_{1,j})`.
* `gap_vanishes`: if `S` is nonempty, `γ > 0` and `λ < 1`, then `ρ < 1` and the gap tends to zero.

So under a tie, with equal saving fractions, the equal part of issuance makes ownership among the
tied savers converge, geometrically, to equal shares. This is a convergence result from an
arbitrary start, for this class of paths.

**Not claimed here.** Unequal saving fractions among the tied savers; that equal fractions are
what the tied households choose.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace TieConvergence
open VotedOwnership ConstrainedShares TieEqualStep

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem mass_pos (γ lam : ℝ) (S : Finset I) (q : ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hq : 0 < q) (h0 : 0 < ∑ j ∈ S, s0 j) (t : ℕ) :
    0 < ∑ j ∈ S, pathK γ lam (fun _ => kS S q) s0 t j := by
  have h1 : 0 < 1 + lam * γ := by nlinarith
  have hc : 0 ≤ (1 - lam) * γ / (Fintype.card I : ℝ) :=
    div_nonneg (mul_nonneg (by linarith) hγ) (Nat.cast_nonneg _)
  induction t with
  | zero => exact h0
  | succ t ih =>
    show 0 < ∑ j ∈ S, stepK γ lam (kS S q) (pathK γ lam (fun _ => kS S q) s0 t) j
    rw [mass_step γ lam S q _ hq ih]
    exact div_pos (add_pos_of_pos_of_nonneg h1 (mul_nonneg (Nat.cast_nonneg _) hc))
      (by linarith)

theorem mass_val (γ lam : ℝ) (S : Finset I) (q : ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hq : 0 < q) (h0 : 0 < ∑ j ∈ S, s0 j) (t : ℕ) :
    ∑ j ∈ S, pathK γ lam (fun _ => kS S q) s0 (t + 1) j =
      ((1 + lam * γ) + (S.card : ℝ) * ((1 - lam) * γ / (Fintype.card I : ℝ))) / (1 + γ) :=
  mass_step γ lam S q _ hq (mass_pos γ lam S q s0 hγ hl0 hl1 hq h0 t)

theorem gap_decay (γ lam : ℝ) (S : Finset I) (q : ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hq : 0 < q) (h0 : 0 < ∑ j ∈ S, s0 j) (i j : I) (hi : i ∈ S) (hj : j ∈ S)
    (t : ℕ) :
    pathK γ lam (fun _ => kS S q) s0 (t + 1) i - pathK γ lam (fun _ => kS S q) s0 (t + 1) j =
      ((1 + lam * γ) / ((1 + lam * γ) +
        (S.card : ℝ) * ((1 - lam) * γ / (Fintype.card I : ℝ)))) ^ t *
      (pathK γ lam (fun _ => kS S q) s0 1 i - pathK γ lam (fun _ => kS S q) s0 1 j) := by
  have h1 : 0 < 1 + lam * γ := by nlinarith
  have hc : 0 ≤ (1 - lam) * γ / (Fintype.card I : ℝ) :=
    div_nonneg (mul_nonneg (by linarith) hγ) (Nat.cast_nonneg _)
  have hD : 0 < (1 + lam * γ) + (S.card : ℝ) * ((1 - lam) * γ / (Fintype.card I : ℝ)) :=
    add_pos_of_pos_of_nonneg h1 (mul_nonneg (Nat.cast_nonneg _) hc)
  have hg : (1 + γ) ≠ 0 := by linarith
  induction t with
  | zero => rw [pow_zero, one_mul]
  | succ t ih =>
    have e : pathK γ lam (fun _ => kS S q) s0 (t + 1 + 1) i -
        pathK γ lam (fun _ => kS S q) s0 (t + 1 + 1) j =
        (1 + lam * γ) / (1 + γ) * ((pathK γ lam (fun _ => kS S q) s0 (t + 1) i -
          pathK γ lam (fun _ => kS S q) s0 (t + 1) j) /
          ∑ k ∈ S, pathK γ lam (fun _ => kS S q) s0 (t + 1) k) :=
      diff_step γ lam S q _ hq i j hi hj
    rw [e, mass_val γ lam S q s0 hγ hl0 hl1 hq h0 t, ih, pow_succ]
    field_simp

theorem gap_vanishes (γ lam : ℝ) (S : Finset I) (q : ℝ) (s0 : I → ℝ) (hγ : 0 < γ)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hq : 0 < q) (h0 : 0 < ∑ j ∈ S, s0 j) (i j : I)
    (hi : i ∈ S) (hj : j ∈ S) :
    Tendsto (fun t : ℕ => pathK γ lam (fun _ => kS S q) s0 (t + 1) i -
      pathK γ lam (fun _ => kS S q) s0 (t + 1) j) atTop (𝓝 0) := by
  have h1 : 0 < 1 + lam * γ := by nlinarith
  have hk : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast card_pos.2 ⟨i, hi⟩
  have hn : (0 : ℝ) < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hc : 0 < (1 - lam) * γ / (Fintype.card I : ℝ) :=
    div_pos (mul_pos (by linarith) hγ) hn
  have hkc := mul_pos hk hc
  have hρ0 : 0 ≤ (1 + lam * γ) / ((1 + lam * γ) +
      (S.card : ℝ) * ((1 - lam) * γ / (Fintype.card I : ℝ))) := by positivity
  have hρ1 : (1 + lam * γ) / ((1 + lam * γ) +
      (S.card : ℝ) * ((1 - lam) * γ / (Fintype.card I : ℝ))) < 1 :=
    (div_lt_one (by linarith)).2 (by linarith)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const
    (pathK γ lam (fun _ => kS S q) s0 1 i - pathK γ lam (fun _ => kS S q) s0 1 j)
  rw [zero_mul] at h
  exact h.congr (fun t => (gap_decay γ lam S q s0 hγ.le hl0 hl1.le hq h0 i j hi hj t).symm)

/-- Concrete witness. Two savers, `γ = 1`, `λ = 0`, `q = 1 / 2`, starting
shares `3 / 4` and `1 / 4`: by `gap_vanishes` their gap tends to zero. -/
theorem gap_vanishes_witness :
    Tendsto (fun t : ℕ => pathK 1 0 (fun _ : ℕ => kS (Finset.univ : Finset (Fin 2)) (1 / 2))
        ![(3 / 4 : ℝ), (1 / 4 : ℝ)] (t + 1) 0 -
      pathK 1 0 (fun _ : ℕ => kS (Finset.univ : Finset (Fin 2)) (1 / 2))
        ![(3 / 4 : ℝ), (1 / 4 : ℝ)] (t + 1) 1) atTop (𝓝 0) :=
  gap_vanishes (I := Fin 2) 1 0 Finset.univ (1 / 2) ![(3 / 4 : ℝ), (1 / 4 : ℝ)]
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fin.sum_univ_two]) 0 1 (Finset.mem_univ 0) (Finset.mem_univ 1)

/-- NEGATIVE. Drop the hypothesis `hl1 : lam < 1`: same numbers with
`λ = 1`. By `gap_decay` the gap stays at its date-one value `1 / 2`, so it
does not tend to zero. -/
theorem gap_vanishes_NEGATIVE :
    ¬ Tendsto (fun t : ℕ => pathK 1 1 (fun _ : ℕ => kS (Finset.univ : Finset (Fin 2)) (1 / 2))
        ![(3 / 4 : ℝ), (1 / 4 : ℝ)] (t + 1) 0 -
      pathK 1 1 (fun _ : ℕ => kS (Finset.univ : Finset (Fin 2)) (1 / 2))
        ![(3 / 4 : ℝ), (1 / 4 : ℝ)] (t + 1) 1) atTop (𝓝 0) := by
  intro h
  have h1 : pathK 1 1 (fun _ : ℕ => kS (Finset.univ : Finset (Fin 2)) (1 / 2))
        ![(3 / 4 : ℝ), (1 / 4 : ℝ)] 1 0 -
      pathK 1 1 (fun _ : ℕ => kS (Finset.univ : Finset (Fin 2)) (1 / 2))
        ![(3 / 4 : ℝ), (1 / 4 : ℝ)] 1 1 = 1 / 2 := by
    have hs := diff_step (I := Fin 2) 1 1 Finset.univ (1 / 2) ![(3 / 4 : ℝ), (1 / 4 : ℝ)]
      (by norm_num) 0 1 (Finset.mem_univ 0) (Finset.mem_univ 1)
    norm_num [Fin.sum_univ_two] at hs
    exact hs
  have hconst : ∀ t : ℕ, pathK 1 1 (fun _ : ℕ => kS (Finset.univ : Finset (Fin 2)) (1 / 2))
        ![(3 / 4 : ℝ), (1 / 4 : ℝ)] (t + 1) 0 -
      pathK 1 1 (fun _ : ℕ => kS (Finset.univ : Finset (Fin 2)) (1 / 2))
        ![(3 / 4 : ℝ), (1 / 4 : ℝ)] (t + 1) 1 = 1 / 2 := by
    intro t
    have hd := gap_decay (I := Fin 2) 1 1 Finset.univ (1 / 2) ![(3 / 4 : ℝ), (1 / 4 : ℝ)]
      (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num [Fin.sum_univ_two]) 0 1 (Finset.mem_univ 0) (Finset.mem_univ 1) t
    rw [h1] at hd
    norm_num at hd
    exact hd
  have hlim : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 0) :=
    h.congr (fun t => hconst t)
  have heq := tendsto_nhds_unique hlim tendsto_const_nhds
  norm_num at heq

end TieConvergence

#print axioms TieConvergence.mass_pos
#print axioms TieConvergence.mass_val
#print axioms TieConvergence.gap_decay
#print axioms TieConvergence.gap_vanishes
#print axioms TieConvergence.gap_vanishes_witness
#print axioms TieConvergence.gap_vanishes_NEGATIVE
