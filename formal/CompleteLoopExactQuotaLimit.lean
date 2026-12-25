/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopConstitution

/-!
# Item 102: the exact quota limit

Reuse audit: `CompleteLoopConstitution.some_stands` already proves some
option stands at quota at least `1 - 1 / m`; `small_quota_NEGATIVE`
already proves every smaller quota admits cycling worths. Neither is
reproved here. This file only joins them as one sharpness statement.

PARTIAL / OPEN: the cycling worths are given numbers. Whether the core
economy itself brings such worths remains OPEN, as the constitution
header states. No core join is claimed.
-/

namespace CompleteLoopExactQuotaLimit

open CompleteLoopConstitution

/-- **Exact limit, both sides (PROVED by reuse).** At or above
`1 - 1 / (n + 2)`, some option stands under equal-weight rules using
that quota; below it, some worths make each option beaten by the next.
The first half applies `some_stands`; the second applies
`small_quota_NEGATIVE`. -/
theorem exact_quota_limit (n : ℕ) {q : ℝ} :
    (1 - 1 / ((n : ℝ) + 2) ≤ q →
      ∀ v : Fin (n + 2) → Fin (n + 2) → ℝ,
        ∃ m, ∀ m', ¬ BeatsBy (VotingRulesOnMenu.supermajorityRule q)
          (fun _ => 1 / ((n : ℝ) + 2)) v m' m) ∧
    (q < 1 - 1 / ((n : ℝ) + 2) →
      ∃ v : Fin (n + 2) → Fin (n + 2) → ℝ, ∀ k,
        BeatsBy (VotingRulesOnMenu.supermajorityRule q)
          (fun _ => 1 / ((n : ℝ) + 2)) v (k + 1) k) := by
  constructor
  · intro hq v
    have hx : ∀ i : Fin (n + 2), 0 ≤ 1 / ((n : ℝ) + 2) := by
      intro i; positivity
    have hcard : (Fintype.card (Fin (n + 2)) : ℝ) = (n : ℝ) + 2 := by
      simp
    exact some_stands hx (R := fun _ => VotingRulesOnMenu.supermajorityRule q)
      (fun _ _ => rfl) (fun _ => by rw [hcard]; exact hq) v
  · intro hq
    exact small_quota_NEGATIVE n hq


/-- Witness: two options, quota one half is exactly the limit, so some
option stands for every worths. Applies `exact_quota_limit` at `n = 0`. -/
theorem exact_limit_witness
    (v : Fin 2 → Fin 2 → ℝ) :
    ∃ m, ∀ m', ¬ BeatsBy (VotingRulesOnMenu.supermajorityRule (1 / 2))
      (fun _ => 1 / ((0 : ℝ) + 2)) v m' m :=
  (exact_quota_limit (q := (1 / 2 : ℝ)) 0).1 (by norm_num) v

end CompleteLoopExactQuotaLimit

#print axioms CompleteLoopExactQuotaLimit.exact_quota_limit
