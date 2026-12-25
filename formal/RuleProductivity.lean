import ConvexContribution

/-! Stage 460: productivity that depends on the distribution rule.

**Status: PROVED.**

Stage 456 took reinvestment productivity as given. Here the rule changes it through
contribution incentives (stage 452): under pro-rata weight `lam`, each of `n` households keeps
fraction `α = lam + (1−lam)/n` of the return to its contribution and contributes
`c* = θα/κ`. The surplus each contribution creates (output `θ c` minus cost `κ c²/2`) is

  `surplus(α) = θ²α(2−α)/(2κ)`.

(i) `surplus_at_best`: the closed form above.
(ii) `surplus_strictMono`: surplus strictly increases in `α` for `α ≤ 1`, hence (452
     `response_strictMono`) in the pro-rata weight `lam`.
(iii) `pro_rata_efficient`: full pro rata (`lam = 1`) gives `α = 1` and the efficient surplus
      `θ²/(2κ)` (452 `efficient`); every `lam < 1` loses
      `θ²(1−α)²/(2κ) > 0` per household (`loss_formula`).
(iv) `equal_split_example`: `θ = κ = 1`, `n = 2`: equal split yields surplus 3/8 per household
     against 1/2 under pro rata.
With 432/450 (equal split can raise log welfare of a given payout) this is the core trade-off:
pro rata maximises what is produced; equalising maximises welfare of a fixed amount. Neither
dominates; the choice is normative and depends on measured incentive responses.

Not proved: risk-averse responses here (see 454, where the ranking can flip), or the
infinite-horizon welfare combining both effects. -/
noncomputable section

namespace RuleProductivity
open ConvexContribution

def surplus (θ κ α : ℝ) : ℝ := θ * (θ * α / κ) - κ * (θ * α / κ) ^ 2 / 2

theorem surplus_at_best {θ κ : ℝ} (hκ : 0 < κ) (α : ℝ) :
    surplus θ κ α = θ ^ 2 * α * (2 - α) / (2 * κ) := by
  unfold surplus; field_simp

theorem surplus_strictMono {θ κ : ℝ} (hθ : θ ≠ 0) (hκ : 0 < κ) {a b : ℝ}
    (hab : a < b) (hb : b ≤ 1) : surplus θ κ a < surplus θ κ b := by
  rw [surplus_at_best hκ, surplus_at_best hκ, div_lt_div_iff_of_pos_right (by positivity)]
  have hθ2 : 0 < θ ^ 2 := by positivity
  have : a * (2 - a) < b * (2 - b) := by nlinarith
  nlinarith

theorem loss_formula {θ κ : ℝ} (hκ : 0 < κ) (α : ℝ) :
    surplus θ κ 1 - surplus θ κ α = θ ^ 2 * (1 - α) ^ 2 / (2 * κ) := by
  rw [surplus_at_best hκ, surplus_at_best hκ]; field_simp; ring

theorem pro_rata_efficient {θ κ : ℝ} (hκ : 0 < κ) (n : ℝ) :
    alpha 1 n = 1 ∧ surplus θ κ (alpha 1 n) = θ ^ 2 / (2 * κ) := by
  have : alpha 1 n = 1 := by unfold alpha; ring
  refine ⟨this, ?_⟩
  rw [this, surplus_at_best hκ]; ring

theorem equal_split_example :
    surplus 1 1 (alpha 0 2) = 3 / 8 ∧ surplus 1 1 (alpha 1 2) = 1 / 2 := by
  constructor <;> norm_num [surplus, alpha]

/-- Witness: `θ = κ = 1`. `surplus_strictMono` compares kept fractions
`α = 1/2` (equal split, `n = 2`) and `α = 1` (pro rata): surplus rises from
`3/8` to `1/2`, and `pro_rata_efficient` identifies `1/2` as efficient. -/
theorem surplus_strictMono_witness :
    surplus 1 1 (1 / 2) < surplus 1 1 1 ∧ surplus 1 1 (alpha 0 2) = 3 / 8 ∧
      alpha 1 2 = 1 ∧ surplus 1 1 (alpha 1 2) = 1 / 2 := by
  refine ⟨surplus_strictMono (θ := 1) (κ := 1) (a := 1 / 2) (b := 1)
      (by norm_num) (by norm_num) (by norm_num) le_rfl,
    equal_split_example.1, (pro_rata_efficient (θ := (1 : ℝ)) (κ := (1 : ℝ)) (by norm_num) 2).1,
    equal_split_example.2⟩

/-- NEGATIVE: same `θ = κ = 1`, but dropping the named hypothesis `hb`
(`b ≤ 1`) with kept fraction `b = 2` against `a = 1`: surplus falls from
`1/2` to `0`, so strict monotonicity fails beyond `α = 1`. -/
theorem surplus_strictMono_NEGATIVE :
    ¬ (2 : ℝ) ≤ 1 ∧ ¬ surplus 1 1 1 < surplus 1 1 2 ∧ surplus 1 1 2 = 0 := by
  refine ⟨by norm_num, by norm_num [surplus], by norm_num [surplus]⟩

end RuleProductivity

#print axioms RuleProductivity.surplus_at_best
#print axioms RuleProductivity.surplus_strictMono
#print axioms RuleProductivity.loss_formula
#print axioms RuleProductivity.pro_rata_efficient
#print axioms RuleProductivity.equal_split_example
#print axioms RuleProductivity.surplus_strictMono_witness
#print axioms RuleProductivity.surplus_strictMono_NEGATIVE
