import HeteroFailurePricing

/-! Stage 767: with incomplete markets there is NO common pricing kernel and NO common overweighting of
failure (NEGATIVE; the part of "incomplete markets with different beliefs and risk aversion under correlated
failure" that Stage 602 left unclaimed).

Two dates, two states, each with belief `1/2`, log utility (CRRA `γ = 1`), and one traded asset: a safe bond in
zero net supply at price `q`. Household 1 has date-0 endowment `1` and date-1 endowment `(1, 2)`: its project fails in
state 1. Household 2 has `1` and `(2, 1)`: its project fails in state 2. Then:
(i)   `opt`: at `q = 3/4` holding no bond is optimal for both, so `q = 3/4` with zero trade is an equilibrium (the
      bond market clears). Proof by `log t ≤ t − 1`.
(ii)  `kernels_differ`: the state prices `φ_{h,s} = π_s c_{h,0}/c_{h,s}` are `(1/2, 1/4)` and `(1/4, 1/2)`. Both
      price the bond at `3/4`, yet no single state-price vector supports both households.
(iii) `overweight_differ`: the risk-neutral weights `φ_{h,s}/q` are `(2/3, 1/3)` and `(1/3, 2/3)`: each household
      overweights the state where ITS project fails, so failure is not overweighted in common.
A counterexample suffices: same beliefs and same risk aversion are special cases of different ones, and the
conclusion survives small changes. So with incomplete markets, 602's household-by-household pricing is the most
that holds in general. Status: PROVED (NEGATIVE result). -/
noncomputable section

namespace KernelSplit

/-- Lifetime utility of a household with endowments `(1; e1, e2)` buying `b` bonds at price `q`. -/
def V (q e1 e2 b : ℝ) : ℝ := Real.log (1 - q * b) + 1 / 2 * Real.log (e1 + b) + 1 / 2 * Real.log (e2 + b)

/-- (i) At `q = 3/4` no trade is optimal for an endowment `(1, 2)` or `(2, 1)` (`e1 + e2 = 3`, `e1 e2 = 2`). -/
theorem opt {e1 e2 b : ℝ} (h1 : 0 < e1) (h2 : 0 < e2) (hs : 1 / e1 + 1 / e2 = 3 / 2)
    (hb0 : 0 < 1 - 3 / 4 * b) (hb1 : 0 < e1 + b) (hb2 : 0 < e2 + b) :
    V (3 / 4) e1 e2 b ≤ V (3 / 4) e1 e2 0 := by
  unfold V
  simp only [mul_zero, sub_zero, add_zero, Real.log_one]
  have a1 := Real.log_le_sub_one_of_pos hb0
  have a2 := Real.log_le_sub_one_of_pos (div_pos hb1 h1)
  have a3 := Real.log_le_sub_one_of_pos (div_pos hb2 h2)
  rw [Real.log_div hb1.ne' h1.ne'] at a2
  rw [Real.log_div hb2.ne' h2.ne'] at a3
  have k : (e1 + b) / e1 - 1 + ((e2 + b) / e2 - 1) = b * (1 / e1 + 1 / e2) := by
    field_simp; ring
  rw [hs] at k
  nlinarith

theorem equilibrium :
    (∀ b, 0 < 1 - 3 / 4 * b → 0 < 1 + b → 0 < 2 + b → V (3 / 4) 1 2 b ≤ V (3 / 4) 1 2 0) ∧
    (∀ b, 0 < 1 - 3 / 4 * b → 0 < 2 + b → 0 < 1 + b → V (3 / 4) 2 1 b ≤ V (3 / 4) 2 1 0) :=
  ⟨fun b h0 h1 h2 => opt one_pos two_pos (by norm_num) h0 h1 h2,
   fun b h0 h1 h2 => opt two_pos one_pos (by norm_num) h0 h1 h2⟩

/-- State prices at the zero-trade allocation: `π_s · c₀ / c_s` (log utility). -/
def φ (e1 e2 : ℝ) : Fin 2 → ℝ := ![1 / 2 * (1 / e1), 1 / 2 * (1 / e2)]

/-- (ii) Both price the bond at `3/4`, but the state prices differ. -/
theorem kernels_differ :
    φ 1 2 0 + φ 1 2 1 = 3 / 4 ∧ φ 2 1 0 + φ 2 1 1 = 3 / 4 ∧ φ 1 2 ≠ φ 2 1 ∧
      ¬ ∃ ψ : Fin 2 → ℝ, ψ = φ 1 2 ∧ ψ = φ 2 1 := by
  have hne : φ 1 2 ≠ φ 2 1 := fun h => by
    have := congrFun h 0
    norm_num [φ] at this
  refine ⟨by simp [φ]; norm_num, by simp [φ]; norm_num, hne, fun ⟨ψ, h1, h2⟩ => hne (h1 ▸ h2)⟩

/-- (iii) Each household overweights the state where its own project fails. -/
theorem overweight_differ :
    φ 1 2 0 / (3 / 4) = 2 / 3 ∧ φ 1 2 1 / (3 / 4) = 1 / 3 ∧
    φ 2 1 0 / (3 / 4) = 1 / 3 ∧ φ 2 1 1 / (3 / 4) = 2 / 3 := by
  simp [φ]; norm_num

/-- Witness: the concrete two-household model itself. `equilibrium`
applied by name gives that holding no bond at `q = 3 / 4` is optimal
for both endowments `(1, 2)` and `(2, 1)`, and `kernels_differ`
applied by name gives that their state-price vectors differ and no
single `ψ` equals both. -/
theorem equilibrium_kernels_witness :
    (∀ b : ℝ, 0 < 1 - 3 / 4 * b → 0 < 1 + b → 0 < 2 + b →
        V (3 / 4 : ℝ) (1 : ℝ) (2 : ℝ) b ≤ V (3 / 4 : ℝ) (1 : ℝ) (2 : ℝ) 0) ∧
      (∀ b : ℝ, 0 < 1 - 3 / 4 * b → 0 < 2 + b → 0 < 1 + b →
        V (3 / 4 : ℝ) (2 : ℝ) (1 : ℝ) b ≤ V (3 / 4 : ℝ) (2 : ℝ) (1 : ℝ) 0) ∧
      φ (1 : ℝ) (2 : ℝ) ≠ φ (2 : ℝ) (1 : ℝ) ∧
      ¬ ∃ ψ : Fin 2 → ℝ, ψ = φ (1 : ℝ) (2 : ℝ) ∧ ψ = φ (2 : ℝ) (1 : ℝ) :=
  ⟨equilibrium.1, equilibrium.2, kernels_differ.2.2.1, kernels_differ.2.2.2⟩

/-- NEGATIVE: dropping the named hypothesis
`hs : 1 / e1 + 1 / e2 = 3 / 2` of `opt`, in the same one-bond model
with endowments `e1 = e2 = 1` (so `1 / e1 + 1 / e2 = 2 ≠ 3 / 2`) and
holding `b = 1 / 4`: the positivity hypotheses `h1`, `h2`, `hb0`,
`hb1`, `hb2` are retained, but `V (3 / 4) 1 1 (1 / 4) = log (65 / 64)
> 0 = V (3 / 4) 1 1 0`, so the conclusion of `opt` fails. -/
theorem opt_without_reciprocal_sum_NEGATIVE :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 - 3 / 4 * (1 / 4 : ℝ) ∧
      (0 : ℝ) < 1 + (1 / 4 : ℝ) ∧ (0 : ℝ) < 1 + (1 / 4 : ℝ) ∧
      ¬ (1 / (1 : ℝ) + 1 / (1 : ℝ) = 3 / 2) ∧
      ¬ V (3 / 4 : ℝ) (1 : ℝ) (1 : ℝ) (1 / 4 : ℝ) ≤
        V (3 / 4 : ℝ) (1 : ℝ) (1 : ℝ) 0 := by
  have heq : V (3 / 4 : ℝ) (1 : ℝ) (1 : ℝ) (1 / 4 : ℝ) =
      Real.log (65 / 64 : ℝ) := by
    unfold V
    have e1 : (1 : ℝ) - 3 / 4 * (1 / 4 : ℝ) = 13 / 16 := by norm_num
    have e2 : (1 : ℝ) + 1 / 4 = 5 / 4 := by norm_num
    have e3 : Real.log (13 / 16 : ℝ) + 1 / 2 * Real.log (5 / 4 : ℝ) +
        1 / 2 * Real.log (5 / 4 : ℝ) =
        Real.log (13 / 16 : ℝ) + Real.log (5 / 4 : ℝ) := by ring
    rw [e1, e2, e3, ← Real.log_mul (by norm_num) (by norm_num),
      show (13 : ℝ) / 16 * (5 / 4) = 65 / 64 by norm_num]
  have h0 : V (3 / 4 : ℝ) (1 : ℝ) (1 : ℝ) 0 = 0 := by simp [V]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun hle : V (3 / 4 : ℝ) (1 : ℝ) (1 : ℝ) (1 / 4 : ℝ) ≤
      V (3 / 4 : ℝ) (1 : ℝ) (1 : ℝ) 0 => ?_⟩
  rw [heq, h0] at hle
  have hpos : (0 : ℝ) < Real.log (65 / 64 : ℝ) :=
    Real.log_pos (by norm_num)
  linarith

end KernelSplit

end

#print axioms KernelSplit.opt
#print axioms KernelSplit.equilibrium
#print axioms KernelSplit.kernels_differ
#print axioms KernelSplit.overweight_differ
#print axioms KernelSplit.equilibrium_kernels_witness
#print axioms KernelSplit.opt_without_reciprocal_sum_NEGATIVE
