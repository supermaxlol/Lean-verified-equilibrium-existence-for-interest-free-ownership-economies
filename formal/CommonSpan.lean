import HeteroFailurePricing

/-! Stage 784: what households with different beliefs and different risk aversion share under incomplete
markets (item 8 of the ledger: incomplete markets with different beliefs and different γ under correlated failure).

Stage 602 prices each project by the kernel of each of its holders. Stage 767 shows that with incomplete markets
there is no common kernel in general (NEGATIVE). This stage proves the part that IS common. Each household `h` has its
own belief `π_h`, risk aversion `1 + δ_h`, savings `S_h` and holdings `u_h`, and is at its optimum at the common
prices `q` (602's `Kkt`). Write `φ_h s = π_h s · M_h s` for its state prices.

(i)   `span_price`: every household values any combination of the projects it holds at the cost of the combination.
      So households holding the same projects value every payoff in their span identically.
(ii)  `diff_orth`: the state prices of two households differ by a vector orthogonal to every project both hold.
(iii) `common_kernel`: if both hold every project and the payoffs span the states, the two state-price vectors are
      equal: a common kernel exists exactly in the spanning case (with 767 for the non-spanning case).
(iv)  `long_bound`: every household values any long portfolio at most at its cost, whatever it holds.
(v)   `joint_failure_common`: in a state where every project pays least (joint failure), every household's
      risk-adjusted weight is at least its own belief (602's `worst_overweight`, for all households at once).

Not claimed: a closed form for prices with different `γ` (no aggregation result is expected; prices are
characterised by the households' first-order conditions).

Status: PROVED. -/
noncomputable section
open scoped BigOperators
open Finset

namespace CommonSpan
open OverlapUniqueness CrraOverlap HeteroFailurePricing

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J]

/-- State prices of a household. -/
def φ (π : Sx → ℝ) (δ : ℝ) (R : Sx → J → ℝ) (S : ℝ) (u : J → ℝ) (s : Sx) : ℝ := π s * M π δ R S u s

/-- (i) Any combination of held projects is valued at its cost. -/
theorem span_price {π : Sx → ℝ} {δ : ℝ} {R : Sx → J → ℝ} {S : ℝ} {q u : J → ℝ} (hk : Kkt π δ R S q u)
    {a : J → ℝ} (ha : ∀ j, a j ≠ 0 → 0 < u j) :
    ∑ s, φ π δ R S u s * (∑ j, a j * R s j) = ∑ j, a j * q j := by
  have e : ∀ j, a j * q j = a j * ∑ s, φ π δ R S u s * R s j := fun j => by
    by_cases h : a j = 0
    · rw [h, zero_mul, zero_mul]
    · rw [price_held hk (ha j h)]; rfl
  rw [Finset.sum_congr rfl fun j _ => e j]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring

/-- (i) Two households holding the projects in the support of `a` value its payoff identically. -/
theorem span_common {π1 π2 : Sx → ℝ} {δ1 δ2 : ℝ} {R : Sx → J → ℝ} {S1 S2 : ℝ} {q u1 u2 : J → ℝ}
    (hk1 : Kkt π1 δ1 R S1 q u1) (hk2 : Kkt π2 δ2 R S2 q u2) {a : J → ℝ}
    (ha1 : ∀ j, a j ≠ 0 → 0 < u1 j) (ha2 : ∀ j, a j ≠ 0 → 0 < u2 j) :
    ∑ s, φ π1 δ1 R S1 u1 s * (∑ j, a j * R s j) = ∑ s, φ π2 δ2 R S2 u2 s * (∑ j, a j * R s j) := by
  rw [span_price hk1 ha1, span_price hk2 ha2]

/-- (ii) State prices differ by a vector orthogonal to every commonly held project. -/
theorem diff_orth {π1 π2 : Sx → ℝ} {δ1 δ2 : ℝ} {R : Sx → J → ℝ} {S1 S2 : ℝ} {q u1 u2 : J → ℝ}
    (hk1 : Kkt π1 δ1 R S1 q u1) (hk2 : Kkt π2 δ2 R S2 q u2) {j : J} (h1 : 0 < u1 j) (h2 : 0 < u2 j) :
    ∑ s, (φ π1 δ1 R S1 u1 s - φ π2 δ2 R S2 u2 s) * R s j = 0 := by
  have e1 := price_held hk1 h1
  have e2 := price_held hk2 h2
  simp only [sub_mul, Finset.sum_sub_distrib]
  unfold φ
  rw [← e1, ← e2, sub_self]

/-- (iii) With spanning payoffs and both households holding every project, the kernel is common. -/
theorem common_kernel {π1 π2 : Sx → ℝ} {δ1 δ2 : ℝ} {R : Sx → J → ℝ} {S1 S2 : ℝ} {q u1 u2 : J → ℝ}
    (hk1 : Kkt π1 δ1 R S1 q u1) (hk2 : Kkt π2 δ2 R S2 q u2) (h1 : ∀ j, 0 < u1 j) (h2 : ∀ j, 0 < u2 j)
    (hspan : ∀ y : Sx → ℝ, (∀ j, ∑ s, y s * R s j = 0) → y = 0) :
    φ π1 δ1 R S1 u1 = φ π2 δ2 R S2 u2 := by
  have h := hspan (fun s => φ π1 δ1 R S1 u1 s - φ π2 δ2 R S2 u2 s)
    fun j => diff_orth hk1 hk2 (h1 j) (h2 j)
  funext s
  have := congrFun h s
  simp only [Pi.zero_apply] at this
  linarith

/-- (iv) Any long portfolio is valued at most at its cost. -/
theorem long_bound {π : Sx → ℝ} {δ : ℝ} {R : Sx → J → ℝ} {S : ℝ} {q u : J → ℝ} (hk : Kkt π δ R S q u)
    {a : J → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ∑ s, φ π δ R S u s * (∑ j, a j * R s j) ≤ ∑ j, a j * q j := by
  have e : ∑ s, φ π δ R S u s * (∑ j, a j * R s j) = ∑ j, a j * ∑ s, φ π δ R S u s * R s j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring
  rw [e]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (price_ge hk j) (ha j)

/-- (v) In a joint-failure state every household's risk-adjusted weight is at least its belief. -/
theorem joint_failure_common [Fintype Hh] {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    {δ : Hh → ℝ} (hδ : ∀ h, -1 < δ h) {R : Sx → J → ℝ} {S : Hh → ℝ} (hS : ∀ h, 0 < S h) {q : J → ℝ}
    {u : Hh → J → ℝ} (hk : ∀ h, Kkt (π h) (δ h) R (S h) q (u h)) {s0 : Sx} (hR : ∀ s j, R s0 j ≤ R s j) (h : Hh) :
    π h s0 ≤ Q (π h) (δ h) R (S h) (u h) s0 :=
  worst_overweight (hπ h) (hπ1 h) (hδ h) (hS h) (hk h) (worst_of_le (hk h).nonneg hR)

#print axioms CommonSpan.span_price
#print axioms CommonSpan.span_common
#print axioms CommonSpan.diff_orth
#print axioms CommonSpan.common_kernel
#print axioms CommonSpan.long_bound
#print axioms CommonSpan.joint_failure_common

/-- Witness: two states with beliefs `![1 / 2, 1 / 2]`, two
projects (storage paying `1` in both states, and a risky project
paying `![0, 2]`), savings `S = 1`, holdings `u = ![1, 0]` of
storage only, `δ = 0` and prices `q = ![1, 2]`, so the household
satisfies `Kkt` (the risky project is priced strictly above its
kernel value `1`). For the long portfolio `a = ![0, 1]`,
`long_bound` applied by name gives that the household values it
at most at its cost `2` (its kernel value is `1`). -/
theorem long_bound_witness :
    ∑ s : Fin 2, φ (![(1 / 2 : ℝ), (1 / 2 : ℝ)] : Fin 2 → ℝ) (0 : ℝ) (fun (s : Fin 2) (j : Fin 2) => ![(1 : ℝ), ![(0 : ℝ), (2 : ℝ)] s] j) (1 : ℝ) (![(1 : ℝ), (0 : ℝ)] : Fin 2 → ℝ) s *
        (∑ j : Fin 2, (![(0 : ℝ), (1 : ℝ)] : Fin 2 → ℝ) j * (fun (s : Fin 2) (j : Fin 2) => ![(1 : ℝ), ![(0 : ℝ), (2 : ℝ)] s] j) s j) ≤
      ∑ j : Fin 2, (![(0 : ℝ), (1 : ℝ)] : Fin 2 → ℝ) j * (![(1 : ℝ), (2 : ℝ)] : Fin 2 → ℝ) j := by
  have hk : Kkt (![(1 / 2 : ℝ), (1 / 2 : ℝ)] : Fin 2 → ℝ) (0 : ℝ) (fun (s : Fin 2) (j : Fin 2) => ![(1 : ℝ), ![(0 : ℝ), (2 : ℝ)] s] j)
        (1 : ℝ) (![(1 : ℝ), (2 : ℝ)] : Fin 2 → ℝ) (![(1 : ℝ), (0 : ℝ)] : Fin 2 → ℝ) := by
      refine ⟨fun j => by fin_cases j <;> norm_num,
        by norm_num [Fin.sum_univ_two],
        fun s => by fin_cases s <;> norm_num [W, Fin.sum_univ_two],
        fun j => by fin_cases j <;> norm_num [mrs, G, kw, pw, W, Fin.sum_univ_two],
        ?_⟩
      intro j hj
      fin_cases j
      · norm_num [mrs, G, kw, pw, W, Fin.sum_univ_two]
      · norm_num at hj
  exact long_bound hk (fun j => by fin_cases j <;> norm_num)

/-- NEGATIVE: the same household (same beliefs, payoffs, savings,
holdings, `δ = 0`, prices and `Kkt`, as in `long_bound_witness`),
but the short portfolio `a = ![0, -1]`, dropping the named
hypothesis `ha : ∀ j, 0 ≤ a j` of `long_bound`. Its kernel value
is `-1` while its cost is `-2`, so the conclusion of
`long_bound` fails: a short position in a project priced above
its kernel value is valued above its (negative) cost. -/
theorem long_bound_without_nonneg_portfolio_NEGATIVE :
    Kkt (![(1 / 2 : ℝ), (1 / 2 : ℝ)] : Fin 2 → ℝ) (0 : ℝ) (fun (s : Fin 2) (j : Fin 2) => ![(1 : ℝ), ![(0 : ℝ), (2 : ℝ)] s] j)
        (1 : ℝ) (![(1 : ℝ), (2 : ℝ)] : Fin 2 → ℝ) (![(1 : ℝ), (0 : ℝ)] : Fin 2 → ℝ) ∧
      ¬ (∀ (j : Fin 2), (0 : ℝ) ≤ (![(0 : ℝ), (-1 : ℝ)] : Fin 2 → ℝ) j) ∧
      ¬ (∑ s : Fin 2, φ (![(1 / 2 : ℝ), (1 / 2 : ℝ)] : Fin 2 → ℝ) (0 : ℝ) (fun (s : Fin 2) (j : Fin 2) => ![(1 : ℝ), ![(0 : ℝ), (2 : ℝ)] s] j) (1 : ℝ) (![(1 : ℝ), (0 : ℝ)] : Fin 2 → ℝ) s *
        (∑ j : Fin 2, (![(0 : ℝ), (-1 : ℝ)] : Fin 2 → ℝ) j * (fun (s : Fin 2) (j : Fin 2) => ![(1 : ℝ), ![(0 : ℝ), (2 : ℝ)] s] j) s j) ≤
      ∑ j : Fin 2, (![(0 : ℝ), (-1 : ℝ)] : Fin 2 → ℝ) j * (![(1 : ℝ), (2 : ℝ)] : Fin 2 → ℝ) j) := by
  have hk : Kkt (![(1 / 2 : ℝ), (1 / 2 : ℝ)] : Fin 2 → ℝ) (0 : ℝ) (fun (s : Fin 2) (j : Fin 2) => ![(1 : ℝ), ![(0 : ℝ), (2 : ℝ)] s] j)
        (1 : ℝ) (![(1 : ℝ), (2 : ℝ)] : Fin 2 → ℝ) (![(1 : ℝ), (0 : ℝ)] : Fin 2 → ℝ) := by
      refine ⟨fun j => by fin_cases j <;> norm_num,
        by norm_num [Fin.sum_univ_two],
        fun s => by fin_cases s <;> norm_num [W, Fin.sum_univ_two],
        fun j => by fin_cases j <;> norm_num [mrs, G, kw, pw, W, Fin.sum_univ_two],
        ?_⟩
      intro j hj
      fin_cases j
      · norm_num [mrs, G, kw, pw, W, Fin.sum_univ_two]
      · norm_num at hj
  refine ⟨hk, ?_, ?_⟩
  · intro ha
    have h1 := ha 1
    norm_num at h1
  · norm_num [φ, M, G, pw, W, Fin.sum_univ_two]

#print axioms CommonSpan.long_bound_witness
#print axioms CommonSpan.long_bound_without_nonneg_portfolio_NEGATIVE

end CommonSpan

end
