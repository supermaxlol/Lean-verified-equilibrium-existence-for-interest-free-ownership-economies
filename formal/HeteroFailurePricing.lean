import CrraOverlap

/-! Stage 602: how failure is priced with different beliefs, different risk aversions and incomplete markets.

Stages 595–599 give closed-form prices for correlated failure when households share beliefs and risk aversion.
Stages 516/524 (with storage, 601) give existence with different beliefs `π_h`, different relative risk aversions
`1 + δ_h` (`δ_h > −1`) and fewer projects than states, but no pricing formula. Here, for any household `h` at its
optimum (`CrraOverlap.Kkt`, the conditions satisfied in stage 524's equilibrium), write `W_s` for its wealth in state
`s` and define its pricing kernel

  `M_s = S · W_s^(−1−δ) / E_π[W^(−δ)]`.

(i)   `price_held`, `price_ge`: every project the household holds is priced at `E_π[M R_j]`; every other project at
      least that. So each price is the value under the pricing kernel of any of its holders.
(ii)  `price_storage`, `price_measure`: a project paying one in every state (stage 600 storage), if held, is priced at
      `E_π[M]`, and every held project at that price times its expected payoff under the household's risk-adjusted
      belief `Q_s = π_s M_s / E_π[M]`.
(iii) `worst_of_le`, `worst_overweight`: a state where every project pays least (in particular a joint-failure state,
      where storage pays one and every risky project nothing) is the household's worst state, its kernel is largest
      there, and `Q` gives it at least its believed probability: failure is priced at a premium by every holder,
      whatever its beliefs and risk aversion.
(iv)  `portfolio_discount`: the household's whole portfolio costs at most the storage price times its expected
      payoff, `S ≤ E_π[M] · E_π[W]` (Chebyshev: the kernel falls as wealth rises). With storage unit cost at least one
      (no fixed gain, stage 601) this is the aggregate discount of stages 595/598 for each household separately.

Status: PARTIAL. Integrated and compiled in the library. Closes the pricing part of "different beliefs with incomplete
markets and different γ across households" for correlated failure: each holder prices failure by its own kernel.
Not claimed: one common kernel across households (with incomplete markets the kernels differ off the span of the
projects), or that all households overweight the same states by the same amount. -/
noncomputable section
open scoped BigOperators
open Finset

namespace HeteroFailurePricing
open OverlapUniqueness CrraOverlap

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

/-- The household's pricing kernel. -/
def M (π : Sx → ℝ) (δ : ℝ) (R : Sx → J → ℝ) (S : ℝ) (u : J → ℝ) (s : Sx) : ℝ :=
  S * (pw δ (W R u s) / W R u s) / G π δ R u

theorem mrs_eq (π : Sx → ℝ) (δ : ℝ) (R : Sx → J → ℝ) (S : ℝ) (u : J → ℝ) (j : J) :
    mrs π δ R S u j = ∑ s, π s * M π δ R S u s * R s j := by
  unfold mrs kw M
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by ring

/-- (i) Held projects are priced by the kernel. -/
theorem price_held {π : Sx → ℝ} {δ : ℝ} {R : Sx → J → ℝ} {S : ℝ} {q u : J → ℝ} (hk : Kkt π δ R S q u)
    {j : J} (hj : 0 < u j) : q j = ∑ s, π s * M π δ R S u s * R s j := by
  rw [← mrs_eq]; exact (hk.foc_eq j hj).symm

/-- (i) Every project is priced at least at its kernel value. -/
theorem price_ge {π : Sx → ℝ} {δ : ℝ} {R : Sx → J → ℝ} {S : ℝ} {q u : J → ℝ} (hk : Kkt π δ R S q u) (j : J) :
    ∑ s, π s * M π δ R S u s * R s j ≤ q j := by
  rw [← mrs_eq]; exact hk.foc_le j

/-- (ii) Held storage is priced at the mean kernel. -/
theorem price_storage {π : Sx → ℝ} {δ : ℝ} {R : Sx → J → ℝ} {S : ℝ} {q u : J → ℝ} (hk : Kkt π δ R S q u)
    {k : J} (hR1 : ∀ s, R s k = 1) (hk0 : 0 < u k) : q k = ∑ s, π s * M π δ R S u s := by
  rw [price_held hk hk0]; simp [hR1]

theorem M_pos {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {δ : ℝ} {R : Sx → J → ℝ} {S : ℝ}
    (hS : 0 < S) {u : J → ℝ} (hW : ∀ s, 0 < W R u s) (s : Sx) : 0 < M π δ R S u s := by
  unfold M
  have := G_pos hπ hπ1 δ R u
  have : 0 < pw δ (W R u s) := Real.exp_pos _
  have := hW s
  positivity

/-- Risk-adjusted belief. -/
def Q (π : Sx → ℝ) (δ : ℝ) (R : Sx → J → ℝ) (S : ℝ) (u : J → ℝ) (s : Sx) : ℝ :=
  π s * M π δ R S u s / ∑ t, π t * M π δ R S u t

/-- (ii) Held projects: price = storage price × expected payoff under `Q`. -/
theorem price_measure {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {δ : ℝ} {R : Sx → J → ℝ} {S : ℝ}
    (hS : 0 < S) {q u : J → ℝ} (hk : Kkt π δ R S q u) {k : J} (hR1 : ∀ s, R s k = 1) (hk0 : 0 < u k)
    {j : J} (hj : 0 < u j) : q j = q k * ∑ s, Q π δ R S u s * R s j := by
  have hne : Nonempty Sx := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hπ1
  have hE : 0 < ∑ t, π t * M π δ R S u t :=
    sum_pos (fun t _ => mul_pos (hπ t) (M_pos hπ hπ1 hS hk.wpos t)) univ_nonempty
  rw [price_held hk hj, price_storage hk hR1 hk0]
  unfold Q
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  field_simp

/-- The kernel falls as wealth rises. -/
theorem M_anti {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {δ : ℝ} (hδ : -1 < δ)
    {R : Sx → J → ℝ} {S : ℝ} (hS : 0 < S) {u : J → ℝ} (hW : ∀ s, 0 < W R u s) {s t : Sx}
    (h : W R u s ≤ W R u t) : M π δ R S u t ≤ M π δ R S u s := by
  unfold M
  have hG := G_pos hπ hπ1 δ R u
  have e : ∀ x, 0 < x → pw δ x / x = x ^ (-δ - 1) := fun x hx => by
    rw [pw_rpow δ hx, Real.rpow_sub_one hx.ne']
  rw [e _ (hW s), e _ (hW t)]
  have := Real.rpow_le_rpow_of_nonpos (hW s) h (by linarith : -δ - 1 ≤ 0)
  have h2 := mul_le_mul_of_nonneg_left this hS.le
  exact div_le_div_of_nonneg_right h2 hG.le

omit [Fintype Sx] in
/-- (iii) A state where every project pays least is the worst state of every nonnegative holding. -/
theorem worst_of_le {R : Sx → J → ℝ} {u : J → ℝ} (hu : ∀ j, 0 ≤ u j) {s0 : Sx} (h : ∀ s j, R s0 j ≤ R s j)
    (s : Sx) : W R u s0 ≤ W R u s :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h s j) (hu j)

/-- (iii) The worst state is weighted at least at its believed probability by the household's pricing. -/
theorem worst_overweight {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {δ : ℝ} (hδ : -1 < δ)
    {R : Sx → J → ℝ} {S : ℝ} (hS : 0 < S) {q u : J → ℝ} (hk : Kkt π δ R S q u) {s0 : Sx}
    (hworst : ∀ s, W R u s0 ≤ W R u s) : π s0 ≤ Q π δ R S u s0 := by
  have hne : Nonempty Sx := ⟨s0⟩
  have hM := M_pos (δ := δ) (R := R) hπ hπ1 hS hk.wpos
  have hE : 0 < ∑ t, π t * M π δ R S u t := sum_pos (fun t _ => mul_pos (hπ t) (hM t)) univ_nonempty
  have hle : ∑ t, π t * M π δ R S u t ≤ M π δ R S u s0 := by
    calc ∑ t, π t * M π δ R S u t ≤ ∑ t, π t * M π δ R S u s0 :=
          sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (M_anti hπ hπ1 hδ hS hk.wpos (hworst t)) (hπ t).le
      _ = M π δ R S u s0 := by rw [← sum_mul, hπ1, one_mul]
  unfold Q
  rw [le_div_iff₀ hE]
  exact mul_le_mul_of_nonneg_left hle (hπ s0).le

/-- (iv) The portfolio costs at most the storage price times its expected payoff. -/
theorem portfolio_discount {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {δ : ℝ} (hδ : -1 < δ)
    {R : Sx → J → ℝ} {S : ℝ} (hS : 0 < S) {q u : J → ℝ} (hk : Kkt π δ R S q u) :
    S ≤ (∑ s, π s * M π δ R S u s) * ∑ s, π s * W R u s := by
  set Mk := M π δ R S u with hMk
  -- the budget equals the kernel value of the portfolio
  have hval : S = ∑ s, π s * Mk s * W R u s := by
    have hq : ∀ j, q j * u j = (∑ s, π s * Mk s * R s j) * u j := by
      intro j
      rcases (hk.nonneg j).eq_or_lt with h | h
      · rw [← h]; ring
      · rw [price_held hk h]
    rw [← hk.budget, sum_congr rfl fun j _ => hq j]
    unfold W
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun j _ => by ring
  have hpair : ∀ s t, (W R u s - W R u t) * (Mk s - Mk t) ≤ 0 := by
    intro s t
    rcases le_total (W R u s) (W R u t) with h | h
    · have := M_anti hπ hπ1 hδ hS hk.wpos h
      nlinarith
    · have := M_anti hπ hπ1 hδ hS hk.wpos h
      nlinarith
  have htot : ∑ s, ∑ t, π s * π t * ((W R u s - W R u t) * (Mk s - Mk t)) ≤ 0 :=
    sum_nonpos fun s _ => sum_nonpos fun t _ =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hπ s).le (hπ t).le) (hpair s t)
  have hid : ∑ s, ∑ t, π s * π t * ((W R u s - W R u t) * (Mk s - Mk t))
      = 2 * (∑ s, π s * Mk s * W R u s - (∑ s, π s * Mk s) * ∑ s, π s * W R u s) := by
    have ex : ∀ s t, π s * π t * ((W R u s - W R u t) * (Mk s - Mk t))
        = π t * (π s * Mk s * W R u s) + π s * (π t * Mk t * W R u t)
          - (π s * W R u s) * (π t * Mk t) - (π t * W R u t) * (π s * Mk s) := fun s t => by ring
    simp only [ex, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hπ1]
    ring
  rw [hid] at htot
  linarith

/-! ## Concrete witness and NEGATIVE

Two states with beliefs `![1/2, 1/2]`, two projects: storage
(index `0`, pays `1` in both states) and a risky project (index `1`,
pays `![0, 2]`, joint failure in state `0`). The household holds
`u = ![1, 1]` with savings `S = 1`, so wealth is `![1, 3]`. At
`δ = 0` its KKT prices are `q = ![2/3, 1/3]`. The NEGATIVE keeps
the same beliefs, payoffs, holdings and savings but takes
`δ = -2`, dropping the named hypothesis `hδ : -1 < δ` of
`worst_overweight`; its KKT prices are then `q = ![2/5, 3/5]`. -/

/-- Non-vacuity witness. The concrete household satisfies
`CrraOverlap.Kkt` at `δ = 0`, and `price_held`, `price_storage`,
`price_measure`, `worst_overweight` and `portfolio_discount` are
all applied by name. -/
theorem price_held_witness :
    ![2 / 3, 1 / 3] (1 : Fin 2)
        = ∑ s : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
          * M (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0
            (fun s j => ![1, ![(0 : ℝ), 2] s] j) 1 ![1, 1] s
          * (fun s j => ![1, ![(0 : ℝ), 2] s] j) s 1 ∧
      ![2 / 3, 1 / 3] (0 : Fin 2)
        = ∑ s : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
          * M (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0
            (fun s j => ![1, ![(0 : ℝ), 2] s] j) 1 ![1, 1] s ∧
      ![2 / 3, 1 / 3] (1 : Fin 2)
        = ![2 / 3, 1 / 3] (0 : Fin 2)
          * ∑ s : Fin 2, Q (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0
              (fun s j => ![1, ![(0 : ℝ), 2] s] j) 1 ![1, 1] s
            * (fun s j => ![1, ![(0 : ℝ), 2] s] j) s 1 ∧
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) (0 : Fin 2)
        ≤ Q (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0
            (fun s j => ![1, ![(0 : ℝ), 2] s] j) 1 ![1, 1] 0 ∧
      (1 : ℝ) ≤ (∑ s : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
          * M (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0
            (fun s j => ![1, ![(0 : ℝ), 2] s] j) 1 ![1, 1] s)
        * ∑ s : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
          * W (fun s j => ![1, ![(0 : ℝ), 2] s] j) ![1, 1] s := by
  have hπ : ∀ s : Fin 2, (0 : ℝ) < (![1 / 2, 1 / 2] : Fin 2 → ℝ) s :=
    fun s => by fin_cases s <;> norm_num
  have hπ1 : (∑ s : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) = 1  := by norm_num [Fin.sum_univ_two]
  have hk : Kkt (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0
      (fun s j => ![1, ![(0 : ℝ), 2] s] j) 1 ![2 / 3, 1 / 3] ![1, 1] := by
    refine ⟨fun j => by fin_cases j <;> norm_num,
      by simp [Fin.sum_univ_two]; norm_num,
      fun s => by fin_cases s <;> norm_num [W, Fin.sum_univ_two],
      fun j => by
        fin_cases j <;>
          norm_num [mrs, G, kw, pw, W, Fin.sum_univ_two],
      fun j hj => by
        fin_cases j <;>
          norm_num [mrs, G, kw, pw, W, Fin.sum_univ_two]⟩
  have hworst : ∀ s : Fin 2,
      W (fun s j => ![1, ![(0 : ℝ), 2] s] j) ![1, 1] 0
        ≤ W (fun s j => ![1, ![(0 : ℝ), 2] s] j) ![1, 1] s :=
    fun s => by fin_cases s <;> norm_num [W, Fin.sum_univ_two]
  exact ⟨price_held hk (by norm_num),
    price_storage hk (fun s => rfl) (by norm_num),
    price_measure hπ hπ1 one_pos hk (fun s => rfl) (by norm_num)
      (by norm_num),
    worst_overweight hπ hπ1 (by norm_num) one_pos hk hworst,
    portfolio_discount hπ hπ1 (by norm_num) one_pos hk⟩

/-- NEGATIVE. The same beliefs, payoffs, holdings and savings with
`δ = -2`, dropping the named hypothesis `hδ : -1 < δ` of
`worst_overweight`; the belief, savings, KKT (at the `δ = -2`
prices `q = ![2/5, 3/5]`) and worst-state hypotheses are retained.
The kernel is then `![1/5, 3/5]`, so `Q 0 = 1/4 < 1/2 = π 0`: the
worst state is underweighted, and the overweighting conclusion
fails. -/
theorem worst_overweight_hδ_drop_NEGATIVE :
    (∀ s : Fin 2, (0 : ℝ) < (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) ∧
      ((∑ s : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) = 1) ∧
      (0 : ℝ) < 1 ∧
      Kkt (![1 / 2, 1 / 2] : Fin 2 → ℝ) (-2)
        (fun s j => ![1, ![(0 : ℝ), 2] s] j) 1 ![2 / 5, 3 / 5] ![1, 1] ∧
      (∀ s : Fin 2,
        W (fun s j => ![1, ![(0 : ℝ), 2] s] j) ![1, 1] 0
          ≤ W (fun s j => ![1, ![(0 : ℝ), 2] s] j) ![1, 1] s) ∧
      ¬ (-1 : ℝ) < -2 ∧
      ¬ (![1 / 2, 1 / 2] : Fin 2 → ℝ) (0 : Fin 2)
        ≤ Q (![1 / 2, 1 / 2] : Fin 2 → ℝ) (-2)
            (fun s j => ![1, ![(0 : ℝ), 2] s] j) 1 ![1, 1] 0 := by
  have hpw : ∀ w : ℝ, 0 < w → pw (-2) w = w ^ 2 := by
    intro w hw
    rw [pw_rpow (-2) hw]
    norm_num [Real.rpow_two]
  have hW : ∀ s : Fin 2,
      W (fun s j => ![1, ![(0 : ℝ), 2] s] j) ![1, 1] s = ![1, 3] s :=
    fun s => by fin_cases s <;> norm_num [W, Fin.sum_univ_two]
  have hk : Kkt (![1 / 2, 1 / 2] : Fin 2 → ℝ) (-2)
      (fun s j => ![1, ![(0 : ℝ), 2] s] j) 1 ![2 / 5, 3 / 5] ![1, 1] := by
    refine ⟨fun j => by fin_cases j <;> norm_num,
      by simp [Fin.sum_univ_two]; norm_num,
      fun s => by rw [hW s]; fin_cases s <;> norm_num,
      fun j => by
        fin_cases j <;>
          simp only [mrs, G, kw, hW, Fin.sum_univ_two, Matrix.cons_val_zero ,
            Matrix.cons_val_one] <;>
          rw [hpw 1 one_pos, hpw 3 (by norm_num)] <;> norm_num,
      fun j hj => by
        fin_cases j <;>
          simp only [mrs, G, kw, hW, Fin.sum_univ_two, Matrix.cons_val_zero ,
            Matrix.cons_val_one] <;>
          rw [hpw 1 one_pos, hpw 3 (by norm_num)] <;> norm_num⟩
  have hQ : Q (![1 / 2, 1 / 2] : Fin 2 → ℝ) (-2)
      (fun s j => ![1, ![(0 : ℝ), 2] s] j) 1 ![1, 1] 0 = 1 / 4 := by
    unfold Q M G
    simp only [hW, Fin.sum_univ_two, Matrix.cons_val_zero ,
      Matrix.cons_val_one]
    rw [hpw 1 one_pos, hpw 3 (by norm_num)]
    norm_num
  refine ⟨fun s => by fin_cases s <;> norm_num, by norm_num [Fin.sum_univ_two], one_pos, hk,
    fun s => by rw [hW 0, hW s]; fin_cases s <;> norm_num,
    by norm_num, by rw [hQ]; norm_num⟩

end HeteroFailurePricing

end

#print axioms HeteroFailurePricing.price_held
#print axioms HeteroFailurePricing.price_measure
#print axioms HeteroFailurePricing.worst_overweight
#print axioms HeteroFailurePricing.portfolio_discount
#print axioms HeteroFailurePricing.price_held_witness
#print axioms HeteroFailurePricing.worst_overweight_hδ_drop_NEGATIVE
