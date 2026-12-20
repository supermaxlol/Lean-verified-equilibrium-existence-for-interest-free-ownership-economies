import UnequalSaving
import CrraCycle

/-! Stage 510: the recurring cycle with a foreseen pool.

Common beliefs. `E : Economy Sx J Unit` gives projects, payoffs, beliefs and the pooling rate `τ = E.τ > 0`;
its saving rate and surplus share are not used. A period starts with savings `S_h ≥ 0` with positive
total `A`. The market portfolio is the one-household equilibrium at savings `A`, and household `h` holds the
fraction `S_h/A` of every issue. Portfolio payoffs are pooled at rate `τ`; founders' surplus is paid in fixed
shares. Each household then saves the stage-509 amount, foreseeing the pool in the next period.

(i) `shares_clear`, `income_foreseen`: the fractions clear the market, and the pooled part of income is exactly
    what stage 503 says the household foresaw.
(ii) `wstep_exists`, `wstep_good`, `wstep_unique`: exactly one next state, again nonnegative with positive total.
(iii) `wpath_exists_unique`: exactly one path for each sequence of realised states.
(iv) `waccounts`: resource accounts.
(v) `wplan_optimal`: at every step, each household's consumption, saving and portfolio is optimal among
     affordable plans given the others' savings, including households that save nothing.

Limits: common beliefs; next period's surplus share is not foreseen; utility looks one period ahead; the
rate is given, not voted, and taken as independent of own plans. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace ForeseenCycle
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle InvestmentGrowth ForeseenPool
  UnequalSaving

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Income after the pool. -/
def winc (E : Economy Sx J Unit) (ς : Hh → ℝ) (S : Hh → ℝ) (q : J → ℝ) (u : Unit → J → ℝ) (s : Sx)
    (h : Hh) : ℝ :=
  ((1 - E.τ) * S h + E.τ * ((∑ k, S k) / Fintype.card Hh)) * (W E.R (u ()) s / ∑ k, S k)
    + ς h * surplus E q u

/-- One period. -/
def WStep (E : Economy Sx J Unit) (ς γ : Hh → ℝ) (S : Hh → ℝ) (s : Sx) (S' : Hh → ℝ) : Prop :=
  ∃ q u, Eqm E (fun _ => ∑ k, S k) q u ∧
    (∀ h, S' h = best E.τ (Fintype.card Hh) (γ h) (winc E ς S q u s h) (∑ k, S' k)) ∧
    0 < ∑ k, S' k

/-- Admissible states. -/
def Good (S : Hh → ℝ) : Prop := (∀ h, 0 ≤ S h) ∧ 0 < ∑ h, S h

/-- (i) The fractions clear the market. -/
theorem shares_clear {E : Economy Sx J Unit} {S : Hh → ℝ} (hA : 0 < ∑ h, S h) {q : J → ℝ}
    {u : Unit → J → ℝ} (e : Eqm E (fun _ => ∑ k, S k) q u) (j : J) :
    ∑ h, S h / (∑ k, S k) * u () j = supplyC (E.θ j) (E.K j) (E.c j) (q j) := by
  have h1 := e.clears j
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  rw [← Finset.sum_mul, ← Finset.sum_div, div_self hA.ne', one_mul]
  exact h1

/-- (i) The pooled part of income is what was foreseen. -/
theorem income_foreseen [Nonempty Hh] (E : Economy Sx J Unit) (ς : Hh → ℝ) {S : Hh → ℝ}
    (hA : 0 < ∑ h, S h) (q : J → ℝ) (u : Unit → J → ℝ) (s : Sx) (h : Hh) :
    winc E ς S q u s h
      = foreseen E.R (u ()) (∑ k, S k) E.τ (Fintype.card Hh) (∑ k, S k - S h)
          (fun j => S h / (∑ k, S k) * u () j) s + ς h * surplus E q u := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [pooled_payoff E.R (u ()) hA.ne' E.τ hN]
  rfl

theorem winc_pos [Nonempty Hh] {E : Economy Sx J Unit} (hτ : 0 < E.τ) {ς : Hh → ℝ}
    (hς : ∀ h, 0 ≤ ς h) {S : Hh → ℝ} (hS : Good S) {q : J → ℝ} {u : Unit → J → ℝ}
    (e : Eqm E (fun _ => ∑ k, S k) q u) (s : Sx) (h : Hh) : 0 < winc E ς S q u s h := by
  have hN : (0 : ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  have h1 : 0 < (1 - E.τ) * S h + E.τ * ((∑ k, S k) / Fintype.card Hh) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 E.hτ1) (hS.1 h))
      (mul_pos hτ (div_pos hS.2 hN))
  exact add_pos_of_pos_of_nonneg (mul_pos h1 (div_pos ((e.kelly ()).wpos s) hS.2))
    (mul_nonneg (hς h) (surplus_nonneg E e))

/-- (ii) A next state exists. -/
theorem wstep_exists [Nonempty Hh] {E : Economy Sx J Unit} (hτ : 0 < E.τ) {ς γ : Hh → ℝ}
    (hς : ∀ h, 0 ≤ ς h) (hγ : ∀ h, 0 < γ h) {S : Hh → ℝ} (hS : Good S) (s : Sx) :
    ∃ S', WStep E ς γ S s S' := by
  have hN1 : (1 : ℝ) ≤ Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  obtain ⟨q, u, e⟩ := sel_exists (S := fun _ : Unit => ∑ k, S k) E.hθ E.hc E.hK
    (fun _ => hS.2) E.hπ E.hπ1 E.hR E.hcov E.hpay
  obtain ⟨S', h1, h2, _⟩ := profile_exists ⟨E.hτ0, E.hτ1⟩ hN1 hγ
    (fun h => winc_pos hτ hς hS e s h)
  exact ⟨S', q, u, e, h1, h2⟩

/-- (ii) Admissibility is preserved. -/
theorem wstep_good {E : Economy Sx J Unit} {ς γ : Hh → ℝ} {S S' : Hh → ℝ} {s : Sx}
    (h : WStep E ς γ S s S') : Good S' := by
  obtain ⟨q, u, _, h1, h2⟩ := h
  exact ⟨fun k => by rw [h1 k]; exact best_nonneg _ _ _ _ _, h2⟩

/-- (ii) The next state is unique. -/
theorem wstep_unique [Nonempty Hh] {E : Economy Sx J Unit} {ς γ : Hh → ℝ} (hγ : ∀ h, 0 < γ h)
    {S : Hh → ℝ} (hS : Good S) {s : Sx} {S1 S2 : Hh → ℝ} (h1 : WStep E ς γ S s S1)
    (h2 : WStep E ς γ S s S2) : S1 = S2 := by
  have hN1 : (1 : ℝ) ≤ Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  obtain ⟨q, u, e, a1, _⟩ := h1
  obtain ⟨q', u', e', a2, _⟩ := h2
  obtain ⟨hW, hX, hq⟩ := sel_unique E.hθ (fun _ => hS.2) E.hπ E.hπ1 e e'
  have hsur : surplus E q u = surplus E q' u' := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold realCost
    rw [← hX j]
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun h (_ : h ∈ Finset.univ) =>
      (e.kelly h).nonneg j) with h0 | h0
    · rw [← h0]; ring
    · rw [hq j h0]
  have hinc : ∀ h, winc E ς S q' u' s h = winc E ς S q u s h := fun h => by
    unfold winc; rw [hW () s, hsur]
  simp only [hinc] at a2
  exact profile_unique ⟨E.hτ0, E.hτ1⟩ hN1 hγ a1 a2

/-- (iii) Exactly one path. -/
theorem wpath_exists_unique [Nonempty Hh] {E : Economy Sx J Unit} (hτ : 0 < E.τ) {ς γ : Hh → ℝ}
    (hς : ∀ h, 0 ≤ ς h) (hγ : ∀ h, 0 < γ h) {S0 : Hh → ℝ} (hS0 : Good S0) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, WStep E ς γ (S t) (ω t) (S (t + 1))) ∧
      (∀ t, Good (S t)) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, WStep E ς γ (T t) (ω t) (T (t + 1))) → T = S :=
  CrraCycle.path_of (fun _ hS s => wstep_exists hτ hς hγ hS s) (fun _ _ _ _ h => wstep_good h)
    (fun _ _ _ _ hS h1 h2 => wstep_unique hγ hS h1 h2) hS0 ω

/-- (iv) Resource accounts. -/
theorem waccounts [Nonempty Hh] {E : Economy Sx J Unit} {ς : Hh → ℝ} (hς1 : ∑ h, ς h = 1)
    {S : Hh → ℝ} (hA : 0 < ∑ h, S h) {q : J → ℝ} {u : Unit → J → ℝ}
    (e : Eqm E (fun _ => ∑ k, S k) q u) (s : Sx) :
    ∑ h, winc E ς S q u s h + ∑ j, realCost E u j = W E.R (u ()) s + ∑ h, S h := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∑ h, ((1 - E.τ) * S h + E.τ * ((∑ k, S k) / Fintype.card Hh)) = ∑ h, S h := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
    ring
  have h2 : surplus E q u + ∑ j, realCost E u j = ∑ h, S h := by
    have hsp := spending E e
    simp only [Finset.univ_unique, Finset.sum_singleton] at hsp
    unfold surplus
    rw [Finset.sum_sub_distrib]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    linarith
  unfold winc
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h1, hς1, one_mul,
    mul_div_cancel₀ _ hA.ne']
  linarith

/-- (v) Plans are optimal along the cycle. -/
theorem wplan_optimal [Nonempty Hh] {E : Economy Sx J Unit} (hτ : 0 < E.τ) {ς γ : Hh → ℝ}
    (hς : ∀ h, 0 ≤ ς h) (hγ : ∀ h, 0 < γ h) {S S' : Hh → ℝ} (hS : Good S) (hS' : Good S')
    {s : Sx} {q : J → ℝ} {u : Unit → J → ℝ} (e : Eqm E (fun _ => ∑ k, S k) q u)
    (hsav : ∀ h, S' h = best E.τ (Fintype.card Hh) (γ h) (winc E ς S q u s h) (∑ k, S' k))
    {q' : J → ℝ} {u' : Unit → J → ℝ} (e' : Eqm E (fun _ => ∑ k, S' k) q' u') (h : Hh) {c : ℝ}
    {v : J → ℝ} (hc : 0 < c) (hv : ∀ j, 0 ≤ v j) (hb : c + ∑ j, q' j * v j ≤ winc E ς S q u s h)
    (hpos : ∀ t, 0 < foreseen E.R (u' ()) (∑ k, S' k) E.τ (Fintype.card Hh)
      (∑ k, S' k - S' h) v t)
    (hT : 0 < keep E.τ (Fintype.card Hh) * (∑ j, q' j * v j)
      + E.τ / Fintype.card Hh * (∑ k, S' k - S' h)) :
    Real.log c + γ h * ∑ t, E.π () t * Real.log (foreseen E.R (u' ()) (∑ k, S' k) E.τ
        (Fintype.card Hh) (∑ k, S' k - S' h) v t)
      ≤ Real.log (winc E ς S q u s h - S' h)
        + γ h * ∑ t, E.π () t * Real.log (foreseen E.R (u' ()) (∑ k, S' k) E.τ
        (Fintype.card Hh) (∑ k, S' k - S' h) (fun j => S' h / (∑ k, S' k) * u' () j) t) := by
  have hN1 : (1 : ℝ) ≤ Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  exact plan_optimal (fun t => (E.hπ () t).le) (E.hπ1 ()) hS'.2 (e'.kelly ())
    (fun j => (e'.price_pos j).le) ⟨E.hτ0, E.hτ1⟩ hN1 (hγ h) (winc_pos hτ hς hS e s h)
    (Finset.single_le_sum (f := S') (fun k _ => hS'.1 k) (Finset.mem_univ h)) (hsav h) hc hv hb
    hpos hT


/-- Concrete economy for the witness/NEGATIVE pair below: one state, one
project (`θ = K = ![1]`, `c = ![0]`, payoff `![![2]]`), beliefs `![1]`,
surplus share `1`, saving rate and bound `1 / 2`, pooling rate `1 / 2`. -/
def foreseenWitnessEconomy : Economy (Fin 1) (Fin 1) (Unit) where
  θ := ![1]
  K := ![1]
  c := ![0]
  R := ![![2]]
  π := fun _ => ![1]
  ς := fun _ => 1
  β := fun _ => 1 / 2
  τ := 1 / 2
  b := 1 / 2
  hθ := fun j => by fin_cases j <;> norm_num
  hK := fun j => by fin_cases j <;> norm_num
  hc := fun j => by fin_cases j <;> norm_num
  hR := fun s j => by fin_cases s <;> fin_cases j <;> norm_num
  hcov := fun s => by fin_cases s <;> exact ⟨0, by norm_num⟩
  hpay := fun j => by fin_cases j <;> exact ⟨0, by norm_num⟩
  hπ := fun _ s => by fin_cases s <;> norm_num
  hπ1 := fun _ => by norm_num [Fin.sum_univ_one]
  hς := fun _ => by norm_num
  hς1 := by simp [Fin.sum_univ_one]
  hβ := fun _ => by norm_num
  hβb := fun _ => le_rfl
  hτ0 := by norm_num
  hτ1 := by norm_num

/-- Witness for `wstep_exists`: `foreseenWitnessEconomy` (pooling rate
`τ = 1 / 2`), two households with surplus shares `ς = ![1/2, 1/2]`,
weights `γ = ![1, 2]`, admissible savings `S = ![2, 2]` and state `0`;
every hypothesis is checked and `wstep_exists` is applied. -/
theorem wstep_exists_witness :
    0 < foreseenWitnessEconomy.τ ∧
      (∀ h, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) h) ∧
      (∀ h, 0 < (![1, 2] : Fin 2 → ℝ) h) ∧
      Good (![2, 2] : Fin 2 → ℝ) ∧
      ∃ S' : Fin 2 → ℝ, WStep foreseenWitnessEconomy
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ)
        (![2, 2] : Fin 2 → ℝ) 0 S' := by
  have hτ : 0 < foreseenWitnessEconomy.τ := by norm_num [foreseenWitnessEconomy]
  have hς : ∀ h, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) h :=
    fun h => by fin_cases h <;> norm_num
  have hγ : ∀ h, 0 < (![1, 2] : Fin 2 → ℝ) h :=
    fun h => by fin_cases h <;> norm_num
  have hS : Good (![2, 2] : Fin 2 → ℝ) :=
    ⟨fun h => by fin_cases h <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  exact ⟨hτ, hς, hγ, hS, wstep_exists hτ hς hγ hS 0⟩

/-- NEGATIVE for `wstep_exists`: same economy, `ς`, `γ` and state,
with the named hypothesis `hS` (admissible savings, `Good S`) dropped
at `S = ![-2, -2]`, whose total is `-4`. No foreseen-pool step exists:
its one-household equilibrium budget would spend `-4` at positive
prices on nonnegative holdings. -/
theorem wstep_exists_NEGATIVE :
    0 < foreseenWitnessEconomy.τ ∧
      (∀ h, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) h) ∧
      (∀ h, 0 < (![1, 2] : Fin 2 → ℝ) h) ∧
      ¬ Good (![-2, -2] : Fin 2 → ℝ) ∧
      ¬ ∃ S' : Fin 2 → ℝ, WStep foreseenWitnessEconomy
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ)
        (![-2, -2] : Fin 2 → ℝ) 0 S' := by
  refine ⟨by norm_num [foreseenWitnessEconomy],
    fun h => by fin_cases h <;> norm_num,
    fun h => by fin_cases h <;> norm_num,
    fun h => by have h2 := h.2; norm_num [Fin.sum_univ_two] at h2,
    fun h => ?_⟩
  obtain ⟨S', q, u, e, -, -⟩ := h
  have hbudget := (e.kelly ()).budget
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at hbudget
  have hnn : 0 ≤ ∑ j, q j * u () j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (e.price_pos j).le ((e.kelly ()).nonneg j)
  linarith

end ForeseenCycle

end

#print axioms ForeseenCycle.shares_clear
#print axioms ForeseenCycle.income_foreseen
#print axioms ForeseenCycle.wstep_exists
#print axioms ForeseenCycle.wstep_good
#print axioms ForeseenCycle.wstep_unique
#print axioms ForeseenCycle.wpath_exists_unique
#print axioms ForeseenCycle.waccounts
#print axioms ForeseenCycle.wplan_optimal
#print axioms ForeseenCycle.wstep_exists_witness
#print axioms ForeseenCycle.wstep_exists_NEGATIVE
