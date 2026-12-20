import StatePrices

/-! Stage 555: state prices with more firms than states.

Stage 551 needs exactly as many firms as states. Here there are any number of firms `J`, of which some `b s`
(one per state) have linearly independent payoffs. Every other firm's payoff is then a combination of theirs.

(i) `replicates`: each firm's payoff is replicated by the basis firms with weights `c = Rb⁻¹ R_j`.
(ii) `prices_all`: under the law of one price (a firm costs what its replicating portfolio costs), every firm's
     price is `∑ s, p s R s j` with `p` the basis state prices.
(iii) `state_prices_all`: if moreover the basis firms admit no arbitrage, every `p s > 0` (stage 551 (iii)).

Status: PROVED under the law of one price and no arbitrage among the basis firms, both taken as hypotheses here; the law
of one price follows from no arbitrage when leftover cash has value, which stage 559 (`LawOnePrice`) shows from a household optimum. With fewer
independent payoffs than states (incomplete markets), state prices are not unique and this argument does not apply. -/
noncomputable section
open scoped BigOperators
open Matrix

namespace RedundantFirms
open SpannedPortfolio StatePrices

variable {Sx J : Type*} [Fintype Sx] [DecidableEq Sx] [Fintype J]

/-- Payoffs of the basis firms. -/
def Rb (R : Sx → J → ℝ) (b : Sx → J) : Matrix Sx Sx ℝ := fun s s' => R s (b s')

/-- Replicating weights for firm `j`. -/
def weights (R : Sx → J → ℝ) (b : Sx → J) (j : J) : Sx → ℝ := (Rb R b)⁻¹ *ᵥ fun s => R s j

omit [Fintype J] in
/-- (i) Basis firms replicate every firm. -/
theorem replicates {R : Sx → J → ℝ} {b : Sx → J} (hR : IsUnit (Rb R b).det) (j : J) (s : Sx) :
    R s j = ∑ s', R s (b s') * weights R b j s' := by
  have h : Rb R b *ᵥ weights R b j = fun s => R s j := by
    unfold weights; rw [mulVec_mulVec, mul_nonsing_inv _ hR, one_mulVec]
  have := congrFun h s
  rw [← this]
  simp [mulVec, dotProduct, Rb]

omit [Fintype J] in
/-- (ii) Under the law of one price, every firm is priced by the basis state prices. -/
theorem prices_all {R : Sx → J → ℝ} {b : Sx → J} (hR : IsUnit (Rb R b).det) {q : J → ℝ}
    (hlop : ∀ j (c : Sx → ℝ), (∀ s, R s j = ∑ s', R s (b s') * c s') → q j = ∑ s', q (b s') * c s')
    (j : J) : q j = ∑ s, sp (Rb R b) (q ∘ b) s * R s j := by
  rw [hlop j _ (replicates hR j)]
  have e1 : ∑ s', q (b s') * weights R b j s' = (q ∘ b) ⬝ᵥ weights R b j := rfl
  rw [e1, weights, dotProduct_mulVec]
  simp [sp, dotProduct, mul_comm]

omit [Fintype J] in
/-- (iii) With no arbitrage among the basis firms, the state prices are positive. -/
theorem state_prices_all {R : Sx → J → ℝ} {b : Sx → J} (hR : IsUnit (Rb R b).det) {q : J → ℝ}
    (hlop : ∀ j (c : Sx → ℝ), (∀ s, R s j = ∑ s', R s (b s') * c s') → q j = ∑ s', q (b s') * c s')
    (hna : NoArb (Rb R b) (q ∘ b)) :
    ∃ p : Sx → ℝ, (∀ s, 0 < p s) ∧ ∀ j, q j = ∑ s, p s * R s j :=
  ⟨sp (Rb R b) (q ∘ b), prices_pos hR hna, prices_all hR hlop⟩

/-- Concrete payoffs: firm `0` pays in state `0`, firm `1` in state `1`, firm `2` in both. -/
def witnessR (s : Fin 2) (j : Fin 3) : ℝ := ![![1, 0, 1], ![0, 1, 1]] s j

theorem witnessR_det : IsUnit (Rb witnessR ![0, 1]).det := by
  norm_num [Rb, witnessR, Matrix.det_fin_two]

theorem witness_no_arb {q : Fin 3 → ℝ} (hq0 : q 0 = 1 / 2) (hq1 : q 1 = 1 / 3) :
    NoArb (Rb witnessR ![0, 1]) (q ∘ ![0, 1]) := by
  intro v hnn hpos
  obtain ⟨s, hs⟩ := hpos
  have hpay : ∀ s, pay (Rb witnessR ![0, 1]) v s = v s := by
    intro s
    fin_cases s <;> simp [pay, Rb, witnessR, Fin.sum_univ_two]
  simp only [hpay] at hnn hs
  simp only [Fin.sum_univ_two, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [hq0, hq1]
  fin_cases s
  · change 0 < v 0 at hs; linarith [hnn 0, hnn 1]
  · change 0 < v 1 at hs; linarith [hnn 0, hnn 1]

/-- Witness for `state_prices_all`: payoffs `witnessR`, basis firms `![0, 1]`, prices
`![1 / 2, 1 / 3, 5 / 6]`; the law of one price and no arbitrage among the basis firms
are checked and the headline applied. -/
theorem state_prices_all_witness :
    ∃ p : Fin 2 → ℝ, (∀ s, 0 < p s) ∧
      ∀ j, (![1 / 2, 1 / 3, 5 / 6] : Fin 3 → ℝ) j = ∑ s, p s * witnessR s j := by
  refine state_prices_all (R := witnessR) (b := ![0, 1]) (q := ![1 / 2, 1 / 3, 5 / 6])
    witnessR_det ?_ (witness_no_arb (by norm_num) (by norm_num))
  intro j c hc
  have h0 := hc 0
  have h1 := hc 1
  fin_cases j <;>
    simp [witnessR, Fin.sum_univ_two] at h0 h1 ⊢ <;> linarith

/-- NEGATIVE for `state_prices_all`, dropping the named hypothesis `hlop` (law of
one price) in the same model with the redundant firm repriced at `2`: basis no
arbitrage still holds, replication of firm `2` by `![1, 1]` is not priced, and no
positive state prices price all three firms. -/
theorem state_prices_all_NEGATIVE :
    ¬ (∀ j (c : Fin 2 → ℝ), (∀ s, witnessR s j = ∑ s', witnessR s (![0, 1] s') * c s') →
        (![1 / 2, 1 / 3, 2] : Fin 3 → ℝ) j = ∑ s', (![1 / 2, 1 / 3, 2] : Fin 3 → ℝ) (![0, 1] s') * c s') ∧
      ¬ ∃ p : Fin 2 → ℝ, (∀ s, 0 < p s) ∧
        ∀ j, (![1 / 2, 1 / 3, 2] : Fin 3 → ℝ) j = ∑ s, p s * witnessR s j := by
  constructor
  · intro hlop
    have h := hlop 2 ![1, 1] (by
      intro s
      fin_cases s <;> norm_num [witnessR, Fin.sum_univ_two])
    norm_num [Fin.sum_univ_two] at h
  · rintro ⟨p, -, hj⟩
    have h0 := hj 0
    have h1 := hj 1
    have h2 := hj 2
    simp [witnessR, Fin.sum_univ_two] at h0 h1 h2
    linarith

end RedundantFirms

end

#print axioms RedundantFirms.replicates
#print axioms RedundantFirms.prices_all
#print axioms RedundantFirms.state_prices_all
#print axioms RedundantFirms.state_prices_all_witness
#print axioms RedundantFirms.state_prices_all_NEGATIVE
