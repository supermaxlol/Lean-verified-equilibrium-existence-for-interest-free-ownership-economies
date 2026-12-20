import RedundantFirms

/-! Stage 559: the law of one price from a household optimum.

Stage 555 assumes the law of one price. Here a household values final payoffs and leftover cash, more of either being
strictly better, and chooses firm shares within its budget. If it is at an optimum at prices `q`:

(i) `zero_cost`: every portfolio with zero payoff in every state costs zero.
(ii) `lop`: a firm costs exactly what its replicating portfolio of basis firms costs (the hypothesis of stage 555).
(iii) `no_arb`: there is no arbitrage (stage 551's `NoArb`).
(iv) `prices_from_optimum`: so with one independent basis firm per state, positive state prices price every firm.

Status: PROVED. Leftover cash is held at no interest. The household is a price-taker with a budget `W`. -/
noncomputable section
open scoped BigOperators
open Matrix

namespace LawOnePrice
open SpannedPortfolio StatePrices RedundantFirms

variable {Sx J : Type*} [Fintype Sx] [DecidableEq Sx] [Fintype J] [DecidableEq J]

/-- Cost of a portfolio. -/
def cost (q v : J → ℝ) : ℝ := ∑ j, q j * v j

/-- At an optimum: preferences strictly increasing in payoffs and cash. -/
structure Opt (R : Sx → J → ℝ) (q : J → ℝ) (W : ℝ) (v₀ : J → ℝ) (U : (Sx → ℝ) → ℝ → ℝ) : Prop where
  budget : cost q v₀ ≤ W
  mono : ∀ x y : Sx → ℝ, ∀ m m' : ℝ, (∀ s, x s ≤ y s) → m ≤ m' → ((∃ s, x s < y s) ∨ m < m') →
    U x m < U y m'
  best : ∀ v, cost q v ≤ W → U (pay R v) (W - cost q v) ≤ U (pay R v₀) (W - cost q v₀)

omit [Fintype Sx] [DecidableEq Sx] [DecidableEq J] in
theorem pay_add (R : Sx → J → ℝ) (v w : J → ℝ) (s : Sx) : pay R (v + w) s = pay R v s + pay R w s := by
  simp [pay, mul_add, Finset.sum_add_distrib]

omit [Fintype Sx] [DecidableEq Sx] [DecidableEq J] in
theorem pay_sub (R : Sx → J → ℝ) (v w : J → ℝ) (s : Sx) : pay R (v - w) s = pay R v s - pay R w s := by
  simp [pay, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq J] in
theorem cost_add (q v w : J → ℝ) : cost q (v + w) = cost q v + cost q w := by
  simp [cost, mul_add, Finset.sum_add_distrib]

omit [DecidableEq J] in
theorem cost_sub (q v w : J → ℝ) : cost q (v - w) = cost q v - cost q w := by
  simp [cost, mul_sub, Finset.sum_sub_distrib]

variable {R : Sx → J → ℝ} {q : J → ℝ} {W : ℝ} {v₀ : J → ℝ} {U : (Sx → ℝ) → ℝ → ℝ}

omit [Fintype Sx] [DecidableEq Sx] [DecidableEq J] in
/-- (i) Zero payoff, zero cost. -/
theorem zero_cost (o : Opt R q W v₀ U) {v : J → ℝ} (hv : ∀ s, pay R v s = 0) : cost q v = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb : cost q (v₀ + v) ≤ W := by rw [cost_add]; linarith [o.budget]
    have := o.mono (pay R v₀) (pay R (v₀ + v)) (W - cost q v₀) (W - cost q (v₀ + v))
      (fun s => by rw [pay_add, hv]; simp) (by rw [cost_add]; linarith) (Or.inr (by rw [cost_add]; linarith))
    exact absurd (o.best _ hb) (not_le.2 this)
  · have hb : cost q (v₀ - v) ≤ W := by rw [cost_sub]; linarith [o.budget]
    have := o.mono (pay R v₀) (pay R (v₀ - v)) (W - cost q v₀) (W - cost q (v₀ - v))
      (fun s => by rw [pay_sub, hv]; simp) (by rw [cost_sub]; linarith) (Or.inr (by rw [cost_sub]; linarith))
    exact absurd (o.best _ hb) (not_le.2 this)

/-- Long firm `j`, short its replicating portfolio. -/
def hedge (b : Sx → J) (j : J) (c : Sx → ℝ) : J → ℝ :=
  fun j' => (if j' = j then 1 else 0) - ∑ s', if j' = b s' then c s' else 0

omit [DecidableEq Sx] in
theorem hedge_pay (b : Sx → J) (j : J) (c : Sx → ℝ) (s : Sx) :
    pay R (hedge b j c) s = R s j - ∑ s', R s (b s') * c s' := by
  simp only [pay, hedge, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']

omit [DecidableEq Sx] in
theorem hedge_cost (b : Sx → J) (j : J) (c : Sx → ℝ) :
    cost q (hedge b j c) = q j - ∑ s', q (b s') * c s' := by
  simp only [cost, hedge, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']

omit [DecidableEq Sx] in
/-- (ii) The law of one price. -/
theorem lop (o : Opt R q W v₀ U) (b : Sx → J) (j : J) (c : Sx → ℝ)
    (hc : ∀ s, R s j = ∑ s', R s (b s') * c s') : q j = ∑ s', q (b s') * c s' := by
  have := zero_cost o (v := hedge b j c) fun s => by rw [hedge_pay, hc, sub_self]
  rw [hedge_cost] at this
  linarith

omit [Fintype Sx] [DecidableEq Sx] [DecidableEq J] in
/-- (iii) No arbitrage. -/
theorem no_arb (o : Opt R q W v₀ U) {v : J → ℝ} (hnn : ∀ s, 0 ≤ pay R v s)
    (hpos : ∃ s, 0 < pay R v s) : 0 < cost q v := by
  by_contra hc
  push Not at hc
  obtain ⟨s, hs⟩ := hpos
  have hb : cost q (v₀ + v) ≤ W := by rw [cost_add]; linarith [o.budget]
  have := o.mono (pay R v₀) (pay R (v₀ + v)) (W - cost q v₀) (W - cost q (v₀ + v))
    (fun t => by rw [pay_add]; linarith [hnn t]) (by rw [cost_add]; linarith)
    (Or.inl ⟨s, by rw [pay_add]; linarith⟩)
  exact absurd (o.best _ hb) (not_le.2 this)

/-- (iv) State prices from an optimum, any number of firms. -/
theorem prices_from_optimum (o : Opt R q W v₀ U) {b : Sx → J} (hR : IsUnit (Rb R b).det) :
    ∃ p : Sx → ℝ, (∀ s, 0 < p s) ∧ ∀ j, q j = ∑ s, p s * R s j := by
  refine state_prices_all hR (fun j c hc => lop o b j c hc) ?_
  intro v hnn hpos
  -- a basis portfolio `v` is the firm portfolio placing `v s` on firm `b s`
  let V : J → ℝ := fun j' => ∑ s', if j' = b s' then v s' else 0
  have hpay : ∀ s, pay (Rb R b) v s = pay R V s := fun s => by
    simp only [pay, Rb, V, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]; simp [Finset.sum_ite_eq']
  have hcost : ∑ j, (q ∘ b) j * v j = cost q V := by
    simp only [cost, V, Finset.mul_sum, mul_ite, mul_zero, Function.comp]
    rw [Finset.sum_comm]; simp [Finset.sum_ite_eq']
  rw [hcost]
  exact no_arb o (fun s => hpay s ▸ hnn s) (let ⟨s, hs⟩ := hpos; ⟨s, hpay s ▸ hs⟩)

/-- Concrete payoffs: firm `0` pays in state `0`, firm `1` in state `1`, firm `2` in both. -/
def witnessR (s : Fin 2) (j : Fin 3) : ℝ := ![![1, 0, 1], ![0, 1, 1]] s j

/-- Concrete utility over payoffs and leftover cash, weights `1 / 2`, `1 / 3`, `1`. -/
def witnessU (x : Fin 2 → ℝ) (m : ℝ) : ℝ := x 0 / 2 + x 1 / 3 + m

theorem witnessU_mono : ∀ x y : Fin 2 → ℝ, ∀ m m' : ℝ, (∀ s, x s ≤ y s) → m ≤ m' →
    ((∃ s, x s < y s) ∨ m < m') → witnessU x m < witnessU y m' := by
  intro x y m m' hxy hm hlt
  simp only [witnessU]
  rcases hlt with ⟨s, hs⟩ | hs
  · have hs01 : s = 0 ∨ s = 1 := by
      fin_cases s
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hs01 with rfl | rfl <;> linarith [hxy 0, hxy 1]
  · linarith [hxy 0, hxy 1]

theorem witness_opt : Opt witnessR ![1 / 2, 1 / 3, 5 / 6] 1 0 witnessU := by
  refine ⟨?_, witnessU_mono, ?_⟩
  · simp [cost]
  · intro v hv
    simp only [witnessU, cost, pay, witnessR, Fin.sum_univ_three] at hv ⊢
    norm_num at hv ⊢
    linarith

/-- Witness for `prices_from_optimum`: payoffs `witnessR`, prices
`![1 / 2, 1 / 3, 5 / 6]`, budget `1`, zero holding optimal for `witnessU`, basis
firms `![0, 1]`; positive state prices price every firm. -/
theorem prices_from_optimum_witness :
    ∃ p : Fin 2 → ℝ, (∀ s, 0 < p s) ∧
      ∀ j, (![1 / 2, 1 / 3, 5 / 6] : Fin 3 → ℝ) j = ∑ s, p s * witnessR s j := by
  refine prices_from_optimum witness_opt (b := ![0, 1]) ?_
  norm_num [Rb, witnessR, Matrix.det_fin_two]

/-- NEGATIVE for `prices_from_optimum`, dropping the named hypothesis `best`
(the holding is optimal) in the same model with the redundant firm repriced at
`2`: budget and monotonicity still hold, shorting the redundant firm beats the
zero holding, and no positive state prices price all three firms. -/
theorem prices_from_optimum_NEGATIVE :
    cost ![1 / 2, 1 / 3, 2] (0 : Fin 3 → ℝ) ≤ 1 ∧
      ¬ (∀ v, cost ![1 / 2, 1 / 3, 2] v ≤ 1 →
        witnessU (pay witnessR v) (1 - cost ![1 / 2, 1 / 3, 2] v)
          ≤ witnessU (pay witnessR 0) (1 - cost ![1 / 2, 1 / 3, 2] 0)) ∧
      ¬ ∃ p : Fin 2 → ℝ, (∀ s, 0 < p s) ∧
        ∀ j, (![1 / 2, 1 / 3, 2] : Fin 3 → ℝ) j = ∑ s, p s * witnessR s j := by
  refine ⟨by simp [cost], ?_, ?_⟩
  · intro hbest
    have h := hbest ![0, 0, -1] (by norm_num [cost, Fin.sum_univ_three])
    norm_num [witnessU, cost, pay, witnessR, Fin.sum_univ_two, Fin.sum_univ_three] at h
  · rintro ⟨p, -, hj⟩
    have h0 := hj 0
    have h1 := hj 1
    have h2 := hj 2
    simp [witnessR, Fin.sum_univ_two] at h0 h1 h2
    linarith

end LawOnePrice

end

#print axioms LawOnePrice.zero_cost
#print axioms LawOnePrice.lop
#print axioms LawOnePrice.no_arb
#print axioms LawOnePrice.prices_from_optimum
#print axioms LawOnePrice.prices_from_optimum_witness
#print axioms LawOnePrice.prices_from_optimum_NEGATIVE
