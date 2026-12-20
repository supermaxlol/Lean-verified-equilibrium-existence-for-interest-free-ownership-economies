import StatePrices

/-! Stage 643: positive state prices at a household optimum with incomplete markets, for ANY smooth
increasing utility.

Stage 551 derived stage 544's price form `q j = ∑ s p s R s j`, `p > 0`, by inverting `R` (as many firms as states)
and said the incomplete case "fails in general". That is true of UNIQUENESS of `p` but not of existence: stage 371
(`MultiAssetGEI.state_prices`, accepted) already derives positive state prices at any optimum with any payoffs, for
CRRA utility. This stage is a modest extension of 371, not a new closure:
- any differentiable utility with `u' > 0` (not only CRRA);
- optimality only among portfolios in a neighbourhood `Adm` of `v⋆` (covers a short-sale ban with `v⋆ ≫ 0`);
- a positive budget `w > 0` in place of 371's positively priced nonnegative asset;
- stated in 544/551's notation (`SpannedPortfolio.pay`), so it plugs into 544 (i)–(ii) directly.

Household: beliefs `π s > 0`, a differentiable strictly increasing period utility `u` (`u' > 0` on `(0, ∞)`; log
and every CRRA qualify), expected utility `EU v = ∑ s π s u (pay R v s)`, budget `∑ j q j v j ≤ w`, `w > 0`.
Suppose `v⋆` exhausts the budget, has positive payoff in every state, and is optimal among the portfolios in some
neighbourhood `Adm` of `v⋆` (`Adm = univ` for an unconstrained optimum; `Adm = {v ≥ 0}` when short sales are banned
and every `v⋆ j > 0`).

(i)   `foc_dir`: along every direction `d` with `q · d = 0`, `m · d = 0`, where `m j = ∑ s π s u'(c s) R s j`
      (one-variable first-order condition at an interior local maximum).
(ii)  `m_prop`: hence `m = λ q`.
(iii) `mv_pos`: `m · v⋆ = ∑ s π s u'(c s) c s > 0`, and `m · v⋆ = λ w`, so `λ > 0`.
(iv)  `state_prices`: `p s = π s u'(c s) / λ > 0` and `q j = ∑ s p s R s j` for EVERY firm `j`.

So at any equilibrium of stage 522 in which some household is at an interior optimum, share prices have stage 544's
form with positive state prices, whatever the number of firms (for CRRA this is already 371). Not claimed: uniqueness of `p` (it fails with
incomplete markets), and spanning (544 (iii) still needs it).
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators Topology
open Finset Filter

namespace IncompleteStatePrices
open SpannedPortfolio (pay)

variable {Sx J : Type*} [Fintype Sx] [Fintype J] [DecidableEq J]

/-- Expected utility of a portfolio. -/
def EU (π : Sx → ℝ) (u : ℝ → ℝ) (R : Sx → J → ℝ) (v : J → ℝ) : ℝ := ∑ s, π s * u (pay R v s)

/-- The marginal-utility weighted payoff vector. -/
def m (π : Sx → ℝ) (u' : ℝ → ℝ) (R : Sx → J → ℝ) (v : J → ℝ) (j : J) : ℝ :=
  ∑ s, π s * u' (pay R v s) * R s j

omit [Fintype Sx] [DecidableEq J] in
lemma pay_lin (R : Sx → J → ℝ) (v d : J → ℝ) (t : ℝ) (s : Sx) :
    pay R (fun j => v j + t * d j) s = pay R v s + t * pay R d s := by
  unfold pay
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- The optimum hypotheses. -/
structure Optimum (π : Sx → ℝ) (u : ℝ → ℝ) (R : Sx → J → ℝ) (q : J → ℝ) (w : ℝ) (Adm : Set (J → ℝ))
    (v : J → ℝ) : Prop where
  budget : ∑ j, q j * v j = w
  pos : ∀ s, 0 < pay R v s
  nhd : Adm ∈ 𝓝 v
  opt : ∀ v', v' ∈ Adm → ∑ j, q j * v' j ≤ w → (∀ s, 0 < pay R v' s) → EU π u R v' ≤ EU π u R v

variable {π : Sx → ℝ} {u u' : ℝ → ℝ} {R : Sx → J → ℝ} {q : J → ℝ} {w : ℝ} {Adm : Set (J → ℝ)} {v : J → ℝ}

omit [DecidableEq J] in
/-- (i) First-order condition along budget-neutral directions. -/
theorem foc_dir (hu : ∀ c, 0 < c → HasDerivAt u (u' c) c) (ho : Optimum π u R q w Adm v) {d : J → ℝ}
    (hd : ∑ j, q j * d j = 0) : ∑ j, m π u' R v j * d j = 0 := by
  set f : ℝ → ℝ := fun t => ∑ s, π s * u (pay R v s + t * pay R d s) with hf
  have hderiv : HasDerivAt f (∑ s, π s * (u' (pay R v s) * pay R d s)) 0 := by
    refine HasDerivAt.fun_sum fun s _ => ?_
    have hl : HasDerivAt (fun t : ℝ => pay R v s + t * pay R d s) (pay R d s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (pay R d s)).const_add (pay R v s)
    have hu0 : HasDerivAt u (u' (pay R v s)) (pay R v s + 0 * pay R d s) := by
      simpa using hu _ (ho.pos s)
    exact (hu0.comp 0 hl).const_mul (π s)
  have hpath : Tendsto (fun t : ℝ => fun j => v j + t * d j) (𝓝 0) (𝓝 v) := by
    rw [tendsto_pi_nhds]
    intro j
    have hc : Continuous fun t : ℝ => v j + t * d j := by fun_prop
    simpa using hc.tendsto (0 : ℝ)
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s, 0 < pay R v s + t * pay R d s := by
    rw [eventually_all]
    intro s
    have hc : Continuous fun t : ℝ => pay R v s + t * pay R d s := by fun_prop
    exact Tendsto.eventually_const_lt (by simpa using ho.pos s) (by simpa using hc.tendsto (0 : ℝ))
  have hmax : IsLocalMax f 0 := by
    filter_upwards [hpath.eventually ho.nhd, hpos] with t hA hp
    have hb : ∑ j, q j * (v j + t * d j) = w := by
      rw [show (∑ j, q j * (v j + t * d j)) = ∑ j, q j * v j + t * ∑ j, q j * d j by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring, hd, ho.budget]
      ring
    have := ho.opt _ hA hb.le fun s => by rw [pay_lin]; exact hp s
    simp only [EU, pay_lin] at this
    simpa [hf, EU] using this
  have h0 := hmax.hasDerivAt_eq_zero hderiv
  rw [← h0]
  unfold m pay
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun j _ => by ring

/-- (ii) `m` is proportional to `q`. -/
theorem m_prop (hu : ∀ c, 0 < c → HasDerivAt u (u' c) c) (ho : Optimum π u R q w Adm v) {j₀ : J}
    (hj₀ : q j₀ ≠ 0) (j : J) : m π u' R v j = m π u' R v j₀ / q j₀ * q j := by
  set d : J → ℝ := fun i => (if i = j then 1 else 0) - q j / q j₀ * (if i = j₀ then 1 else 0) with hd
  have e1 : ∀ f : J → ℝ, ∑ i, f i * d i = f j - q j / q j₀ * f j₀ := by
    intro f
    simp only [hd, mul_sub, sum_sub_distrib]
    rw [show (∑ i, f i * (q j / q j₀ * if i = j₀ then (1 : ℝ) else 0))
        = q j / q j₀ * ∑ i, f i * (if i = j₀ then (1 : ℝ) else 0) by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring]
    simp
  have hqd : ∑ i, q i * d i = 0 := by rw [e1, div_mul_cancel₀ _ hj₀, sub_self]
  have := foc_dir hu ho hqd
  rw [e1] at this
  have h2 : m π u' R v j = q j / q j₀ * m π u' R v j₀ := by linarith
  rw [h2]; ring

omit [DecidableEq J] in
/-- (iii) The multiplier is positive. -/
theorem mv_pos (hu' : ∀ c, 0 < c → 0 < u' c) (hπ : ∀ s, 0 < π s) [Nonempty Sx] (ho : Optimum π u R q w Adm v) :
    0 < ∑ j, m π u' R v j * v j := by
  have e : ∑ j, m π u' R v j * v j = ∑ s, π s * u' (pay R v s) * pay R v s := by
    unfold m
    conv_rhs => enter [2, s]; rw [show pay R v s = ∑ j, R s j * v j from rfl, mul_sum]
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun s _ => by unfold pay; ring
  rw [e]
  exact sum_pos (fun s _ => mul_pos (mul_pos (hπ s) (hu' _ (ho.pos s))) (ho.pos s)) univ_nonempty

/-- (iv) Positive state prices representing every share price. -/
theorem state_prices (hu : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hu' : ∀ c, 0 < c → 0 < u' c)
    (hπ : ∀ s, 0 < π s) [Nonempty Sx] (hw : 0 < w) (ho : Optimum π u R q w Adm v) :
    ∃ p : Sx → ℝ, (∀ s, 0 < p s) ∧ ∀ j, q j = ∑ s, p s * R s j := by
  have hq : ∃ j₀, q j₀ ≠ 0 := by
    by_contra hc
    push Not at hc
    have := ho.budget
    simp [hc] at this
    linarith
  obtain ⟨j₀, hj₀⟩ := hq
  set lam := m π u' R v j₀ / q j₀ with hlam
  have hmv := mv_pos hu' hπ ho
  have hmq : ∑ j, m π u' R v j * v j = lam * w := by
    rw [← ho.budget, mul_sum]
    exact sum_congr rfl fun j _ => by rw [m_prop hu ho hj₀ j]; ring
  have hl : 0 < lam := by
    rw [hmq] at hmv
    exact pos_of_mul_pos_left hmv hw.le
  refine ⟨fun s => π s * u' (pay R v s) / lam, fun s => div_pos (mul_pos (hπ s) (hu' _ (ho.pos s))) hl,
    fun j => ?_⟩
  have hj := m_prop hu ho hj₀ j
  rw [← hlam] at hj
  have e : ∑ s, π s * u' (pay R v s) / lam * R s j = m π u' R v j / lam := by
    unfold m
    rw [sum_div]
    exact sum_congr rfl fun s _ => by ring
  rw [e, hj]
  field_simp

/-! ## Concrete witness and NEGATIVE for `state_prices`

Two states (`Fin 2`), one firm (`Fin 1`, so markets are incomplete),
beliefs `π = 1 / 2`, log utility, payoff `R = 1` in both states,
price `q = 1`, budget `w = 1`, `Adm = univ`, holding `v = 1`. Then
`pay R v s = 1`, expected utility of a feasible `v'` is
`log (v' 0) ≤ 0`, so `v` is an `Optimum`, and the witness applies
`state_prices` by name. The NEGATIVE keeps the same states, firm,
beliefs, utility, payoffs, budget, admissible set and holding, with
`hu`, `hu'`, `hπ` and `hw` retained, but takes `q = -1`, dropping
the named hypothesis `ho` (the budget is not exhausted:
`-1 ≠ 1`); the conclusion fails, since `q = -1` cannot equal
`p 0 + p 1` with `p > 0`. -/

/-- Non-vacuity witness for `state_prices` on the incomplete-market
model above. -/
theorem state_prices_witness :
    ∃ p : Fin 2 → ℝ, (∀ s, 0 < p s) ∧
      ∀ j : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) j
        = ∑ s, p s * (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℝ)) s j := by
  have ho : Optimum (fun _ : Fin 2 => (1 / 2 : ℝ)) Real.log
      (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 1
      Set.univ (fun _ : Fin 1 => (1 : ℝ)) := by
    refine ⟨by simp, fun s => by simp [pay], Filter.univ_mem, ?_⟩
    intro v' _ hb hp
    simp only [Fin.sum_univ_one, one_mul] at hb
    have hp0 : 0 < v' 0 := by
      have h := hp 0
      simpa [pay] using h
    have hEU : EU (fun _ : Fin 2 => (1 / 2 : ℝ)) Real.log
        (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℝ)) v' = Real.log (v' 0) := by
      simp [EU, pay, Fin.sum_univ_two]; ring
    have hEUv : EU (fun _ : Fin 2 => (1 / 2 : ℝ)) Real.log
        (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) = 0 := by
      simp [EU, pay, Fin.sum_univ_two]
    rw [hEU, hEUv]
    exact Real.log_nonpos hp0.le hb
  exact state_prices (fun c hc => Real.hasDerivAt_log hc.ne')
    (fun c hc => inv_pos.2 hc) (fun s => by norm_num) one_pos ho

/-- NEGATIVE for `state_prices`: same model as the witness except
`q = -1`, with `hu`, `hu'`, `hπ`, `hw` retained but the named
hypothesis `ho` dropped; no positive state prices represent `q`. -/
theorem state_prices_ho_drop_NEGATIVE :
    (∀ c : ℝ, 0 < c → HasDerivAt Real.log c⁻¹ c) ∧
      (∀ c : ℝ, 0 < c → 0 < c⁻¹) ∧
      (∀ s : Fin 2, 0 < (1 / 2 : ℝ)) ∧
      (0 : ℝ) < 1 ∧
      ¬ Optimum (fun _ : Fin 2 => (1 / 2 : ℝ)) Real.log
          (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (-1 : ℝ)) 1
          Set.univ (fun _ : Fin 1 => (1 : ℝ)) ∧
      ¬ ∃ p : Fin 2 → ℝ, (∀ s, 0 < p s) ∧
          ∀ j : Fin 1, (fun _ : Fin 1 => (-1 : ℝ)) j
            = ∑ s, p s * (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℝ)) s j := by
  refine ⟨fun c hc => Real.hasDerivAt_log hc.ne', fun c hc => inv_pos.2 hc,
    fun s => by norm_num, one_pos, ?_, ?_⟩
  · intro ho
    have hbudget := ho.budget
    norm_num [Fin.sum_univ_one] at hbudget
  · rintro ⟨p, hp, hq⟩
    have h0 := hq 0
    simp only [Fin.sum_univ_two] at h0
    simp at h0
    linarith [hp 0, hp 1]

end IncompleteStatePrices

end

#print axioms IncompleteStatePrices.foc_dir
#print axioms IncompleteStatePrices.state_prices
#print axioms IncompleteStatePrices.state_prices_witness
#print axioms IncompleteStatePrices.state_prices_ho_drop_NEGATIVE
