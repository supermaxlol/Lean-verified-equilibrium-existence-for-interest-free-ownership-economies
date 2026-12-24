import NegishiContinuity
import NegishiIncome

/-! Stage 742: the price step for the reserve-income equilibrium (D1), and the assembled A3 equilibrium.

Built only from theorems already in the program:
(i)   `price_step`: at any maximiser `u` of the weighted planner with income (738), there are prices `q_j > 0` with
      every household's income-adjusted reservation price `resvY` at most `q_j`, equal to `q_j` wherever the
      household holds the issue, and supply clearing `Σ_h u_hj = supplyC(q_j)`. Proof: the planner VI with income
      (738 `planner_vi_y`), restricted to one column as in 490 `sel_exists`, then 490 `column`.
(ii)  `phi_le_one`: the spending share is at most 1.
(iii) `a3_equilibrium`: IF the spending shares at planner maximisers are bounded below by some `phimin > 0`
      (uniformly over positive weights), then there are weights `w`, prices `q` and holdings `u` with: `u` feasible,
      prices positive, reservation prices ≤ prices with equality on held issues, clearing, and every household's
      budget `Σ_j q_j u_hj = S_h`. Weights: 737 `weights_exist` (Brouwer) with 738's continuity; budget: 737
      `negishi_budget`.
Still OPEN (hypothesis of (iii)): the uniform floor `phimin ≤ Φ_h`. The 490 wealth-floor argument bounds `W + y`,
not `W`, so it does not give it.
Status: PARTIAL. (i) and (ii) are PROVED (REPL-clean 2026-12-01). (iii) is PROVED only as a conditional theorem:
its uniform floor hypothesis is a named gap, not proved in this stage. Later stages reach the A3 equilibrium by a
different route (below); they do not prove the floor. 
Update 2026-12-02: closed by later stages: uniform floor replaced by face condition, then derived from primitives (747, 748, 749).
Update 2026-12-02: the floor hypothesis of (iii) is replaced by the face condition (747), and that condition is derived in 748/749.
-/
noncomputable section
open scoped BigOperators
open Set
open scoped Classical

namespace NegishiPrice
open MaximumTheorem OverlapUniqueness OverlapHeteroExistence IncomeMultiplier NegishiContinuity NegishiIncome

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (i) Prices supporting a weighted-planner maximiser with income. -/
theorem price_step [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j)
    (hpay : ∀ j, ∃ s, 0 < R s j) {y : Hh → ℝ} (hy : ∀ h, 0 < y h) (w : Pos Hh) {u : Hh → J → ℝ}
    (hu : u ∈ argmax (F θ c π R y) (fun _ => {v | Feas K v}) w) :
    ∃ q : J → ℝ, (∀ j, 0 < q j) ∧ (∀ h j, resvY (π h) R (w.1 h) (y h) (u h) j ≤ q j) ∧
      (∀ h j, 0 < u h j → resvY (π h) R (w.1 h) (y h) (u h) j = q j) ∧
      ∀ j, ∑ h, u h j = supplyC (θ j) (K j) (c j) (q j) := by
  have hf : Feas K u := hu.1
  have hres : ∀ h j, 0 < resvY (π h) R (w.1 h) (y h) (u h) j := fun h j => by
    obtain ⟨s, hs⟩ := hpay j
    have hWy : ∀ t, 0 < W R (u h) t + y h := fun t => by
      have := wealth_nonneg hR (hf.1 h) t; linarith [hy h]
    unfold resvY
    refine mul_pos (w.2 h) (Finset.sum_pos' (fun t _ =>
      div_nonneg (mul_nonneg (hπ h t).le (hR t j)) (hWy t).le) ⟨s, Finset.mem_univ s, ?_⟩)
    exact div_pos (mul_pos (hπ h s) hs) (hWy s)
  have hcol : ∀ j, ∃ q, 0 < q ∧ (∀ h, resvY (π h) R (w.1 h) (y h) (u h) j ≤ q) ∧
      (∀ h, 0 < u h j → resvY (π h) R (w.1 h) (y h) (u h) j = q) ∧
      ∑ h, u h j = supplyC (θ j) (K j) (c j) q := by
    intro j
    refine column (hθ j) (hK j) (fun h => hres h j) (fun h => hf.1 h j) (hf.2 j)
      fun z hz hzK => ?_
    have hv : Feas K (fun h k => if k = j then z h else u h k) := by
      refine ⟨fun h k => ?_, fun k => ?_⟩
      · by_cases hk : k = j
        · simp only [hk, ite_true]; exact hz h
        · simp only [hk, ite_false]; exact hf.1 h k
      · by_cases hk : k = j
        · subst hk; simpa using hzK
        · simp only [hk, ite_false]; exact hf.2 k
    have h1 := planner_vi_y hθ hR hy w hu hv
    rw [Finset.sum_eq_single j] at h1
    · simpa using h1
    · intro k _ hk
      exact Finset.sum_eq_zero fun h _ => by simp [hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  choose q hq0 hqle hqeq hqcl using hcol
  exact ⟨q, hq0, fun h j => hqle j h, fun h j => hqeq j h, hqcl⟩

/-- (ii) The spending share is at most one. -/
lemma phi_le_one {π : Sx → ℝ} (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) {y : ℝ} (hy : 0 < y) {u : J → ℝ} (hu : ∀ j, 0 ≤ u j) : phi π R y u ≤ 1 := by
  unfold phi
  rw [← hπ1]
  refine Finset.sum_le_sum fun s _ => ?_
  have hW := wealth_nonneg hR hu s
  have : W R u s / (W R u s + y) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  calc π s * (W R u s / (W R u s + y)) ≤ π s * 1 := mul_le_mul_of_nonneg_left this (hπ s)
    _ = π s := mul_one _

omit [Fintype Hh] in
lemma share_eq (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (y : Hh → ℝ) (u : Hh → J → ℝ) (h : Hh) :
    share π y (prof R u) h = phi (π h) R (y h) (u h) := rfl

/-- (iii) The A3 equilibrium with reserve income, given a uniform floor on spending shares. -/
theorem a3_equilibrium [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {S : Hh → ℝ} (hS : ∀ h, 0 < S h) {phimin : ℝ} (hm : 0 < phimin)
    (hfloor : ∀ (w : Pos Hh) (u : Hh → J → ℝ), u ∈ argmax (F θ c π R y) (fun _ => {v | Feas K v}) w →
      ∀ h, phimin ≤ phi (π h) R (y h) (u h)) :
    ∃ (w : Hh → ℝ) (q : J → ℝ) (u : Hh → J → ℝ), (∀ h, 0 < w h) ∧ Feas K u ∧ (∀ j, 0 < q j) ∧
      (∀ h j, resvY (π h) R (w h) (y h) (u h) j ≤ q j) ∧
      (∀ h j, 0 < u h j → resvY (π h) R (w h) (y h) (u h) j = q j) ∧
      (∀ j, ∑ h, u h j = supplyC (θ j) (K j) (c j) (q j)) ∧
      ∀ h, ∑ j, q j * u h j = S h := by
  obtain ⟨sel, hsel, -, hsh⟩ := negishi_shares_continuous (c := c) hθ (fun j => (hK j).le) hπ hR hy
  -- extend weights to all of `Hh → ℝ` by flooring at `S`
  let ext : (Hh → ℝ) → Pos Hh := fun v => ⟨fun h => max (v h) (S h), fun h => (hS h).trans_le (le_max_right _ _)⟩
  have hext : Continuous ext :=
    Continuous.subtype_mk (continuous_pi fun h => (continuous_apply h).max continuous_const) _
  let Φ : Hh → (Hh → ℝ) → ℝ := fun h v => share π y (prof R (sel (ext v))) h
  have hΦ1 : ∀ h v, Φ h v ≤ 1 := fun h v =>
    phi_le_one (fun s => (hπ h s).le) (hπ1 h) hR (hy h) ((hsel (ext v)).1.1 h)
  have hΦm : ∀ h v, phimin ≤ Φ h v := fun h v => hfloor (ext v) _ (hsel (ext v)) h
  have hm1 : phimin ≤ 1 := (hΦm (Classical.arbitrary Hh) 0).trans (hΦ1 _ 0)
  obtain ⟨w, hw, hwS⟩ := weights_exist (Φ := Φ) hS hm hm1
    (fun h => ((hsh h).comp hext).continuousOn) (fun h v _ => hΦm h v) (fun h v _ => hΦ1 h v)
  have hwpos : ∀ h, 0 < w h := fun h => (hS h).trans_le (hw h (mem_univ h)).1
  have hextw : ext w = ⟨w, hwpos⟩ := Subtype.ext (funext fun h => max_eq_left (hw h (mem_univ h)).1)
  set u := sel ⟨w, hwpos⟩ with hudef
  have hu := hsel ⟨w, hwpos⟩
  obtain ⟨q, hq0, hqle, hqeq, hqcl⟩ := price_step hθ hK hπ hR hpay hy ⟨w, hwpos⟩ hu
  refine ⟨w, q, u, hwpos, hu.1, hq0, hqle, hqeq, hqcl, fun h => ?_⟩
  have hphi : w h * phi (π h) R (y h) (u h) = S h := by
    have := hwS h
    simp only [Φ, hextw, share_eq] at this
    exact this
  exact negishi_budget (hqeq h) (hu.1.1 h) hphi

/-- Witness: one household, one state and one asset (all `Unit`),
`θ = 1`, `K = 1`, `c = -10`, beliefs `π = 1`, returns `R = 1`, reserve
income `y = 1`, weight `w = 1` and holdings `u = 1`. The planner
objective at holdings `v` is `log (max (v + 1) (1 / 2)) + 10 * v - v ^ 2 / 2`,
increasing on the feasible interval `[0, 1]`, so `u = 1` is a planner
maximiser. `price_step` applied by name gives supporting prices `q`
with reservation prices at most `q`, equality on the held issue and
supply clearing; the reservation price is `1 / (1 + 1) = 1 / 2`, so
`q () = 1 / 2`. -/
theorem price_step_witness :
    ∃ q : Unit → ℝ, (∀ j : Unit, 0 < q j) ∧
      (∀ (h j : Unit), resvY ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) h)
          (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (1 : ℝ)
          ((fun _ : Unit => (1 : ℝ)) h) ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) h) j ≤
        q j) ∧
      (∀ (h j : Unit), 0 < (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) h j →
        resvY ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) h)
          (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (1 : ℝ)
          ((fun _ : Unit => (1 : ℝ)) h) ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) h) j =
        q j) ∧
      (∀ j : Unit, ∑ h : Unit, (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) h j =
        supplyC ((fun _ : Unit => (1 : ℝ)) j) ((fun _ : Unit => (1 : ℝ)) j)
          ((fun _ : Unit => (-10 : ℝ)) j) (q j)) ∧
      q () = 1 / 2 := by
  have hF : ∀ v : Unit → Unit → ℝ,
      F (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (-10 : ℝ))
          (fun (_ : Unit) (_ : Unit) => (1 : ℝ))
          (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (fun _ : Unit => (1 : ℝ))
          (⟨fun _ : Unit => (1 : ℝ), fun _ : Unit => one_pos⟩, v) =
        Real.log (max (v () () + 1) (1 / 2)) -
          (-10 * v () () + v () () ^ 2 / 2) := by
    intro v
    unfold F costs W
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, mul_one]
  have hmax : (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) ∈
      argmax (F (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (-10 : ℝ))
          (fun (_ : Unit) (_ : Unit) => (1 : ℝ))
          (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (fun _ : Unit => (1 : ℝ)))
        (fun _ : Pos Unit => {v : Unit → Unit → ℝ |
          Feas (fun _ : Unit => (1 : ℝ)) v})
        ⟨fun _ : Unit => (1 : ℝ), fun _ : Unit => one_pos⟩ := by
    refine ⟨⟨fun (_h : Unit) (_j : Unit) => zero_le_one, fun (_j : Unit) => by
      simp only [Finset.univ_unique, Finset.sum_singleton, le_refl]⟩,
      fun (v : Unit → Unit → ℝ) (hv : Feas (fun _ : Unit => (1 : ℝ)) v) => ?_⟩
    have hv0 : (0 : ℝ) ≤ v () () := hv.1 () ()
    have hv1 : v () () ≤ 1 := by
      have h := hv.2 ()
      simp only [Finset.univ_unique, Finset.sum_singleton] at h
      exact h
    have hFu := hF (fun (_ : Unit) (_ : Unit) => (1 : ℝ))
    change F (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (-10 : ℝ))
          (fun (_ : Unit) (_ : Unit) => (1 : ℝ))
          (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (fun _ : Unit => (1 : ℝ))
          (⟨fun _ : Unit => (1 : ℝ), fun _ : Unit => one_pos⟩,
            fun (_ : Unit) (_ : Unit) => (1 : ℝ)) =
        Real.log (max ((1 : ℝ) + 1) (1 / 2)) - (-10 * (1 : ℝ) + (1 : ℝ) ^ 2 / 2)
      at hFu
    rw [hF v, hFu, max_eq_left (by linarith : (1 / 2 : ℝ) ≤ v () () + 1),
      max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ (1 : ℝ) + 1)]
    have hlog : Real.log (v () () + 1) ≤ Real.log (1 + (1 : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    have hprod : (0 : ℝ) ≤ (1 - v () ()) * (19 - v () ()) :=
      mul_nonneg (sub_nonneg.2 hv1) (by linarith)
    have hexp : (1 - v () ()) * (19 - v () ()) =
        19 - 20 * v () () + v () () ^ 2 := by ring
    rw [hexp] at hprod
    have hquad : -(-10 * v () () + v () () ^ 2 / 2) ≤ 19 / 2 := by linarith [hprod]
    calc Real.log (v () () + 1) - (-10 * v () () + v () () ^ 2 / 2)
        = Real.log (v () () + 1) + (-(-10 * v () () + v () () ^ 2 / 2)) := by ring
      _ ≤ Real.log (1 + 1) + 19 / 2 := add_le_add hlog hquad
      _ = Real.log (1 + 1) - (-10 * (1 : ℝ) + (1 : ℝ) ^ 2 / 2) := by ring
  obtain ⟨q, hq0, hqle, hqeq, hqcl⟩ := price_step (Sx := Unit) (J := Unit)
    (Hh := Unit) (θ := fun _ : Unit => (1 : ℝ)) (K := fun _ : Unit => (1 : ℝ))
    (c := fun _ : Unit => (-10 : ℝ)) (fun _ : Unit => one_pos)
    (fun _ : Unit => one_pos) (π := fun (_ : Unit) (_ : Unit) => (1 : ℝ))
    (fun (_ : Unit) (_ : Unit) => one_pos)
    (R := fun (_ : Unit) (_ : Unit) => (1 : ℝ))
    (fun (_ : Unit) (_ : Unit) => zero_le_one)
    (fun _ : Unit => ⟨(), one_pos⟩) (y := fun _ : Unit => (1 : ℝ))
    (fun _ : Unit => one_pos)
    ⟨fun _ : Unit => (1 : ℝ), fun _ : Unit => one_pos⟩ hmax
  have hres : resvY (fun _ : Unit => (1 : ℝ))
        (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (1 : ℝ) (1 : ℝ)
        (fun _ : Unit => (1 : ℝ)) () = 1 / 2 := by
    unfold resvY W
    simp only [Finset.univ_unique, Finset.sum_singleton]
    norm_num
  have heq := hqeq () () one_pos
  change resvY (fun _ : Unit => (1 : ℝ))
      (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (1 : ℝ) (1 : ℝ)
      (fun _ : Unit => (1 : ℝ)) () = q () at heq
  rw [hres] at heq
  exact ⟨q, hq0, hqle, hqeq, hqcl, heq.symm⟩

/-- NEGATIVE: dropping the named hypothesis
`hpay : ∀ j, ∃ s, 0 < R s j` in `price_step`, in the same
one-household model as the witness (`θ = 1`, `K = 1`, `c = -10`,
`π = 1`, `y = 1`, `w = 1`, `u = 1`, so `hθ`, `hK`, `hπ`, `hR` and `hy`
are retained) but with returns `R = 0`. Holdings `u = 1` are still a
planner maximiser (the objective is `log 1 + 10 * v - v ^ 2 / 2`,
increasing on `[0, 1]`), but the reservation price is `0`, so no price
`q () > 0` can equal it on the held issue, and the conclusion of
`price_step` fails. -/
theorem price_step_without_payoff_NEGATIVE :
    (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) ∈
      argmax (F (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (-10 : ℝ))
          (fun (_ : Unit) (_ : Unit) => (1 : ℝ))
          (fun (_ : Unit) (_ : Unit) => (0 : ℝ)) (fun _ : Unit => (1 : ℝ)))
        (fun _ : Pos Unit => {v : Unit → Unit → ℝ |
          Feas (fun _ : Unit => (1 : ℝ)) v})
        ⟨fun _ : Unit => (1 : ℝ), fun _ : Unit => one_pos⟩ ∧
    ¬ ∃ q : Unit → ℝ, (∀ j : Unit, 0 < q j) ∧
      (∀ (h j : Unit), 0 < (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) h j →
        resvY ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) h)
          (fun (_ : Unit) (_ : Unit) => (0 : ℝ)) (1 : ℝ)
          ((fun _ : Unit => (1 : ℝ)) h) ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) h) j =
        q j) ∧
      ∀ j : Unit, ∑ h : Unit, (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) h j =
        supplyC ((fun _ : Unit => (1 : ℝ)) j) ((fun _ : Unit => (1 : ℝ)) j)
          ((fun _ : Unit => (-10 : ℝ)) j) (q j) := by
  have hF : ∀ v : Unit → Unit → ℝ,
      F (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (-10 : ℝ))
          (fun (_ : Unit) (_ : Unit) => (1 : ℝ))
          (fun (_ : Unit) (_ : Unit) => (0 : ℝ)) (fun _ : Unit => (1 : ℝ))
          (⟨fun _ : Unit => (1 : ℝ), fun _ : Unit => one_pos⟩, v) =
        Real.log (max ((0 : ℝ) + 1) (1 / 2)) -
          (-10 * v () () + v () () ^ 2 / 2) := by
    intro v
    unfold F costs W
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, mul_one,
      zero_mul, zero_add]
  have hmax : (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) ∈
      argmax (F (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (-10 : ℝ))
          (fun (_ : Unit) (_ : Unit) => (1 : ℝ))
          (fun (_ : Unit) (_ : Unit) => (0 : ℝ)) (fun _ : Unit => (1 : ℝ)))
        (fun _ : Pos Unit => {v : Unit → Unit → ℝ |
          Feas (fun _ : Unit => (1 : ℝ)) v})
        ⟨fun _ : Unit => (1 : ℝ), fun _ : Unit => one_pos⟩ := by
    refine ⟨⟨fun (_h : Unit) (_j : Unit) => zero_le_one, fun (_j : Unit) => by
      simp only [Finset.univ_unique, Finset.sum_singleton, le_refl]⟩,
      fun (v : Unit → Unit → ℝ) (hv : Feas (fun _ : Unit => (1 : ℝ)) v) => ?_⟩
    have hv0 : (0 : ℝ) ≤ v () () := hv.1 () ()
    have hv1 : v () () ≤ 1 := by
      have h := hv.2 ()
      simp only [Finset.univ_unique, Finset.sum_singleton] at h
      exact h
    have hFu := hF (fun (_ : Unit) (_ : Unit) => (1 : ℝ))
    change F (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (-10 : ℝ))
          (fun (_ : Unit) (_ : Unit) => (1 : ℝ))
          (fun (_ : Unit) (_ : Unit) => (0 : ℝ)) (fun _ : Unit => (1 : ℝ))
          (⟨fun _ : Unit => (1 : ℝ), fun _ : Unit => one_pos⟩,
            fun (_ : Unit) (_ : Unit) => (1 : ℝ)) =
        Real.log (max ((0 : ℝ) + 1) (1 / 2)) - (-10 * (1 : ℝ) + (1 : ℝ) ^ 2 / 2)
      at hFu
    rw [hF v, hFu]
    nlinarith [mul_nonneg (sub_nonneg.2 hv1)
      (show (0 : ℝ) ≤ 19 - v () () by linarith)]
  refine ⟨hmax, ?_⟩
  rintro ⟨q, hq0, hqeq, _hqcl⟩
  have hres : resvY (fun _ : Unit => (1 : ℝ))
        (fun (_ : Unit) (_ : Unit) => (0 : ℝ)) (1 : ℝ) (1 : ℝ)
        (fun _ : Unit => (1 : ℝ)) () = 0 := by
    unfold resvY W
    simp only [Finset.univ_unique, Finset.sum_singleton]
    norm_num
  have heq := hqeq () () one_pos
  change resvY (fun _ : Unit => (1 : ℝ))
      (fun (_ : Unit) (_ : Unit) => (0 : ℝ)) (1 : ℝ) (1 : ℝ)
      (fun _ : Unit => (1 : ℝ)) () = q () at heq
  rw [hres] at heq
  have hq := hq0 ()
  linarith

end NegishiPrice

end

#print axioms NegishiPrice.price_step
#print axioms NegishiPrice.a3_equilibrium
#print axioms NegishiPrice.price_step_witness
#print axioms NegishiPrice.price_step_without_payoff_NEGATIVE
