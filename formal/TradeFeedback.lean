import TradeLimit

/-! Stage 486: secondary trade that responds to holdings.

**Status: PARTIAL.**

Stage 472 treated date-`t` trade `e_t` as a given sequence and showed `x_t → 1/n` iff
`e_t → 0`. Here trade depends on the household's own position `d_t = y_t − 1/n`, through the
stage-435 law `y_{t+1} = step(γ, lam, n, y_t + e_t)`, so `d_{t+1} = ρ(d_t + e_t)` with
`ρ = (1 + γ lam)/(1 + γ)`.

(i) `bounded_response`: if `|e_t| ≤ β|d_t|` with `β ≥ 0` and `ρ(1 + β) < 1`, then
    `y_t → 1/n`: trade that is small relative to the household's distance from equality
    cannot stop equalisation, whatever its sign.
(ii) `linear_closed`, `linear_iff`: for linear trade `e_t = β d_t`, `d_t = (ρ(1 + β))^t d_0`,
     and `y_t → 1/n` iff `d_0 = 0` or `|ρ(1 + β)| < 1`.
(iii) `rebalancing_converges`: rebalancing trade (`−1 ≤ β ≤ 0`: households above the equal
      share sell part of their excess) always gives convergence when `γ > 0`, `0 ≤ lam < 1`.
(iv) `momentum_persists`: momentum trade with `β ≥ γ(1 − lam)/(1 + γ lam)` (households above
     the equal share buy more) prevents convergence from any unequal start.

So the long-run effect of secondary trade depends on how trading responds to holdings:
issuance-driven equalisation survives rebalancing and weak momentum, but not momentum at or
above the threshold `γ(1 − lam)/(1 + γ lam)`. The trade rule here is assumed, not derived
from household optimisation; feasibility of the trades (shares staying in `[0, 1]`) is not
checked. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace TradeFeedback
open ShareConvergence

theorem dev_step {γ lam n : ℝ} (hγ : 0 ≤ γ) (hn : n ≠ 0) (y e : ℕ → ℝ)
    (hy : ∀ t, y (t + 1) = step γ lam n (y t + e t)) (t : ℕ) :
    y (t + 1) - 1 / n = rho γ lam * (y t - 1 / n + e t) := by
  rw [hy t, step_dev hγ hn]; ring

/-- (i) Trade bounded by a multiple of the distance from equality. -/
theorem bounded_response {γ lam n β : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hn : n ≠ 0)
    (hβ : 0 ≤ β) (hq : rho γ lam * (1 + β) < 1) (y e : ℕ → ℝ)
    (hy : ∀ t, y (t + 1) = step γ lam n (y t + e t))
    (he : ∀ t, |e t| ≤ β * |y t - 1 / n|) : Tendsto y atTop (𝓝 (1 / n)) := by
  have hr0 := rho_nonneg hγ hl0 (lam := lam)
  set q := rho γ lam * (1 + β) with hqd
  have hq0 : 0 ≤ q := by positivity
  have hstep : ∀ t, |y (t + 1) - 1 / n| ≤ q * |y t - 1 / n| := fun t => by
    rw [dev_step hγ hn y e hy t, abs_mul, abs_of_nonneg hr0]
    have := abs_add_le (y t - 1 / n) (e t)
    have := he t
    calc rho γ lam * |y t - 1 / n + e t| ≤ rho γ lam * (|y t - 1 / n| + β * |y t - 1 / n|) :=
          mul_le_mul_of_nonneg_left (by linarith) hr0
      _ = q * |y t - 1 / n| := by ring
  have hpow : ∀ t, |y t - 1 / n| ≤ q ^ t * |y 0 - 1 / n| := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      calc |y (t + 1) - 1 / n| ≤ q * |y t - 1 / n| := hstep t
        _ ≤ q * (q ^ t * |y 0 - 1 / n|) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (t + 1) * |y 0 - 1 / n| := by ring
  have hlim : Tendsto (fun t => q ^ t * |y 0 - 1 / n|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const |y 0 - 1 / n|
  rw [← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm (fun t => by rw [Real.norm_eq_abs]; exact hpow t) hlim

/-- (ii) Linear trade: closed form. -/
theorem linear_closed {γ lam n β : ℝ} (hγ : 0 ≤ γ) (hn : n ≠ 0) (y : ℕ → ℝ)
    (hy : ∀ t, y (t + 1) = step γ lam n (y t + β * (y t - 1 / n))) (t : ℕ) :
    y t - 1 / n = (rho γ lam * (1 + β)) ^ t * (y 0 - 1 / n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [dev_step hγ hn y (fun t => β * (y t - 1 / n)) hy t]
    have : y t - 1 / n + β * (y t - 1 / n) = (1 + β) * (y t - 1 / n) := by ring
    rw [this, ih]; ring

/-- (ii) Linear trade: exact convergence criterion. -/
theorem linear_iff {γ lam n β : ℝ} (hγ : 0 ≤ γ) (hn : n ≠ 0) (y : ℕ → ℝ)
    (hy : ∀ t, y (t + 1) = step γ lam n (y t + β * (y t - 1 / n))) :
    Tendsto y atTop (𝓝 (1 / n)) ↔ (y 0 = 1 / n ∨ |rho γ lam * (1 + β)| < 1) := by
  set q := rho γ lam * (1 + β)
  set d0 := y 0 - 1 / n
  rw [← tendsto_sub_nhds_zero_iff]
  have hf : (fun t => y t - 1 / n) = fun t => q ^ t * d0 :=
    funext fun t => linear_closed hγ hn y hy t
  rw [hf]
  constructor
  · intro h
    by_cases hd : d0 = 0
    · left; exact sub_eq_zero.1 hd
    · right
      have h2 := h.mul_const d0⁻¹
      simp only [zero_mul] at h2
      have h3 : Tendsto (fun t : ℕ => q ^ t) atTop (𝓝 0) :=
        h2.congr fun t => by field_simp
      exact tendsto_pow_atTop_nhds_zero_iff.1 h3
  · rintro (h | h)
    · have : d0 = 0 := sub_eq_zero.2 h
      simp only [this, mul_zero]; exact tendsto_const_nhds
    · simpa using (tendsto_pow_atTop_nhds_zero_iff.2 h).mul_const d0

/-- (iii) Rebalancing trade always equalises. -/
theorem rebalancing_converges {γ lam n β : ℝ} (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hn : n ≠ 0) (hb0 : -1 ≤ β) (hb1 : β ≤ 0) (y : ℕ → ℝ)
    (hy : ∀ t, y (t + 1) = step γ lam n (y t + β * (y t - 1 / n))) :
    Tendsto y atTop (𝓝 (1 / n)) := by
  refine (linear_iff hγ.le hn y hy).2 (Or.inr ?_)
  have hr0 := rho_nonneg hγ.le hl0 (lam := lam)
  have hr1 := rho_lt_one hγ hl1 (lam := lam)
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith

/-- (iv) Momentum trade at or above the threshold prevents equalisation. -/
theorem momentum_persists {γ lam n β : ℝ} (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hn : n ≠ 0)
    (hβ : γ * (1 - lam) / (1 + γ * lam) ≤ β) (y : ℕ → ℝ)
    (hy : ∀ t, y (t + 1) = step γ lam n (y t + β * (y t - 1 / n))) (h0 : y 0 ≠ 1 / n) :
    ¬ Tendsto y atTop (𝓝 (1 / n)) := by
  rw [linear_iff hγ.le hn y hy]
  rintro (h | h)
  · exact h0 h
  · have hd : 0 < 1 + γ * lam := by positivity
    have hb : γ * (1 - lam) ≤ β * (1 + γ * lam) := by rwa [div_le_iff₀ hd] at hβ
    have hq : 1 ≤ rho γ lam * (1 + β) := by
      unfold rho
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    rw [abs_of_nonneg (by linarith)] at h
    linarith


/-- Witness for `rebalancing_converges`: `γ = 1`, `lam = 0`, `n = 2`,
rebalancing response `β = -1/2`, and the concrete path
`y t = 1/2 + (1/4) ^ t * (1/4)` starting at `3/4`. Every hypothesis,
including the trade recurrence at every date, is checked and
`rebalancing_converges` is applied. -/
theorem rebalancing_converges_witness :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (2 : ℝ) ≠ 0 ∧
      (-1 : ℝ) ≤ -1 / 2 ∧ (-1 / 2 : ℝ) ≤ 0 ∧
      (∀ t, (fun t => 1 / 2 + (1 / 4 : ℝ) ^ t * (1 / 4)) (t + 1) =
        step 1 0 2 ((fun t => 1 / 2 + (1 / 4 : ℝ) ^ t * (1 / 4)) t +
          (-1 / 2) * ((fun t => 1 / 2 + (1 / 4 : ℝ) ^ t * (1 / 4)) t -
            1 / 2))) ∧
      Tendsto (fun t => 1 / 2 + (1 / 4 : ℝ) ^ t * (1 / 4)) atTop
        (𝓝 (1 / 2)) := by
  have hy : ∀ t, (fun t => 1 / 2 + (1 / 4 : ℝ) ^ t * (1 / 4)) (t + 1) =
      step 1 0 2 ((fun t => 1 / 2 + (1 / 4 : ℝ) ^ t * (1 / 4)) t +
        (-1 / 2) * ((fun t => 1 / 2 + (1 / 4 : ℝ) ^ t * (1 / 4)) t -
          1 / 2)) := by
    intro t
    simp only []
    unfold step
    rw [pow_succ]
    ring
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hy,
    rebalancing_converges (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) _ hy⟩

/-- NEGATIVE for `rebalancing_converges`: same `γ = 1`, `lam = 0`, `n = 2`,
but the named hypothesis `hb1` (`β ≤ 0`) is dropped at momentum response
`β = 1` (while `-1 ≤ β` still holds), with the constant path `y t = 3/4`
satisfying the trade recurrence. By composing `momentum_persists` the
path does not tend to `1/2`, so the convergence conclusion fails. -/
theorem rebalancing_converges_NEGATIVE :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (2 : ℝ) ≠ 0 ∧
      (-1 : ℝ) ≤ 1 ∧ ¬ (1 : ℝ) ≤ 0 ∧
      (∀ t, (fun _ : ℕ => (3 / 4 : ℝ)) (t + 1) =
        step 1 0 2 ((fun _ : ℕ => (3 / 4 : ℝ)) t +
          1 * ((fun _ : ℕ => (3 / 4 : ℝ)) t - 1 / 2))) ∧
      ¬ Tendsto (fun _ : ℕ => (3 / 4 : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hy : ∀ t, (fun _ : ℕ => (3 / 4 : ℝ)) (t + 1) =
      step 1 0 2 ((fun _ : ℕ => (3 / 4 : ℝ)) t +
        1 * ((fun _ : ℕ => (3 / 4 : ℝ)) t - 1 / 2)) := by
    intro t
    simp only []
    unfold step
    norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hy,
    momentum_persists (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) _ hy (by norm_num)⟩

end TradeFeedback

end

#print axioms TradeFeedback.dev_step
#print axioms TradeFeedback.bounded_response
#print axioms TradeFeedback.linear_closed
#print axioms TradeFeedback.linear_iff
#print axioms TradeFeedback.rebalancing_converges
#print axioms TradeFeedback.momentum_persists
#print axioms TradeFeedback.rebalancing_converges_witness
#print axioms TradeFeedback.rebalancing_converges_NEGATIVE
