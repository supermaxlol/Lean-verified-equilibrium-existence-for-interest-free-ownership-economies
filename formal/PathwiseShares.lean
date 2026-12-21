import GapStationary
import RandomContrib

/-! Stage 623: who is driven out, on every path, for any return and contribution process.

Stages 605 and 607 need returns drawn i.i.d. Here returns `g t` and contributions `e t` are arbitrary sequences
(`g t h > 0`, `e t h ≥ 0`): they may be dependent, non-stationary, chosen adversarially. Shares follow stage 531,
`x (t+1) = next (x t) (g t) (e t)`, from a start with all shares positive.

(i)   `pos`, `sum_one`: shares stay positive and sum to one.
(ii)  `ratio_bound`: if `k` never contributes, `x n k / x n h ≤ (x 0 k / x 0 h) · ∏_{t<n} g t k / g t h`
      for every `h` (stage 607 `ratio_le`, iterated).
(iii) `ratio_zero`: if moreover the cumulative log-return gap `∑_{t<n} (log g t k − log g t h)` tends to `−∞`,
      then `x n k / x n h → 0`. Nothing else is assumed: `h` and the others may contribute anything.
(iv)  `gap_of_avg`: the gap tends to `−∞` whenever the average log returns converge with `ℓ k < ℓ h`
      (any path obeying a law of large numbers for log returns).
(v)   `share_one`: if every other household never contributes and each has a gap tending to `−∞` against `h`,
      then `x n h → 1`.
(vi)  `ratio_zero_ae`: the almost-sure version for any return process whose average log returns converge almost
      surely with `ℓ k < ℓ h` (e.g. i.i.d. by the strong law, stage 605; a stationary ergodic process by Birkhoff's
      theorem, which is not in Mathlib and is NOT proved here).

Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators Topology
open Filter Finset MeasureTheory

namespace PathwiseShares
open ShareDynamics

variable {H : Type*} [Fintype H] [Nonempty H]

/-- The share path. -/
def xs (x0 : H → ℝ) (g e : ℕ → H → ℝ) : ℕ → H → ℝ
  | 0 => x0
  | n + 1 => next (xs x0 g e n) (g n) (e n)

variable {x0 : H → ℝ} {g e : ℕ → H → ℝ}

/-- (i) Shares stay positive. -/
theorem pos (hx0 : ∀ h, 0 < x0 h) (hg : ∀ t h, 0 < g t h) (he : ∀ t h, 0 ≤ e t h) :
    ∀ n h, 0 < xs x0 g e n h := by
  intro n
  induction n with
  | zero => exact hx0
  | succ n ih => exact GapStationary.next_pos' ih (hg n) (he n)

/-- (i) Shares sum to one after the first step. -/
theorem sum_one (hx0 : ∀ h, 0 < x0 h) (hg : ∀ t h, 0 < g t h) (he : ∀ t h, 0 ≤ e t h) (n : ℕ) :
    ∑ k, xs x0 g e (n + 1) k = 1 := by
  have hp := pos hx0 hg he n
  have hpos : 0 < ∑ k, raw (xs x0 g e n) (g n) (e n) k :=
    sum_pos (fun k _ => GapStationary.raw_pos hp (hg n) (he n) k) univ_nonempty
  show ∑ k, next (xs x0 g e n) (g n) (e n) k = 1
  unfold next
  rw [← Finset.sum_div, div_self hpos.ne']

/-- (ii) A non-contributor's ratio is bounded by the product of return ratios. -/
theorem ratio_bound (hx0 : ∀ h, 0 < x0 h) (hg : ∀ t h, 0 < g t h) (he : ∀ t h, 0 ≤ e t h) {h k : H}
    (hek : ∀ t, e t k = 0) :
    ∀ n, xs x0 g e n k / xs x0 g e n h ≤ x0 k / x0 h * ∏ t ∈ range n, (g t k / g t h) := by
  intro n
  induction n with
  | zero => simp [xs]
  | succ n ih =>
    have hp := pos hx0 hg he n
    have h1 := RandomContrib.ratio_le (fun j => (hp j).le) (fun j => (hg n j).le) (he n) (hp h) (hg n h) (hek n)
    have hq : 0 ≤ g n k / g n h := div_nonneg (hg n k).le (hg n h).le
    calc xs x0 g e (n + 1) k / xs x0 g e (n + 1) h
        ≤ xs x0 g e n k / xs x0 g e n h * (g n k / g n h) := h1
      _ ≤ x0 k / x0 h * (∏ t ∈ range n, (g t k / g t h)) * (g n k / g n h) :=
          mul_le_mul_of_nonneg_right ih hq
      _ = x0 k / x0 h * ∏ t ∈ range (n + 1), (g t k / g t h) := by
          rw [prod_range_succ]; ring

/-- The cumulative log-return gap. -/
def gap (g : ℕ → H → ℝ) (h k : H) (n : ℕ) : ℝ := ∑ t ∈ range n, (Real.log (g t k) - Real.log (g t h))

omit [Fintype H] [Nonempty H] in
theorem prod_eq_exp (hg : ∀ t h, 0 < g t h) (h k : H) (n : ℕ) :
    ∏ t ∈ range n, (g t k / g t h) = Real.exp (gap g h k n) := by
  unfold gap
  rw [Real.exp_sum]
  refine prod_congr rfl fun t _ => ?_
  rw [Real.exp_sub, Real.exp_log (hg t k), Real.exp_log (hg t h)]

/-- (iii) A non-contributor whose cumulative log-return gap tends to `−∞` is driven out against `h`. -/
theorem ratio_zero (hx0 : ∀ h, 0 < x0 h) (hg : ∀ t h, 0 < g t h) (he : ∀ t h, 0 ≤ e t h) {h k : H}
    (hek : ∀ t, e t k = 0) (hgap : Tendsto (gap g h k) atTop atBot) :
    Tendsto (fun n => xs x0 g e n k / xs x0 g e n h) atTop (𝓝 0) := by
  have hexp : Tendsto (fun n => x0 k / x0 h * Real.exp (gap g h k n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hgap).const_mul (x0 k / x0 h)
  refine squeeze_zero (fun n => (div_pos (pos hx0 hg he n k) (pos hx0 hg he n h)).le) (fun n => ?_) hexp
  rw [← prod_eq_exp hg h k n]
  exact ratio_bound hx0 hg he hek n

omit [Fintype H] [Nonempty H] in
/-- (iv) A law of large numbers for log returns with `ℓ k < ℓ h` makes the gap tend to `−∞`. -/
theorem gap_of_avg {h k : H} {c : ℝ} (hc : c < 0)
    (havg : Tendsto (fun n : ℕ => gap g h k n / n) atTop (𝓝 c)) : Tendsto (gap g h k) atTop atBot := by
  have hev : ∀ᶠ n : ℕ in atTop, gap g h k n / n < c / 2 :=
    (tendsto_order.1 havg).2 _ (by linarith)
  have hlin : Tendsto (fun n : ℕ => (c / 2) * (n : ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
  refine tendsto_atBot_mono' atTop ?_ hlin
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  rw [div_lt_iff₀ hnr] at hn
  linarith

/-- (v) If every other household never contributes and each falls behind `h`, `h`'s share tends to one. -/
theorem share_one (hx0 : ∀ h, 0 < x0 h) (hg : ∀ t h, 0 < g t h) (he : ∀ t h, 0 ≤ e t h) {h : H}
    (hek : ∀ k, k ≠ h → ∀ t, e t k = 0) (hgap : ∀ k, k ≠ h → Tendsto (gap g h k) atTop atBot) :
    Tendsto (fun n => xs x0 g e n h) atTop (𝓝 1) := by
  classical
  set S : ℕ → ℝ := fun n => ∑ k, xs x0 g e n k / xs x0 g e n h
  have hS : Tendsto S atTop (𝓝 1) := by
    have hsplit : ∀ n, S n = 1 + ∑ k ∈ univ.erase h, xs x0 g e n k / xs x0 g e n h := fun n => by
      show ∑ k, xs x0 g e n k / xs x0 g e n h = _
      rw [← add_sum_erase _ _ (mem_univ h), div_self (pos hx0 hg he n h).ne']
    rw [show S = (fun n => 1 + ∑ k ∈ univ.erase h, xs x0 g e n k / xs x0 g e n h) from funext hsplit]
    have : Tendsto (fun n => ∑ k ∈ univ.erase h, xs x0 g e n k / xs x0 g e n h) atTop (𝓝 0) := by
      have := tendsto_finsetSum (univ.erase h) fun k hk =>
        ratio_zero hx0 hg he (hek k (ne_of_mem_erase hk)) (hgap k (ne_of_mem_erase hk))
      simpa using this
    simpa using this.const_add 1
  have hx : ∀ n, xs x0 g e (n + 1) h = 1 / S (n + 1) := fun n => by
    have hp := pos hx0 hg he (n + 1) h
    show _ = 1 / ∑ k, xs x0 g e (n + 1) k / xs x0 g e (n + 1) h
    rw [← Finset.sum_div, sum_one hx0 hg he n, one_div_one_div]
  have h1 : Tendsto (fun n => 1 / S (n + 1)) atTop (𝓝 (1 / 1)) :=
    tendsto_const_nhds.div ((tendsto_add_atTop_iff_nat 1).2 hS) one_ne_zero
  rw [div_one] at h1
  rw [← tendsto_add_atTop_iff_nat 1]
  exact h1.congr fun n => (hx n).symm

/-- (vi) Almost-sure version: any return process with a law of large numbers for log returns. -/
theorem ratio_zero_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G E : Ω → ℕ → H → ℝ}
    (hx0 : ∀ h, 0 < x0 h) (hG : ∀ ω t h, 0 < G ω t h) (hE : ∀ ω t h, 0 ≤ E ω t h) {h k : H}
    (hek : ∀ ω t, E ω t k = 0) {c : ℝ} (hc : c < 0)
    (hlln : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => gap (G ω) h k n / n) atTop (𝓝 c)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => xs x0 (G ω) (E ω) n k / xs x0 (G ω) (E ω) n h) atTop (𝓝 0) :=
  hlln.mono fun ω hω => ratio_zero hx0 (hG ω) (hE ω) (hek ω) (gap_of_avg hc hω)

/-! ## Concrete witness and NEGATIVE for `ratio_zero`

Two households starting at `![1 / 2, 1 / 2]`, no contributions, returns
`![2, 1]` every period: household `1`'s cumulative log-return gap against
household `0` is `-n * log 2`. The NEGATIVE equalises the returns at
`![1, 1]`, dropping the named hypothesis `hgap`; every other hypothesis is
retained and the share ratio is constantly `1`. -/

/-- Non-vacuity witness. Every hypothesis of `ratio_zero` holds for the
concrete model (`hx0`, `hg`, `he`, `hek` and `hgap`, with the gap equal to
`(-log 2) * n`, are checked in the proof), and the headline is applied by
name: `x n 1 / x n 0` tends to `0`. -/
theorem ratio_zero_witness :
    Tendsto (fun (n : ℕ) => xs (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ)
        (fun _ : ℕ => (![(2 : ℝ), 1] : Fin 2 → ℝ))
        (fun _ : ℕ => (![(0 : ℝ), 0] : Fin 2 → ℝ)) n (1 : Fin 2)
      / xs (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ)
        (fun _ : ℕ => (![(2 : ℝ), 1] : Fin 2 → ℝ))
        (fun _ : ℕ => (![(0 : ℝ), 0] : Fin 2 → ℝ)) n (0 : Fin 2))
      atTop (𝓝 0) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap : Tendsto (gap (fun _ : ℕ => (![(2 : ℝ), 1] : Fin 2 → ℝ)) (0 : Fin 2) (1 : Fin 2)) atTop atBot := by
    have heq : gap (fun _ : ℕ => (![(2 : ℝ), 1] : Fin 2 → ℝ)) (0 : Fin 2) (1 : Fin 2) = fun n : ℕ => (-Real.log 2) * n := by
      funext n
      simp [gap, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [heq]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
  exact ratio_zero (x0 := (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ))
    (g := fun _ : ℕ => (![(2 : ℝ), 1] : Fin 2 → ℝ))
    (e := fun _ : ℕ => (![(0 : ℝ), 0] : Fin 2 → ℝ)) (h := (0 : Fin 2)) (k := (1 : Fin 2))
    (fun h => by fin_cases h <;> norm_num)
    (fun _ h => by fin_cases h <;> norm_num)
    (fun _ h => by fin_cases h <;> norm_num)
    (fun _ => by norm_num) hgap

/-- NEGATIVE. The same two households, start and zero contributions, but
both return factors equal `1`: `hx0`, `hg`, `he` and `hek` are retained,
while the named hypothesis `hgap` of `ratio_zero` is dropped, since the
cumulative gap is constantly `0`. The conclusion fails: the shares never
move, so `x n 1 / x n 0 = 1` for every `n`, which does not tend to `0`. -/
theorem ratio_zero_hgap_drop_NEGATIVE :
    (∀ (h : Fin 2), 0 < (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) h) ∧
      (∀ (t : ℕ) (h : Fin 2), 0 < (fun _ : ℕ => (![(1 : ℝ), 1] : Fin 2 → ℝ)) t h) ∧
      (∀ (t : ℕ) (h : Fin 2), 0 ≤ (fun _ : ℕ => (![(0 : ℝ), 0] : Fin 2 → ℝ)) t h) ∧
      (∀ (t : ℕ), (fun _ : ℕ => (![(0 : ℝ), 0] : Fin 2 → ℝ)) t (1 : Fin 2) = 0) ∧
      ¬ Tendsto (gap (fun _ : ℕ => (![(1 : ℝ), 1] : Fin 2 → ℝ)) (0 : Fin 2) (1 : Fin 2)) atTop atBot ∧
      ¬ Tendsto (fun (n : ℕ) => xs (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ)
            (fun _ : ℕ => (![(1 : ℝ), 1] : Fin 2 → ℝ))
            (fun _ : ℕ => (![(0 : ℝ), 0] : Fin 2 → ℝ)) n (1 : Fin 2)
          / xs (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ)
            (fun _ : ℕ => (![(1 : ℝ), 1] : Fin 2 → ℝ))
            (fun _ : ℕ => (![(0 : ℝ), 0] : Fin 2 → ℝ)) n (0 : Fin 2))
          atTop (𝓝 0) := by
  have hxs : ∀ (n : ℕ), xs (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ)
        (fun _ : ℕ => (![(1 : ℝ), 1] : Fin 2 → ℝ))
        (fun _ : ℕ => (![(0 : ℝ), 0] : Fin 2 → ℝ)) n
      = (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        show ShareDynamics.next
            (xs (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ)
              (fun _ : ℕ => (![(1 : ℝ), 1] : Fin 2 → ℝ))
              (fun _ : ℕ => (![(0 : ℝ), 0] : Fin 2 → ℝ)) n)
            (![(1 : ℝ), 1] : Fin 2 → ℝ) (![(0 : ℝ), 0] : Fin 2 → ℝ)
          = (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ)
        rw [ih]
        funext h
        fin_cases h <;>
          norm_num [ShareDynamics.next, ShareDynamics.raw, Fin.sum_univ_two]
  refine ⟨fun h => by fin_cases h <;> norm_num,
    fun _ h => by fin_cases h <;> norm_num,
    fun _ h => by fin_cases h <;> norm_num,
    fun _ => by norm_num, ?_, ?_⟩
  · intro hgap
    obtain ⟨n, hn⟩ := (hgap.eventually_lt_atBot (-1)).exists
    norm_num [gap] at hn
  · intro hlim
    obtain ⟨n, hn⟩ :=
      (hlim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).exists
    rw [hxs n] at hn
    norm_num at hn

end PathwiseShares

end

#print axioms PathwiseShares.ratio_zero
#print axioms PathwiseShares.share_one
#print axioms PathwiseShares.ratio_zero_ae
#print axioms PathwiseShares.ratio_zero_witness
#print axioms PathwiseShares.ratio_zero_hgap_drop_NEGATIVE
