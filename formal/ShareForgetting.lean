import ContribContraction

/-! Stage 611: with every household contributing, shares forget their start geometrically, on every path,
for ANY bounded returns.

Stage 608 bounds each ratio of ratios after one step by `B = (1 + θ̄(M − 1))/(1 − θ̄(1 − m))`, where
`m ≤ x_h / y_h ≤ M` and `θ̄ = G/(G + ε)`. Here:

(i)   `B_le`: `B − 1 ≤ θ̄ (M/m − 1)`. So the oscillation `R = max ratio / min ratio` satisfies
      `R' − 1 ≤ θ̄ (R − 1)`, a uniform linear contraction. It needs no share floor (stage 607) and no compactness.
(ii)  `step`: one share step maps "every ratio of ratios ≤ R" to "every ratio of ratios ≤ 1 + θ̄(R − 1)".
(iii) `forget`: two share paths driven by the same returns `g_t ≤ G` and contributions `e_t ≥ ε > 0` satisfy
      `R_n − 1 ≤ θ̄^n (R_0 − 1)`.
(iv)  `close`: hence `|x_n h − y_n h| ≤ θ̄^n (R_0 − 1)` for every household.

The returns may be random with any dependence (not necessarily i.i.d.), or chosen by an adversary: forgetting holds
path by path. This is the contraction half of the stationary-law argument. For i.i.d. returns, (iv) is the
hypothesis of the classical iterated-random-functions theorem (Diaconis–Freedman 1999), which gives a unique
stationary law and convergence in law. That step is still not in Lean. With dependent returns, (iv) still says the
initial shares are forgotten (weak ergodicity), but no stationary law is claimed.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators
open Finset

namespace ShareForgetting
open ShareDynamics ContribContraction

variable {H : Type*} [Fintype H]

/-- Every ratio of ratios is at most `R`. -/
def Rb (x y : H → ℝ) (R : ℝ) : Prop := ∀ i j, (x i / y i) / (x j / y j) ≤ R

/-- (i) The one-step bound contracts `R − 1` by `θ`. -/
theorem B_le {m M θ : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hM1 : 1 ≤ M) (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    (1 + θ * (M - 1)) / (1 - θ * (1 - m)) ≤ 1 + θ * (M / m - 1) := by
  have hden : 0 < 1 - θ * (1 - m) := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - m ≤ 1) hθ0]
  rw [div_le_iff₀ hden]
  set q := M / m with hq
  have hMq : M = q * m := by rw [hq]; field_simp
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hm]; linarith
  rw [hMq]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ) hθ0)
    (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - m) (by linarith : (0 : ℝ) ≤ q - 1))]

theorem next_pos {x g e : H → ℝ} (hx : ∀ h, 0 < x h) (hg : ∀ h, 0 ≤ g h) {ε : ℝ} (hε : 0 < ε)
    (he : ∀ h, ε ≤ e h) [Nonempty H] (h : H) : 0 < next x g e h := by
  have hraw : ∀ k, 0 < raw x g e k := fun k => by
    unfold raw; nlinarith [mul_nonneg (hx k).le (hg k), he k]
  unfold next
  exact div_pos (hraw h) (sum_pos (fun k _ => hraw k) univ_nonempty)

theorem next_sum {x g e : H → ℝ} (hx : ∀ h, 0 < x h) (hg : ∀ h, 0 ≤ g h) {ε : ℝ} (hε : 0 < ε)
    (he : ∀ h, ε ≤ e h) [Nonempty H] : ∑ h, next x g e h = 1 := by
  have hraw : ∀ k, 0 < raw x g e k := fun k => by
    unfold raw; nlinarith [mul_nonneg (hx k).le (hg k), he k]
  exact shares_sum (sum_pos (fun k _ => hraw k) univ_nonempty)

/-- (ii) One step: `R ↦ 1 + θ̄ (R − 1)`. -/
theorem step {x y g e : H → ℝ} (hx : ∀ h, 0 < x h) (hy : ∀ h, 0 < y h) (hx1 : ∑ h, x h = 1)
    (hy1 : ∑ h, y h = 1) (hg : ∀ h, 0 ≤ g h) {G ε : ℝ} (hgG : ∀ h, g h ≤ G) (hε : 0 < ε)
    (he : ∀ h, ε ≤ e h) [Nonempty H] {R : ℝ} (hR : Rb x y R) :
    Rb (next x g e) (next y g e) (1 + G / (G + ε) * (R - 1)) := by
  intro i j
  set r : H → ℝ := fun h => x h / y h with hr
  set m := univ.inf' univ_nonempty r with hmdef
  set M := univ.sup' univ_nonempty r with hMdef
  have hm : ∀ h, m ≤ x h / y h := fun h => inf'_le r (mem_univ h)
  have hM : ∀ h, x h / y h ≤ M := fun h => le_sup' r (mem_univ h)
  obtain ⟨j0, -, hj0⟩ := exists_mem_eq_inf' univ_nonempty r
  obtain ⟨i0, -, hi0⟩ := exists_mem_eq_sup' univ_nonempty r
  have hm0 : 0 < m := by rw [← hmdef] at hj0; rw [hj0]; exact div_pos (hx j0) (hy j0)
  obtain ⟨hm1, hM1⟩ := bounds_one hy hx1 hy1 hm hM
  have hG : 0 ≤ G := (hg i).trans (hgG i)
  set θ := G / (G + ε) with hθdef
  have hθ0 : 0 ≤ θ := div_nonneg hG (by linarith)
  have hθ1 : θ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hMR : M / m ≤ R := by
    rw [← hmdef] at hj0; rw [← hMdef] at hi0
    rw [hj0, hi0]
    exact hR i0 j0
  calc (next x g e i / next y g e i) / (next x g e j / next y g e j)
      ≤ (1 + θ * (M - 1)) / (1 - θ * (1 - m)) := contract hx hy hx1 hy1 hg hgG hε he hm0 hm hM i j
    _ ≤ 1 + θ * (M / m - 1) := B_le hm0 hm1 hM1 hθ0 hθ1
    _ ≤ 1 + θ * (R - 1) := by nlinarith [mul_le_mul_of_nonneg_left hMR hθ0]

/-- (iii) Two paths driven by the same returns forget their start geometrically. -/
theorem forget {x y : ℕ → H → ℝ} {g e : ℕ → H → ℝ} (hx0 : ∀ h, 0 < x 0 h) (hy0 : ∀ h, 0 < y 0 h)
    (hx01 : ∑ h, x 0 h = 1) (hy01 : ∑ h, y 0 h = 1) (hg : ∀ t h, 0 ≤ g t h) {G ε : ℝ}
    (hgG : ∀ t h, g t h ≤ G) (hε : 0 < ε) (he : ∀ t h, ε ≤ e t h) [Nonempty H]
    (hxn : ∀ t, x (t + 1) = next (x t) (g t) (e t)) (hyn : ∀ t, y (t + 1) = next (y t) (g t) (e t))
    {R0 : ℝ} (hR0 : Rb (x 0) (y 0) R0) :
    ∀ n, (∀ h, 0 < x n h) ∧ (∀ h, 0 < y n h) ∧ ∑ h, x n h = 1 ∧ ∑ h, y n h = 1 ∧
      Rb (x n) (y n) (1 + (G / (G + ε)) ^ n * (R0 - 1)) := by
  intro n
  induction n with
  | zero => exact ⟨hx0, hy0, hx01, hy01, by simpa using hR0⟩
  | succ n ih =>
    obtain ⟨hxp, hyp, hx1, hy1, hR⟩ := ih
    rw [hxn n, hyn n]
    refine ⟨next_pos hxp (hg n) hε (he n), next_pos hyp (hg n) hε (he n), next_sum hxp (hg n) hε (he n),
      next_sum hyp (hg n) hε (he n), ?_⟩
    have := step hxp hyp hx1 hy1 (hg n) (hgG n) hε (he n) hR
    intro i j
    refine (this i j).trans (le_of_eq ?_)
    ring

/-- (iv) Hence the shares themselves converge together. -/
theorem close {x y : H → ℝ} (hx : ∀ h, 0 < x h) (hy : ∀ h, 0 < y h) (hx1 : ∑ h, x h = 1)
    (hy1 : ∑ h, y h = 1) [Nonempty H] {R : ℝ} (hR : Rb x y R) (h : H) : |x h - y h| ≤ R - 1 := by
  set r : H → ℝ := fun h => x h / y h
  set m := univ.inf' univ_nonempty r with hmdef
  set M := univ.sup' univ_nonempty r with hMdef
  have hm : ∀ h, m ≤ x h / y h := fun h => inf'_le r (mem_univ h)
  have hM : ∀ h, x h / y h ≤ M := fun h => le_sup' r (mem_univ h)
  obtain ⟨j0, -, hj0⟩ := exists_mem_eq_inf' univ_nonempty r
  obtain ⟨i0, -, hi0⟩ := exists_mem_eq_sup' univ_nonempty r
  rw [← hmdef] at hj0; rw [← hMdef] at hi0
  obtain ⟨hm1, hM1⟩ := bounds_one hy hx1 hy1 hm hM
  have hxh1 : x h ≤ 1 := by rw [← hx1]; exact single_le_sum (fun k _ => (hx k).le) (mem_univ h)
  have hyh1 : y h ≤ 1 := by rw [← hy1]; exact single_le_sum (fun k _ => (hy k).le) (mem_univ h)
  have hrh : 0 < x h / y h := div_pos (hx h) (hy h)
  have hrj : 0 < x j0 / y j0 := div_pos (hx j0) (hy j0)
  have hri : 0 < x i0 / y i0 := div_pos (hx i0) (hy i0)
  have hR1 : 1 ≤ R := by
    have := hR i0 i0
    rwa [div_self hri.ne'] at this
  -- x h / y h ≤ R · (x j0 / y j0) = R m ≤ R
  have hup : x h / y h ≤ R := by
    have h1 := hR h j0
    rw [div_le_iff₀ hrj] at h1
    have hmj : x j0 / y j0 ≤ 1 := by
      have : m = x j0 / y j0 := hj0
      rw [← this]; exact hm1
    nlinarith
  -- 1 ≤ M = x i0 / y i0 ≤ R · (x h / y h)
  have hlo : 1 ≤ R * (x h / y h) := by
    have h1 := hR i0 h
    rw [div_le_iff₀ hrh] at h1
    have hMi : M = x i0 / y i0 := hi0
    linarith
  have hxR : x h ≤ R * y h := by rwa [div_le_iff₀ (hy h)] at hup
  have hyR : y h ≤ R * x h := by
    have := mul_le_mul_of_nonneg_left hlo (hy h).le
    rw [mul_one] at this
    calc y h ≤ y h * (R * (x h / y h)) := this
      _ = R * x h := by field_simp [(hy h).ne']
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hxh1 (by linarith : (0 : ℝ) ≤ R - 1)]
  · nlinarith [mul_le_mul_of_nonneg_left hyh1 (by linarith : (0 : ℝ) ≤ R - 1)]

/-! ## Concrete witness and NEGATIVE

Two households, starts `x 0 = ![3/4, 1/4]`, `y 0 = ![1/4, 3/4]`
(ratios `3` and `1/3`, so `Rb (x 0) (y 0) 9`), constant returns
`g t = ![1, 1]` with `G = 1`, constant contributions `e t = ![1, 1]`
with `ε = 1`, so `θ̄ = 1/2`. `witnessPath x0 e` iterates the share
step from `x0` with those returns and contributions `e`. The
NEGATIVE keeps the same starts, returns and bounds but iterates with
`e = ![0, 0]`, dropping the named hypothesis `he : ∀ t h, ε ≤ e t h`. -/

/-- The share path from `x0` under constant returns `![1, 1]` and
constant contributions `e`. -/
def witnessPath (x0 e : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ :=
  fun t => Nat.rec x0 (fun _ x => next x ![1, 1] e) t

/-- Non-vacuity witness. Every hypothesis of `forget` holds for the
concrete model and `forget` is applied by name, giving
`Rb (x n) (y n) (1 + (1/2)^n (9 - 1))` at every `n`; `close` is then
applied by name at `n = 1`, `h = 0`. -/
theorem forget_witness :
    (∀ n, (∀ h, 0 < witnessPath ![3 / 4, 1 / 4] ![1, 1] n h) ∧
        (∀ h, 0 < witnessPath ![1 / 4, 3 / 4] ![1, 1] n h) ∧
        ∑ h, witnessPath ![3 / 4, 1 / 4] ![1, 1] n h = 1 ∧
        ∑ h, witnessPath ![1 / 4, 3 / 4] ![1, 1] n h = 1 ∧
        Rb (witnessPath ![3 / 4, 1 / 4] ![1, 1] n)
          (witnessPath ![1 / 4, 3 / 4] ![1, 1] n)
          (1 + (1 / (1 + 1)) ^ n * (9 - 1))) ∧
      |witnessPath ![3 / 4, 1 / 4] ![1, 1] 1 0
        - witnessPath ![1 / 4, 3 / 4] ![1, 1] 1 0|
        ≤ (1 / (1 + 1)) ^ 1 * (9 - 1) := by
  have hforget := forget (x := witnessPath ![3 / 4, 1 / 4] ![1, 1])
    (y := witnessPath ![1 / 4, 3 / 4] ![1, 1]) (g := fun _ => ![1, 1])
    (e := fun _ => ![1, 1]) (G := 1) (ε := 1) (R0 := 9)
    (fun h => by fin_cases h <;> norm_num [witnessPath])
    (fun h => by fin_cases h <;> norm_num [witnessPath])
    (by norm_num [witnessPath, Fin.sum_univ_two])
    (by norm_num [witnessPath, Fin.sum_univ_two])
    (fun t h => by fin_cases h <;> norm_num)
    (fun t h => by fin_cases h <;> norm_num) (by norm_num)
    (fun t h => by fin_cases h <;> norm_num) (fun t => rfl) (fun t => rfl)
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [witnessPath])
  refine ⟨hforget, ?_⟩
  obtain ⟨hxp, hyp, hx1, hy1, hR⟩ := hforget 1
  have hc := close hxp hyp hx1 hy1 hR 0
  norm_num at hc
  have hbound : (1 / (1 + 1) : ℝ) ^ 1 * (9 - 1) = 4 := by norm_num
  rw [hbound]
  exact hc

/-- NEGATIVE. The same starts `![3/4, 1/4]`, `![1/4, 3/4]`, returns
`g t = ![1, 1]` and bounds `G = ε = 1`, `R0 = 9` as the witness, with
`hx0`, `hy0`, `hx01`, `hy01`, `hg`, `hgG`, `hε`, `hxn`, `hyn` and
`hR0` retained, but contributions `e t = ![0, 0]`, dropping the named
hypothesis `he : ∀ t h, ε ≤ e t h` of `forget`. Without
contributions neither path moves, so at `n = 1` the ratio of ratios
is still `9`, above `1 + (1/2)(9 - 1) = 5`: `Rb` at the claimed bound
fails. -/
theorem forget_he_drop_NEGATIVE :
    (∀ h, 0 < witnessPath ![3 / 4, 1 / 4] ![0, 0] 0 h) ∧
      (∀ h, 0 < witnessPath ![1 / 4, 3 / 4] ![0, 0] 0 h) ∧
      (∑ h, witnessPath ![3 / 4, 1 / 4] ![0, 0] 0 h = 1) ∧
      (∑ h, witnessPath ![1 / 4, 3 / 4] ![0, 0] 0 h = 1) ∧
      (∀ t : ℕ, ∀ h : Fin 2, (0 : ℝ) ≤ (fun _ : ℕ => (![1, 1] : Fin 2 → ℝ)) t h) ∧
      (∀ t : ℕ, ∀ h : Fin 2, (fun _ : ℕ => (![1, 1] : Fin 2 → ℝ)) t h ≤ 1) ∧
      (0 : ℝ) < 1 ∧
      (∀ t, witnessPath ![3 / 4, 1 / 4] ![0, 0] (t + 1)
        = next (witnessPath ![3 / 4, 1 / 4] ![0, 0] t)
            ((fun _ : ℕ => (![1, 1] : Fin 2 → ℝ)) t)
            ((fun _ : ℕ => (![0, 0] : Fin 2 → ℝ)) t)) ∧
      (∀ t, witnessPath ![1 / 4, 3 / 4] ![0, 0] (t + 1)
        = next (witnessPath ![1 / 4, 3 / 4] ![0, 0] t)
            ((fun _ : ℕ => (![1, 1] : Fin 2 → ℝ)) t)
            ((fun _ : ℕ => (![0, 0] : Fin 2 → ℝ)) t)) ∧
      Rb (witnessPath ![3 / 4, 1 / 4] ![0, 0] 0)
        (witnessPath ![1 / 4, 3 / 4] ![0, 0] 0) 9 ∧
      ¬ (∀ t : ℕ, ∀ h : Fin 2, (1 : ℝ) ≤ (fun _ : ℕ => (![0, 0] : Fin 2 → ℝ)) t h) ∧
      ¬ Rb (witnessPath ![3 / 4, 1 / 4] ![0, 0] 1)
          (witnessPath ![1 / 4, 3 / 4] ![0, 0] 1)
          (1 + (1 / (1 + 1)) ^ 1 * (9 - 1)) := by
  refine ⟨fun h => by fin_cases h <;> norm_num [witnessPath],
    fun h => by fin_cases h <;> norm_num [witnessPath],
    by norm_num [witnessPath, Fin.sum_univ_two],
    by norm_num [witnessPath, Fin.sum_univ_two],
    fun t h => by fin_cases h <;> norm_num,
    fun t h => by fin_cases h <;> norm_num, by norm_num,
    fun t => rfl, fun t => rfl,
    fun i j => by fin_cases i <;> fin_cases j <;> norm_num [witnessPath],
    fun he => by
      have := he 0 0
      norm_num at this,
    fun hRb => by
      have := hRb 0 1
      norm_num [witnessPath, next, raw, Fin.sum_univ_two] at this⟩

end ShareForgetting

end

#print axioms ShareForgetting.B_le
#print axioms ShareForgetting.step
#print axioms ShareForgetting.forget
#print axioms ShareForgetting.close
#print axioms ShareForgetting.forget_witness
#print axioms ShareForgetting.forget_he_drop_NEGATIVE
