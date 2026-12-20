import EZHorizon

/-! Stage 677: stage 676 with time-varying prices and history-dependent continuation values
(676's open item; 671 did this for log utility only).

(i)   `AseqT`, `AseqT_pos`, `dated_value`: prices, payoffs and the certainty equivalent may change with the date.
      With `m n` the best certainty equivalent per unit spent when `n` periods are left, the value coefficients
      follow `A (n+1) = nextA ρ β (m n) (A n)`, and 676's bound and plan hold at every date.
(ii)  `Mt`, `Mt_hom`: when next period's value depends on the state `s` (Markov or history-dependent environments),
      the continuation is the certainty equivalent `G` of the state wealths weighted by `a s > 0`, the
      wealth-equivalent value coefficient of state `s` (`a s = A(s::h)^(1/ρ)` in Epstein–Zin units). For any `G`
      homogeneous of degree one on nonnegative state vectors and nonnegative payoffs, `Mt z = G(a · R z)` is
      homogeneous of degree one in the portfolio.
(iii) `hist_step`, `hist_attained`: so at every history the step is 676's (669's) problem with `M = Mt` and `m` its
      best value per unit spent: the bound and the explicit plan hold, the consumption rate is
      `1 / (1 + kap (β A) ρ m)`, independent of wealth.

So 676's conclusions (portfolio separation, wealth-independent consumption rate) hold with time-varying prices and
dependent states, for any elasticity and any homogeneous risk attitude. Unlike the log case (671), the consumption
rate now depends on the environment, through `m` and the continuation coefficients.
Not claimed: existence of the best portfolio `z*` for `Mt` (from 660/668 when `G` is continuous); a separate
history-by-history plan theorem (the step is applied history by history, as in 671); environments that react to the
household's own plan.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open Finset

namespace EZHorizonHist
open EISPlan EISBox EZHorizon

variable {J S : Type*} [Fintype J] [Fintype S]

/-- (i) Value coefficients with date-dependent best values `m n`. -/
def AseqT (ρ β : ℝ) (m : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => nextA ρ β (m n) (AseqT ρ β m n)

lemma AseqT_pos {ρ β : ℝ} {m : ℕ → ℝ} (hβ : 0 < β) (hm : ∀ n, 0 < m n) (n : ℕ) :
    0 < AseqT ρ β m n := by
  induction n with
  | zero => show (0 : ℝ) < 1; norm_num
  | succ n ih =>
    show 0 < nextA ρ β (m n) (AseqT ρ β m n)
    exact Real.rpow_pos_of_pos (by linarith [kap_pos (ρ := ρ) (mul_pos hβ ih) (hm n)]) _

/-- (i) The step at every date. -/
theorem dated_value {ρ β y : ℝ} {m : ℕ → ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (hβ : 0 < β)
    (hm : ∀ n, 0 < m n) (hy : 0 < y) {M : ℕ → (J → ℝ) → ℝ} {q : ℕ → J → ℝ}
    (hhom : ∀ n (z : J → ℝ) (t : ℝ), (∀ j, 0 ≤ z j) → 0 < t → M n (t • z) = t * M n z)
    (hbound : ∀ n (z : J → ℝ), (∀ j, 0 ≤ z j) → M n z ≤ m n * ∑ j, q n j * z j)
    {zs : ℕ → J → ℝ} (hzs : ∀ n j, 0 ≤ zs n j) (hq : ∀ n, ∑ j, q n j * zs n j = 1)
    (hMs : ∀ n, M n (zs n) = m n) (n : ℕ) :
    (∀ (c : ℝ) (z : J → ℝ), 0 < c → (∀ j, 0 ≤ z j) → c + ∑ j, q n j * z j ≤ y → 0 < M n z →
        U ρ c + β * AseqT ρ β m n * U ρ (M n z) ≤ AseqT ρ β m (n + 1) * U ρ y) ∧
      U ρ (c0 ρ β (m n) (AseqT ρ β m n) y) +
          β * AseqT ρ β m n * U ρ (M n ((y - c0 ρ β (m n) (AseqT ρ β m n) y) • zs n)) =
        AseqT ρ β m (n + 1) * U ρ y :=
  ⟨fun _ _ hc hz hbud hMz =>
      bellman_step hρ1 hρ0 hβ (AseqT_pos hβ hm n) (hm n) hy (hbound n) hc hz hbud hMz,
    (bellman_attained hρ1 hβ (AseqT_pos hβ hm n) (hm n) hy (hhom n) (hzs n) (hq n) (hMs n)).2⟩

/-- State payoffs. -/
def pay (R : S → J → ℝ) (z : J → ℝ) : S → ℝ := fun s => ∑ j, R s j * z j

/-- (ii) The continuation certainty equivalent with state-dependent value coefficients. -/
def Mt (G : (S → ℝ) → ℝ) (a : S → ℝ) (R : S → J → ℝ) (z : J → ℝ) : ℝ :=
  G (fun s => a s * pay R z s)

omit [Fintype S] in
/-- (ii) It is homogeneous of degree one in the portfolio. -/
theorem Mt_hom {G : (S → ℝ) → ℝ} {a : S → ℝ} {R : S → J → ℝ}
    (hG : ∀ (v : S → ℝ) (t : ℝ), (∀ s, 0 ≤ v s) → 0 < t → G (t • v) = t * G v)
    (ha : ∀ s, 0 ≤ a s) (hR : ∀ s j, 0 ≤ R s j) :
    ∀ (z : J → ℝ) (t : ℝ), (∀ j, 0 ≤ z j) → 0 < t → Mt G a R (t • z) = t * Mt G a R z := by
  intro z t hz ht
  have hv : ∀ s, 0 ≤ a s * pay R z s := fun s =>
    mul_nonneg (ha s) (sum_nonneg fun j _ => mul_nonneg (hR s j) (hz j))
  unfold Mt
  rw [← hG _ t hv ht]
  congr 1
  funext s
  show a s * ∑ j, R s j * (t * z j) = t * (a s * ∑ j, R s j * z j)
  rw [show ∑ j, R s j * (t * z j) = t * ∑ j, R s j * z j by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring]
  ring

omit [Fintype S] in
/-- (iii) The Bellman bound at any history. -/
theorem hist_step {ρ β A y m : ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (hβ : 0 < β) (hA : 0 < A)
    (hm : 0 < m) (hy : 0 < y) {G : (S → ℝ) → ℝ} {a : S → ℝ} {R : S → J → ℝ} {q : J → ℝ}
    (hbound : ∀ z : J → ℝ, (∀ j, 0 ≤ z j) → Mt G a R z ≤ m * ∑ j, q j * z j)
    {c : ℝ} {z : J → ℝ} (hc : 0 < c) (hz : ∀ j, 0 ≤ z j) (hbud : c + ∑ j, q j * z j ≤ y)
    (hMz : 0 < Mt G a R z) :
    U ρ c + β * A * U ρ (Mt G a R z) ≤ nextA ρ β m A * U ρ y :=
  bellman_step hρ1 hρ0 hβ hA hm hy hbound hc hz hbud hMz

omit [Fintype S] in
/-- (iii) The explicit plan reaches it. -/
theorem hist_attained {ρ β A y m : ℝ} (hρ1 : ρ < 1) (hβ : 0 < β) (hA : 0 < A) (hm : 0 < m)
    (hy : 0 < y) {G : (S → ℝ) → ℝ} {a : S → ℝ} {R : S → J → ℝ} {q : J → ℝ}
    (hG : ∀ (v : S → ℝ) (t : ℝ), (∀ s, 0 ≤ v s) → 0 < t → G (t • v) = t * G v)
    (ha : ∀ s, 0 ≤ a s) (hR : ∀ s j, 0 ≤ R s j)
    {zs : J → ℝ} (hzs : ∀ j, 0 ≤ zs j) (hq : ∑ j, q j * zs j = 1) (hMs : Mt G a R zs = m) :
    c0 ρ β m A y + ∑ j, q j * ((y - c0 ρ β m A y) • zs) j = y ∧
      U ρ (c0 ρ β m A y) + β * A * U ρ (Mt G a R ((y - c0 ρ β m A y) • zs)) =
        nextA ρ β m A * U ρ y :=
  bellman_attained hρ1 hβ hA hm hy (Mt_hom hG ha hR) hzs hq hMs

/-! ## Concrete witness and NEGATIVE for `dated_value`

Two assets (`J = Fin 2`), `ρ = -1`, `β = y = 1`, `m = fun _ => 1`,
prices `q = fun _ _ => 1`, best portfolio `zs = fun _ => ![1, 0]`,
date `n = 0`. The witness has `M = fun _ z => z 0 + z 1` at every
date. The NEGATIVE keeps the same parameters, prices and portfolio
but takes `M = fun _ z => z 0 + 2 * z 1`, dropping the named
hypothesis `hbound`; homogeneity, `hzs`, `hq` and `hMs` are
retained at every date, yet `c = 1 / 2`, `z = ![0, 1 / 2]` is
affordable and gives value `-3 > -4`, so the bound in the
conclusion fails. -/

/-- Non-vacuity witness: `dated_value` applied by name to the
two-asset dated model above. -/
theorem dated_value_witness :
    (∀ (c : ℝ) (z : Fin 2 → ℝ), 0 < c → (∀ j, 0 ≤ z j) →
        c + ∑ j, (1 : ℝ) * z j ≤ 1 → 0 < z 0 + z 1 →
        U (-1) c + 1 * AseqT (-1) 1 (fun _ => 1) 0 * U (-1) (z 0 + z 1) ≤
          AseqT (-1) 1 (fun _ => 1) (0 + 1) * U (-1) 1) ∧
      U (-1) (c0 (-1) 1 1 (AseqT (-1) 1 (fun _ => 1) 0) 1) +
          1 * AseqT (-1) 1 (fun _ => 1) 0 *
            U (-1) (((1 - c0 (-1) 1 1 (AseqT (-1) 1 (fun _ => 1) 0) 1) • ![1, 0]) 0 +
              ((1 - c0 (-1) 1 1 (AseqT (-1) 1 (fun _ => 1) 0) 1) • ![1, 0]) 1) =
        AseqT (-1) 1 (fun _ => 1) (0 + 1) * U (-1) 1 :=
  dated_value (J := Fin 2) (ρ := -1) (β := 1) (y := 1) (m := fun _ => 1)
    (M := fun _ z => z 0 + z 1) (q := fun _ _ => 1) (zs := fun _ => ![1, 0])
    (by norm_num) (by norm_num) one_pos (fun _ => one_pos) one_pos
    (fun _ z t _ _ => by
      show t * z 0 + t * z 1 = t * (z 0 + z 1)
      ring)
    (fun _ z _ => by
      show z 0 + z 1 ≤ 1 * ∑ j : Fin 2, (1 : ℝ) * z j
      have hsum : ∑ j : Fin 2, (1 : ℝ) * z j = z 0 + z 1 := by
        rw [Fin.sum_univ_two]
        ring
      rw [hsum]
      simp)
    (fun _ => by simp [Fin.forall_fin_two])
    (fun _ => by rw [Fin.sum_univ_two]; simp)
    (fun _ => by simp)
    0

/-- NEGATIVE: the same dated model with `M = fun _ z => z 0 + 2 * z 1`.
All hypotheses of `dated_value` are retained except the named
`hbound`, which fails at date `0`, `z = ![0, 1]`, and the conclusion
fails at `c = 1 / 2`, `z = ![0, 1 / 2]` (value `-3`, bound `-4`). -/
theorem dated_value_hbound_drop_NEGATIVE :
    (-1 : ℝ) < 1 ∧ (-1 : ℝ) ≠ 0 ∧ (0 : ℝ) < 1 ∧
    (∀ _n : ℕ, (0 : ℝ) < 1) ∧ (0 : ℝ) < 1 ∧
    (∀ (_n : ℕ) (z : Fin 2 → ℝ) (t : ℝ), (∀ j, 0 ≤ z j) → 0 < t →
      (t • z) 0 + 2 * (t • z) 1 = t * (z 0 + 2 * z 1)) ∧
    (∀ _n : ℕ, ∀ j, 0 ≤ ![1, 0] j) ∧
    (∀ _n : ℕ, ∑ j, (1 : ℝ) * ![1, 0] j = 1) ∧
    (∀ _n : ℕ, ![1, 0] 0 + 2 * ![1, 0] 1 = 1) ∧
    ¬ (∀ (_n : ℕ) (z : Fin 2 → ℝ), (∀ j, 0 ≤ z j) →
        z 0 + 2 * z 1 ≤ 1 * ∑ j, (1 : ℝ) * z j) ∧
    ¬ ((∀ (c : ℝ) (z : Fin 2 → ℝ), 0 < c → (∀ j, 0 ≤ z j) →
          c + ∑ j, (1 : ℝ) * z j ≤ 1 → 0 < z 0 + 2 * z 1 →
          U (-1) c + 1 * AseqT (-1) 1 (fun _ => 1) 0 * U (-1) (z 0 + 2 * z 1) ≤
            AseqT (-1) 1 (fun _ => 1) (0 + 1) * U (-1) 1) ∧
        U (-1) (c0 (-1) 1 1 (AseqT (-1) 1 (fun _ => 1) 0) 1) +
            1 * AseqT (-1) 1 (fun _ => 1) 0 *
              U (-1) (((1 - c0 (-1) 1 1 (AseqT (-1) 1 (fun _ => 1) 0) 1) • ![1, 0]) 0 +
                2 * ((1 - c0 (-1) 1 1 (AseqT (-1) 1 (fun _ => 1) 0) 1) • ![1, 0]) 1) =
          AseqT (-1) 1 (fun _ => 1) (0 + 1) * U (-1) 1) := by
  have hA1 : AseqT (-1) 1 (fun _ => 1) (0 + 1) = 4 := by
    have hkap : kap (1 * AseqT (-1) 1 (fun _ => 1) 0) (-1) 1 = 1 := by
      show kap (1 * (1 : ℝ)) (-1) 1 = 1
      unfold kap
      simp [Real.one_rpow]
    show nextA (-1) 1 1 (AseqT (-1) 1 (fun _ => 1) 0) = 4
    unfold nextA
    rw [hkap, show (1 : ℝ) - -1 = 2 by norm_num, Real.rpow_two]
    norm_num
  refine ⟨by norm_num, by norm_num, one_pos, fun _ => one_pos, one_pos,
    fun _ z t _ _ => by
      show t * z 0 + 2 * (t * z 1) = t * (z 0 + 2 * z 1)
      ring,
    fun _ => by simp,
    fun _ => by rw [Fin.sum_univ_two]; simp,
    fun _ => by simp,
    fun hb => by
      have h := hb 0 ![0, 1] (by simp [Fin.forall_fin_two])
      rw [Fin.sum_univ_two] at h
      norm_num [Matrix.cons_val_one, Matrix.head_cons] at h,
    fun hcon => ?_⟩
  have hb := hcon.1 (1 / 2) ![0, 1 / 2] (by norm_num)
    (by simp [Fin.forall_fin_two])
    (by rw [Fin.sum_univ_two]
        norm_num [Matrix.cons_val_one, Matrix.head_cons])
    (by norm_num [Matrix.cons_val_one, Matrix.head_cons])
  have hUhalf : U (-1) (1 / 2 : ℝ) = -2 := by
    unfold U
    norm_num [Real.rpow_neg_one]
  have hU1 : U (-1) (1 : ℝ) = -1 := by
    unfold U
    norm_num [Real.one_rpow]
  have hA0 : AseqT (-1) 1 (fun _ => 1) 0 = 1 := rfl
  have hUarg : U (-1) (0 + 2 * (1 / 2 : ℝ)) = -1 := by
    rw [show (0 : ℝ) + 2 * (1 / 2) = 1 by norm_num]
    exact hU1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hb
  norm_num [hUhalf, hUarg, hA0, hA1] at hb

end EZHorizonHist

end

#print axioms EZHorizonHist.dated_value
#print axioms EZHorizonHist.Mt_hom
#print axioms EZHorizonHist.hist_attained
#print axioms EZHorizonHist.dated_value_witness
#print axioms EZHorizonHist.dated_value_hbound_drop_NEGATIVE
