import HeterogeneousCRRA

/-! Stage 482: uniqueness for every mixture of CES households, including complements.

Stage 478 proved uniqueness of the joint issue equilibrium only when every household has
elasticity `σ_h ≥ 1` (gross substitutes). Stage 471 covered `0 < σ < 1` only for one common
elasticity. Here the households have any elasticities `σ_h > 0`, any weights and any wealth.

Argument (monotonicity, no gross substitution needed). For two equilibria `q, q'` put
`E = Σ_j (D(q)_j − D(q')_j)(q_j − q'_j)`.
* Supply side: `D(q)_j = s_j(q_j)` with `s_j = min(θ_j q, K_j)` nondecreasing, so `E ≥ 0`.
* Household side (`house`): for one CES household with `r_j = q'_j/q_j` and `u_j = a_j q_j^(1−σ)`,
  `E_h = 2W − W·(B/A + C/V)` with `A = Σu`, `B = Σu r`, `C = Σu r^(−σ)`, `V = Σu r·r^(−σ)`.
  The weighted Chebyshev sum inequality (`cheb_id`, `r` increasing against `r^(−σ)` decreasing)
  gives `A V ≤ B C`, hence `B/A + C/V ≥ B/A + A/B ≥ 2` and `E_h ≤ 0`.
* So `E = 0`, every `E_h = 0`, and for a household with `W > 0` equality forces `A = B` and
  Chebyshev equality, so all `r_j` are equal and then equal to 1: `q = q'`.

(i) `cheb_id`, `cheb_le`, `cheb_eq`: Chebyshev's sum inequality with weights and its equality case.
(ii) `house`: the household inequality and its equality case.
(iii) `hetero_unique_pos`: uniqueness for any households with `σ_h > 0`.
(iv) `crra_hetero_unique_all`: CRRA households with ANY `γ_h > 0` and any positive beliefs: the
     equilibrium (which exists by 478) is unique. This closes the `γ_h > 1` case left open in 478.

At `σ = 0` (perfect complements) uniqueness fails (471 example), so `σ_h > 0` cannot be dropped. -/
noncomputable section
open scoped BigOperators
open Real

namespace ComplementUniqueness
open JointProduction MultiIssueEquilibrium CrossPriceUniqueness HeterogeneousCRRA StateContingentCRRA

variable {J : Type*} [Fintype J]

theorem cheb_id (u r f : J → ℝ) :
    2 * ((∑ j, u j) * (∑ j, u j * r j * f j) - (∑ j, u j * r j) * (∑ j, u j * f j))
      = ∑ j, ∑ k, u j * u k * ((r j - r k) * (f j - f k)) := by
  have e : ∀ j k, u j * u k * ((r j - r k) * (f j - f k))
      = (u j * (u k * r k * f k) - u j * r j * (u k * f k))
        + (u k * (u j * r j * f j) - u k * r k * (u j * f j)) := fun j k => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Oppositely ordered pair: `r` increasing, `r^(−σ)` decreasing. -/
theorem pair_nonpos {x y σ : ℝ} (hx : 0 < x) (hy : 0 < y) (hσ : 0 < σ) :
    (x - y) * (x ^ (-σ) - y ^ (-σ)) ≤ 0 ∧ ((x - y) * (x ^ (-σ) - y ^ (-σ)) = 0 → x = y) := by
  have hn : -σ < 0 := by linarith
  rcases lt_trichotomy x y with h | h | h
  · have := Real.rpow_lt_rpow_of_neg hx h hn
    refine ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith), fun h0 => ?_⟩
    have : (x - y) * (x ^ (-σ) - y ^ (-σ)) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  · subst h; simp
  · have := Real.rpow_lt_rpow_of_neg hy h hn
    refine ⟨mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith), fun h0 => ?_⟩
    have : (x - y) * (x ^ (-σ) - y ^ (-σ)) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith

theorem cheb_le {u r : J → ℝ} {σ : ℝ} (hu : ∀ j, 0 < u j) (hr : ∀ j, 0 < r j) (hσ : 0 < σ) :
    (∑ j, u j) * (∑ j, u j * r j * r j ^ (-σ)) ≤ (∑ j, u j * r j) * (∑ j, u j * r j ^ (-σ)) := by
  have h := cheb_id u r (fun j => r j ^ (-σ))
  have : ∑ j, ∑ k, u j * u k * ((r j - r k) * (r j ^ (-σ) - r k ^ (-σ))) ≤ 0 :=
    Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun k _ =>
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (hu j) (hu k)).le (pair_nonpos (hr j) (hr k) hσ).1
  linarith

theorem cheb_eq {u r : J → ℝ} {σ : ℝ} (hu : ∀ j, 0 < u j) (hr : ∀ j, 0 < r j) (hσ : 0 < σ)
    (heq : (∑ j, u j) * (∑ j, u j * r j * r j ^ (-σ)) = (∑ j, u j * r j) * (∑ j, u j * r j ^ (-σ)))
    (j k : J) : r j = r k := by
  have h := cheb_id u r (fun j => r j ^ (-σ))
  have hz : ∑ j, ∑ k, u j * u k * ((r j - r k) * (r j ^ (-σ) - r k ^ (-σ))) = 0 := by
    rw [← h, heq, sub_self, mul_zero]
  have hterm : ∀ j, ∑ k, u j * u k * ((r j - r k) * (r j ^ (-σ) - r k ^ (-σ))) ≤ 0 :=
    fun j => Finset.sum_nonpos fun k _ =>
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (hu j) (hu k)).le (pair_nonpos (hr j) (hr k) hσ).1
  have hj := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hterm j).1 hz j (Finset.mem_univ _)
  have hk := (Finset.sum_eq_zero_iff_of_nonpos fun k _ =>
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (hu j) (hu k)).le
        (pair_nonpos (hr j) (hr k) hσ).1).1 hj k (Finset.mem_univ _)
  rcases mul_eq_zero.1 hk with h0 | h0
  · exact absurd h0 (mul_pos (hu j) (hu k)).ne'
  · exact (pair_nonpos (hr j) (hr k) hσ).2 h0

/-- One CES household: the monotonicity inequality and its equality case. -/
theorem house [Nonempty J] {W σ : ℝ} {a q q' : J → ℝ} (hW : 0 ≤ W) (hσ : 0 < σ)
    (ha : ∀ k, 0 < a k) (hq : ∀ k, 0 < q k) (hq' : ∀ k, 0 < q' k) :
    ∑ j, (cesDemand W σ a q j - cesDemand W σ a q' j) * (q j - q' j) ≤ 0 ∧
    (0 < W → ∑ j, (cesDemand W σ a q j - cesDemand W σ a q' j) * (q j - q' j) = 0 → q = q') := by
  set u : J → ℝ := fun j => a j * q j ^ (1 - σ) with hu_def
  set r : J → ℝ := fun j => q' j / q j with hr_def
  have hu : ∀ j, 0 < u j := fun j => mul_pos (ha j) (rpow_pos_of_pos (hq j) _)
  have hr : ∀ j, 0 < r j := fun j => div_pos (hq' j) (hq j)
  have hqr : ∀ j, q' j = q j * r j := fun j => by
    simp only [hr_def]; field_simp [(hq j).ne']
  have hsplit : ∀ x : ℝ, 0 < x → x ^ (1 - σ) = x * x ^ (-σ) := fun x hx => by
    rw [show (1 : ℝ) - σ = 1 + -σ by ring, rpow_add hx, rpow_one]
  have hmul : ∀ j (z : ℝ), (q j * r j) ^ z = q j ^ z * r j ^ z := fun j z =>
    mul_rpow (hq j).le (hr j).le
  set A := ∑ j, u j
  set B := ∑ j, u j * r j
  set C := ∑ j, u j * r j ^ (-σ)
  set V := ∑ j, u j * r j * r j ^ (-σ)
  have hA : 0 < A := Finset.sum_pos (fun j _ => hu j) Finset.univ_nonempty
  have hB : 0 < B := Finset.sum_pos (fun j _ => mul_pos (hu j) (hr j)) Finset.univ_nonempty
  have hC : 0 < C := Finset.sum_pos (fun j _ => mul_pos (hu j) (rpow_pos_of_pos (hr j) _))
    Finset.univ_nonempty
  have hV : 0 < V := Finset.sum_pos (fun j _ => mul_pos (mul_pos (hu j) (hr j))
    (rpow_pos_of_pos (hr j) _)) Finset.univ_nonempty
  have hden : cesDen σ a q = A := rfl
  have hden' : cesDen σ a q' = V := by
    unfold cesDen
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hqr j, hmul, hsplit (r j) (hr j)]
    simp only [hu_def]; ring
  -- the four spending terms
  have t1 : ∀ j, q j * cesDemand W σ a q j = W * u j / A := fun j => by
    unfold cesDemand; rw [hden]; simp only [hu_def]; rw [hsplit (q j) (hq j)]; ring
  have t2 : ∀ j, q' j * cesDemand W σ a q' j = W * (u j * r j * r j ^ (-σ)) / V := fun j => by
    unfold cesDemand; rw [hden', hqr j, hmul]; simp only [hu_def]; rw [hsplit (q j) (hq j)]; ring
  have t3 : ∀ j, q' j * cesDemand W σ a q j = W * (u j * r j) / A := fun j => by
    unfold cesDemand; rw [hden, hqr j]; simp only [hu_def]; rw [hsplit (q j) (hq j)]; ring
  have t4 : ∀ j, q j * cesDemand W σ a q' j = W * (u j * r j ^ (-σ)) / V := fun j => by
    unfold cesDemand; rw [hden', hqr j, hmul]; simp only [hu_def]; rw [hsplit (q j) (hq j)]; ring
  have hE : ∑ j, (cesDemand W σ a q j - cesDemand W σ a q' j) * (q j - q' j)
      = W * A / A + W * V / V - W * B / A - W * C / V := by
    have e : ∀ j, (cesDemand W σ a q j - cesDemand W σ a q' j) * (q j - q' j)
        = q j * cesDemand W σ a q j + q' j * cesDemand W σ a q' j
          - q' j * cesDemand W σ a q j - q j * cesDemand W σ a q' j := fun j => by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, t1, t2, t3, t4,
      ← Finset.sum_div, ← Finset.mul_sum]
    rfl
  have hE' : ∑ j, (cesDemand W σ a q j - cesDemand W σ a q' j) * (q j - q' j)
      = -W * (B * V * B + C * A * B - 2 * A * V * B) / (A * V * B) := by
    rw [hE]; field_simp; ring
  have hch := cheb_le hu hr hσ
  have key : B * V * B + C * A * B - 2 * A * V * B = (A - B) ^ 2 * V + A * (C * B - A * V) := by
    ring
  have hnn : 0 ≤ B * V * B + C * A * B - 2 * A * V * B := by
    rw [key]
    have : 0 ≤ C * B - A * V := by nlinarith
    positivity
  refine ⟨?_, fun hW0 hz => ?_⟩
  · rw [hE']
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith
  · rw [hE'] at hz
    have hz' : B * V * B + C * A * B - 2 * A * V * B = 0 := by
      rcases div_eq_zero_iff.1 hz with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h (by linarith)
        · exact h
      · exact absurd h (by positivity)
    rw [key] at hz'
    have h1 : 0 ≤ (A - B) ^ 2 * V := by positivity
    have h2 : 0 ≤ A * (C * B - A * V) := mul_nonneg hA.le (by nlinarith)
    have hAB : (A - B) ^ 2 * V = 0 := by linarith
    have hAB' : A = B := by
      have := (mul_eq_zero.1 hAB).resolve_right hV.ne'
      nlinarith [sq_nonneg (A - B), pow_eq_zero_iff (n := 2) (a := A - B) two_ne_zero |>.1 this]
    have hCB : A * V = B * C := by
      have : A * (C * B - A * V) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hA.ne'
      linarith
    have hconst := cheb_eq hu hr hσ hCB
    obtain ⟨j0⟩ := (inferInstance : Nonempty J)
    have hB' : B = r j0 * A := by
      simp only [B, A, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hconst j j0]; ring
    have hr1 : r j0 = 1 := by
      have : r j0 * A = 1 * A := by rw [← hB', ← hAB', one_mul]
      exact mul_right_cancel₀ hA.ne' this
    funext j
    rw [hqr j, hconst j j0, hr1, mul_one]

theorem supply_mono {θ K x y : ℝ} (hθ : 0 < θ) :
    0 ≤ (supplyAt θ K x - supplyAt θ K y) * (x - y) := by
  unfold supplyAt
  rcases le_total x y with h | h
  · have : min (θ * x) K ≤ min (θ * y) K := min_le_min_right K (mul_le_mul_of_nonneg_left h hθ.le)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have : min (θ * y) K ≤ min (θ * x) K := min_le_min_right K (mul_le_mul_of_nonneg_left h hθ.le)
    exact mul_nonneg (by linarith) (by linarith)

variable {Hh : Type*} [Fintype Hh]

/-- (iii) Uniqueness for any mixture of CES households with positive elasticities. -/
theorem hetero_unique_pos [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {W σ : Hh → ℝ} {a : Hh → J → ℝ} (hW : ∀ h, 0 ≤ W h) (hσ : ∀ h, 0 < σ h)
    (ha : ∀ h k, 0 < a h k) {q q' : J → ℝ}
    (h1 : MultiJoint θ K (aggDemand W σ a) q) (h2 : MultiJoint θ K (aggDemand W σ a) q') :
    q = q' := by
  have hq := h1.price_pos
  have hq' := h2.price_pos
  set e : Hh → ℝ := fun h =>
    ∑ j, (cesDemand (W h) (σ h) (a h) q j - cesDemand (W h) (σ h) (a h) q' j) * (q j - q' j)
  have hsum : ∑ j, (aggDemand W σ a q j - aggDemand W σ a q' j) * (q j - q' j) = ∑ h, e h := by
    simp only [e]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold aggDemand
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  have hsup : 0 ≤ ∑ j, (aggDemand W σ a q j - aggDemand W σ a q' j) * (q j - q' j) := by
    refine Finset.sum_nonneg fun j _ => ?_
    rw [h1.clears j, h2.clears j]
    exact supply_mono (hθ j)
  have hle : ∀ h, e h ≤ 0 := fun h => (house (hW h) (hσ h) (ha h) hq hq').1
  have he0 : ∑ h, e h = 0 :=
    le_antisymm (Finset.sum_nonpos fun h _ => hle h) (hsum ▸ hsup)
  have heach := (Finset.sum_eq_zero_iff_of_nonpos fun h _ => hle h).1 he0
  -- some household has positive wealth, since demand equals a positive supply
  obtain ⟨j0⟩ := (inferInstance : Nonempty J)
  have hpos : 0 < aggDemand W σ a q j0 := by
    rw [h1.clears j0]; unfold supplyAt
    exact lt_min (mul_pos (hθ j0) (hq j0)) (hK j0)
  obtain ⟨h0, hW0⟩ : ∃ h, 0 < W h := by
    by_contra hc
    push Not at hc
    have : aggDemand W σ a q j0 = 0 := by
      unfold aggDemand
      refine Finset.sum_eq_zero fun h _ => ?_
      have : W h = 0 := le_antisymm (hc h) (hW h)
      unfold cesDemand; rw [this]; simp
    linarith
  exact (house (hW h0) (hσ h0) (ha h0) hq hq').2 hW0 (heach h0 (Finset.mem_univ _))

/-- (iv) CRRA households with any risk aversion `γ_h > 0` and any positive beliefs. -/
theorem crra_hetero_unique_all [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) {S γ : Hh → ℝ} {pb : Hh → J → ℝ} {x : J → ℝ} (hS : ∀ h, 0 ≤ S h)
    (hγ : ∀ h, 0 < γ h) (hpb : ∀ h j, 0 < pb h j) (hx : ∀ j, 0 < x j) {q q' : J → ℝ}
    (h1 : MultiJoint θ K (crraDemand S γ pb x) q) (h2 : MultiJoint θ K (crraDemand S γ pb x) q') :
    q = q' :=
  hetero_unique_pos θ K hθ hK hS (fun h => div_pos one_pos (hγ h))
    (fun h => weights_pos (γ := γ h) (hpb h) hx) h1 h2

/-- Existence and uniqueness together, for any `γ_h > 0`. -/
theorem crra_hetero_exists_unique [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) {S γ : Hh → ℝ} {pb : Hh → J → ℝ} {x : J → ℝ} (hS : ∀ h, 0 ≤ S h)
    (hγ : ∀ h, 0 < γ h) (hpb : ∀ h j, 0 < pb h j) (hx : ∀ j, 0 < x j) (h0 : Hh)
    (hS0 : 0 < S h0) : ∃! q, MultiJoint θ K (crraDemand S γ pb x) q := by
  obtain ⟨q, hq⟩ := crra_hetero_exists θ K hθ hK hS hγ hpb hx h0 hS0
  exact ⟨q, hq, fun q' hq' => (crra_hetero_unique_all θ K hθ hK hS hγ hpb hx hq hq').symm⟩


/-- Witness for `crra_hetero_exists_unique`: two issues and two households,
`θ = K = 1`, savings `![1, 2]`, risk aversions `![2, 3]` (both above log,
the case stage 478 left open), beliefs `1/2`, payoffs `1`, distinguished
household `0`; every hypothesis is checked and
`crra_hetero_exists_unique` is applied. -/
theorem crra_hetero_exists_unique_witness :
    (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧
      (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧
      (∀ h, 0 ≤ (![1, 2] : Fin 2 → ℝ) h) ∧
      (∀ h, 0 < (![2, 3] : Fin 2 → ℝ) h) ∧
      (∀ h j, 0 < (fun _ _ : Fin 2 => (1 / 2 : ℝ)) h j) ∧
      (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧
      (0 : ℝ) < (![1, 2] : Fin 2 → ℝ) 0 ∧
      ∃! q, MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
        (crraDemand (![1, 2] : Fin 2 → ℝ) (![2, 3] : Fin 2 → ℝ)
          (fun _ _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))) q := by
  exact ⟨fun _ => one_pos, fun _ => one_pos,
    fun h => by fin_cases h <;> norm_num,
    fun h => by fin_cases h <;> norm_num,
    fun _ _ => by norm_num, fun _ => one_pos, by norm_num,
    crra_hetero_exists_unique _ _ (fun _ => one_pos) (fun _ => one_pos)
      (fun h => by fin_cases h <;> norm_num)
      (fun h => by fin_cases h <;> norm_num)
      (fun _ _ => by norm_num) (fun _ => one_pos) 0 (by norm_num)⟩

/-- NEGATIVE for `crra_hetero_exists_unique`: same two issues, `θ = K = 1`,
risk aversions `![2, 3]`, beliefs `1/2`, payoffs `1`, but the named
hypothesis `hS0` (`0 < S h0`) is dropped with every savings at `0` (while
`0 ≤ S h` still holds). Aggregate demand is then `0` while supply at
positive prices is positive, so no equilibrium exists. -/
theorem crra_hetero_exists_unique_NEGATIVE :
    (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧
      (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧
      (∀ h, 0 ≤ (fun _ : Fin 2 => (0 : ℝ)) h) ∧
      (∀ h, 0 < (![2, 3] : Fin 2 → ℝ) h) ∧
      (∀ h j, 0 < (fun _ _ : Fin 2 => (1 / 2 : ℝ)) h j) ∧
      (∀ j, 0 < (fun _ : Fin 2 => (1 : ℝ)) j) ∧
      ¬ (0 : ℝ) < (fun _ : Fin 2 => (0 : ℝ)) 0 ∧
      ¬ ∃! q, MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
        (crraDemand (fun _ : Fin 2 => (0 : ℝ)) (![2, 3] : Fin 2 → ℝ)
          (fun _ _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))) q := by
  refine ⟨fun _ => one_pos, fun _ => one_pos, fun _ => le_rfl,
    fun h => by fin_cases h <;> norm_num,
    fun _ _ => by norm_num, fun _ => one_pos, by norm_num, fun h => ?_⟩
  obtain ⟨q, hq, -⟩ := h
  have hc := hq.clears 0
  have hp := hq.price_pos 0
  simp only [crraDemand, aggDemand, cesDemand, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    zero_mul, zero_div, add_zero] at hc
  have hsup : 0 < supplyAt ((fun _ : Fin 2 => (1 : ℝ)) 0)
      ((fun _ : Fin 2 => (1 : ℝ)) 0) (q 0) := by
    unfold supplyAt; simp only []; exact lt_min (by simpa using hp) one_pos
  rw [hc] at hsup; exact lt_irrefl 0 hsup

end ComplementUniqueness

end

#print axioms ComplementUniqueness.cheb_id
#print axioms ComplementUniqueness.pair_nonpos
#print axioms ComplementUniqueness.cheb_le
#print axioms ComplementUniqueness.cheb_eq
#print axioms ComplementUniqueness.house
#print axioms ComplementUniqueness.supply_mono
#print axioms ComplementUniqueness.hetero_unique_pos
#print axioms ComplementUniqueness.crra_hetero_unique_all
#print axioms ComplementUniqueness.crra_hetero_exists_unique
#print axioms ComplementUniqueness.crra_hetero_exists_unique_witness
#print axioms ComplementUniqueness.crra_hetero_exists_unique_NEGATIVE
