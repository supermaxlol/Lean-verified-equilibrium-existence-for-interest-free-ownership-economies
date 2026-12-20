import EISMarket

/-! Stage 673: the box condition of stage 672, proved for 669's saving function (672's paper-only input).

669's household with income `y`, impatience weight `γ > 0` and `ρ = 1 − 1/ψ < 1`, `ρ ≠ 0`, saves
`sav m = y κ/(1+κ)`, `κ = (γ m^ρ)^(1/(1−ρ))`, when its certainty equivalent per unit spent is `m`
(`y − c₀` of 669 `foc_solution`).

(i)   `sav_cont`, `sav_lt`, `sav_pos`: `sav` is continuous on `m > 0` with values in `(0, y)`.
(ii)  `box_exists`: for any `μ > 0`, `Y > 0` there is `lo ∈ (0, y]` with `lo ≤ sav m ≤ y` for every
      `m ∈ [μ/Y, μ/lo]`.
      `ρ > 0` (`ψ > 1`): `sav` increases in `m`, so `lo = sav (μ/Y)` works.
      `ρ < 0` (`ψ < 1`): `sav` decreases; at `m = μ/lo`, `κ = c lo^β` with `β = −ρ/(1−ρ) ∈ (0,1)`, and
      `lo = min(y/2, (y c/2)^(1/(1−β)))` works.
(iii) `eis_market`: stage 672's `market_step` with `σ k = sav k` and these `lo k`: the self-confirming market step
      exists for every elasticity, with no hypothesis on the saving functions left.
Status: PARTIAL. The box exists. The market step assumes equilibrium existence and value uniqueness for every positive budget vector. Those inputs are supplied. Kappa is defined from supplied parameters. Its level is not pinned. -/
noncomputable section
open Set Finset

namespace EISBox

/-- `κ` of stage 669. -/
def kap (γ ρ m : ℝ) : ℝ := (γ * m ^ ρ) ^ (1 / (1 - ρ))

/-- Saving at certainty equivalent per unit `m`. -/
def sav (y γ ρ m : ℝ) : ℝ := y * kap γ ρ m / (1 + kap γ ρ m)

lemma kap_pos {γ ρ m : ℝ} (hγ : 0 < γ) (hm : 0 < m) : 0 < kap γ ρ m :=
  Real.rpow_pos_of_pos (mul_pos hγ (Real.rpow_pos_of_pos hm ρ)) _

lemma sav_pos {y γ ρ m : ℝ} (hy : 0 < y) (hγ : 0 < γ) (hm : 0 < m) : 0 < sav y γ ρ m := by
  have := kap_pos (ρ := ρ) hγ hm
  unfold sav; positivity

lemma sav_lt {y γ ρ m : ℝ} (hy : 0 < y) (hγ : 0 < γ) (hm : 0 < m) : sav y γ ρ m < y := by
  have := kap_pos (ρ := ρ) hγ hm
  unfold sav; rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- `y κ/(1+κ)` is increasing in `κ ≥ 0`. -/
lemma frac_mono {y κ₁ κ₂ : ℝ} (hy : 0 ≤ y) (h1 : 0 ≤ κ₁) (h12 : κ₁ ≤ κ₂) :
    y * κ₁ / (1 + κ₁) ≤ y * κ₂ / (1 + κ₂) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- `y κ/(1+κ) ≥ y min(κ,1)/2`. -/
lemma frac_ge {y κ : ℝ} (hy : 0 ≤ y) (hκ : 0 ≤ κ) : y * min κ 1 / 2 ≤ y * κ / (1 + κ) := by
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  rcases le_total κ 1 with h | h
  · rw [min_eq_left h]; nlinarith [mul_nonneg (mul_nonneg hy hκ) (sub_nonneg.2 h)]
  · rw [min_eq_right h]; nlinarith [mul_nonneg hy (sub_nonneg.2 h)]

/-- (i) Continuity on positive `m`. -/
theorem sav_cont {y γ ρ : ℝ} (hγ : 0 < γ) : ContinuousOn (sav y γ ρ) (Ioi 0) := by
  have h1 : ContinuousOn (fun m : ℝ => γ * m ^ ρ) (Ioi 0) :=
    continuousOn_const.mul ((continuousOn_id.rpow_const fun m hm => Or.inl (ne_of_gt hm)))
  have h2 : ContinuousOn (kap γ ρ) (Ioi 0) := by
    refine ContinuousOn.rpow_const h1 fun m hm => Or.inl ?_
    exact (mul_pos hγ (Real.rpow_pos_of_pos hm ρ)).ne'
  unfold sav
  exact (continuousOn_const.mul h2).div (continuousOn_const.add h2)
    fun m hm => (by linarith [kap_pos (ρ := ρ) hγ (show (0 : ℝ) < m from hm)] : (1 : ℝ) + kap γ ρ m ≠ 0)

/-- `kap` at `μ / lo` for `ρ < 0`. -/
lemma kap_at {γ ρ μ lo : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (hlo : 0 < lo) (_hρ1 : ρ < 1) :
    kap γ ρ (μ / lo) = (γ * μ ^ ρ) ^ (1 / (1 - ρ)) * lo ^ (-ρ / (1 - ρ)) := by
  unfold kap
  have hA : 0 < γ * μ ^ ρ := mul_pos hγ (Real.rpow_pos_of_pos hμ ρ)
  rw [Real.div_rpow hμ.le hlo.le, mul_div_assoc', div_eq_mul_inv, Real.mul_rpow hA.le
    (inv_nonneg.2 (Real.rpow_pos_of_pos hlo ρ).le), Real.inv_rpow (Real.rpow_pos_of_pos hlo ρ).le,
    ← Real.rpow_mul hlo.le, ← Real.rpow_neg hlo.le]
  · congr 2; ring

/-- (ii) The box exists. -/
theorem box_exists {y γ ρ μ Y : ℝ} (hy : 0 < y) (hγ : 0 < γ) (hρ1 : ρ < 1) (hμ : 0 < μ) (hY : 0 < Y) :
    ∃ lo, 0 < lo ∧ lo ≤ y ∧ ∀ m ∈ Icc (μ / Y) (μ / lo), sav y γ ρ m ∈ Icc lo y := by
  have ha : 0 < μ / Y := div_pos hμ hY
  have hψ : 0 < 1 / (1 - ρ) := by apply div_pos one_pos; linarith
  rcases le_or_gt 0 ρ with hρ | hρ
  · refine ⟨sav y γ ρ (μ / Y), sav_pos hy hγ ha, (sav_lt hy hγ ha).le, fun m hm => ?_⟩
    have hm0 : 0 < m := ha.trans_le hm.1
    refine ⟨?_, (sav_lt hy hγ hm0).le⟩
    unfold sav
    refine frac_mono hy.le (kap_pos hγ ha).le ?_
    unfold kap
    exact Real.rpow_le_rpow (mul_pos hγ (Real.rpow_pos_of_pos ha ρ)).le
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hm.1 hρ) hγ.le) hψ.le
  · set c := (γ * μ ^ ρ) ^ (1 / (1 - ρ)) with hc
    set β := -ρ / (1 - ρ) with hβ
    have hc0 : 0 < c := Real.rpow_pos_of_pos (mul_pos hγ (Real.rpow_pos_of_pos hμ ρ)) _
    have hβ0 : 0 < β := div_pos (by linarith) (by linarith)
    have hβ1 : β < 1 := by rw [hβ, div_lt_one (by linarith)]; linarith
    set d := (y * c / 2) ^ (1 / (1 - β)) with hd
    have hd0 : 0 < d := Real.rpow_pos_of_pos (by positivity) _
    set lo := min (y / 2) d with hlo
    have hlo0 : 0 < lo := lt_min (by linarith) hd0
    refine ⟨lo, hlo0, (min_le_left _ _).trans (by linarith), fun m hm => ?_⟩
    have hm0 : 0 < m := ha.trans_le hm.1
    refine ⟨?_, (sav_lt hy hγ hm0).le⟩
    -- `sav` decreases: compare with `m = μ/lo`
    have hb : 0 < μ / lo := div_pos hμ hlo0
    have hk : kap γ ρ (μ / lo) ≤ kap γ ρ m := by
      unfold kap
      exact Real.rpow_le_rpow (mul_pos hγ (Real.rpow_pos_of_pos hb ρ)).le
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm0 hm.2 hρ.le) hγ.le) hψ.le
    have hs : sav y γ ρ (μ / lo) ≤ sav y γ ρ m := frac_mono hy.le (kap_pos hγ hb).le hk
    refine le_trans ?_ hs
    unfold sav
    refine le_trans ?_ (frac_ge hy.le (kap_pos hγ hb).le)
    rw [kap_at hγ hμ hlo0 hρ1, ← hc, ← hβ]
    -- `lo ≤ y min(c lo^β, 1)/2`
    rcases le_total (c * lo ^ β) 1 with h | h
    · rw [min_eq_left h]
      have hpow : lo ^ (1 - β) ≤ y * c / 2 := by
        calc lo ^ (1 - β) ≤ d ^ (1 - β) :=
              Real.rpow_le_rpow hlo0.le (min_le_right _ _) (by linarith)
          _ = y * c / 2 := by
              rw [hd, ← Real.rpow_mul (by positivity), div_mul_cancel₀ 1 (by linarith : (1 : ℝ) - β ≠ 0),
                Real.rpow_one]
      have hsplit : lo = lo ^ (1 - β) * lo ^ β := by
        rw [← Real.rpow_add hlo0, sub_add_cancel, Real.rpow_one]
      have hlb : 0 ≤ lo ^ β := (Real.rpow_pos_of_pos hlo0 β).le
      calc lo = lo ^ (1 - β) * lo ^ β := hsplit
        _ ≤ y * c / 2 * lo ^ β := mul_le_mul_of_nonneg_right hpow hlb
        _ = y * (c * lo ^ β) / 2 := by ring
    · rw [min_eq_right h, mul_one]
      exact min_le_left _ _

open EISMarket in
/-- (iii) The market step for 669's saving functions, no hypothesis on `σ` left. -/
theorem eis_market {K J : Type*} [Fintype K] [Fintype J] [Nonempty K] {M : K → (J → ℝ) → ℝ}
    (hM : ∀ k, Continuous (M k))
    (hhom : ∀ k (z : J → ℝ) (t : ℝ), (∀ j, 0 ≤ z j) → 0 < t → M k (t • z) = t * M k z)
    (hmono : ∀ k (z z' : J → ℝ), (∀ j, 0 ≤ z j) → (∀ j, z j ≤ z' j) → M k z ≤ M k z')
    (hμ : ∀ k, 0 < M k (fun _ => 1))
    {y γ ρ : K → ℝ} (hy : ∀ k, 0 < y k) (hγ : ∀ k, 0 < γ k) (hρ1 : ∀ k, ρ k < 1)
    (hexist : ∀ B : K → ℝ, (∀ k, 0 < B k) → ∃ x q, FEq M B x q)
    (hval : ∀ B : K → ℝ, (∀ k, 0 < B k) → ∀ x q x' q', FEq M B x q → FEq M B x' q' →
      ∀ k, M k (x k) = M k (x' k)) :
    ∃ B : K → ℝ, (∀ k, 0 < B k ∧ B k ≤ y k) ∧ ∃ x q, FEq M B x q ∧
      (∀ k, B k = sav (y k) (γ k) (ρ k) (M k (x k) / B k)) ∧
      ∀ k (z : J → ℝ), (∀ j, 0 ≤ z j) → M k z ≤ M k (x k) / B k * ∑ j, q j * z j := by
  have hY : 0 < ∑ i, y i := sum_pos (fun k _ => hy k) univ_nonempty
  choose lo hlo hly hbox using fun k => box_exists (hy k) (hγ k) (hρ1 k) (hμ k) hY
  have hpos : ∀ B ∈ box lo y, ∀ k, 0 < B k := fun B hB k => (hlo k).trans_le (hB k (mem_univ k)).1
  obtain ⟨B, hB, x, q, hF, hfix, hbpb⟩ := market_step hM hhom hmono hμ hlo hly
    (fun B hB => hexist B (hpos B hB)) (fun B hB => hval B (hpos B hB))
    (σ := fun k => sav (y k) (γ k) (ρ k))
    (fun k => (sav_cont (hγ k)).mono fun m hm =>
      (show (0 : ℝ) < m from (div_pos (hμ k) hY).trans_le hm.1))
    hbox
  exact ⟨B, fun k => ⟨hpos B hB k, (hB k (mem_univ k)).2⟩, x, q, hF, hfix, hbpb⟩

/-! ## Concrete witness and NEGATIVE for `eis_market`

One household and one issue (`Fin 1`), value `M k z = z 0`,
`y = γ = 1`. At every positive budget, `x = 1`, `q = B` is an
equilibrium and equilibrium values are unique, as checked in the
two model lemmas. The witness takes `ρ = 1 / 2` and applies
`eis_market` by name. The NEGATIVE keeps the same household, issue,
`M`, `y` and `γ`, with `hM`, `hhom`, `hmono`, `hμ`, `hy`, `hγ`,
`hexist` and `hval` retained, but takes `ρ = 2`, dropping the named
hypothesis `hρ1`; then `sav 1 1 2 (1 / B) = B ^ 2 / (1 + B ^ 2)`,
which no budget `B ∈ (0, 1]` equals. -/

/-- Equilibria exist at every positive budget in the witness model. -/
lemma eis_market_model_hexist :
    ∀ B : Fin 1 → ℝ, (∀ k, 0 < B k) →
      ∃ x q, EISMarket.FEq (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) B x q := by
  intro B hB
  refine ⟨fun _ _ => (1 : ℝ), B, fun k j => zero_le_one,
    fun j => by simp [Fin.sum_univ_one], fun j => (hB j).le,
    fun k => by
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      simp [Fin.sum_univ_one],
    fun k z _hz hcost => ?_⟩
  have hk : k = 0 := Subsingleton.elim k 0
  subst hk
  simp only [Fin.sum_univ_one] at hcost
  have h1 : B 0 * z 0 < B 0 * 1 := by simpa using hcost
  show z 0 ≤ 1
  exact (lt_of_mul_lt_mul_left h1 (hB 0).le).le

/-- Equilibrium values are unique in the witness model. -/
lemma eis_market_model_hval :
    ∀ B : Fin 1 → ℝ, (∀ k, 0 < B k) →
      ∀ x q x' q', EISMarket.FEq (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) B x q →
        EISMarket.FEq (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) B x' q' →
        ∀ k, (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) k (x k) =
          (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) k (x' k) := by
  intro B _hB x q x' q' hF hF' k
  have hx : x 0 0 = 1 := by
    have h := hF.2.1 0
    simpa [Fin.sum_univ_one] using h
  have hx' : x' 0 0 = 1 := by
    have h := hF'.2.1 0
    simpa [Fin.sum_univ_one] using h
  have hk : k = 0 := Subsingleton.elim k 0
  subst hk
  show x 0 0 = x' 0 0
  rw [hx, hx']

/-- Non-vacuity witness for `eis_market` on the model above, with
`ρ = 1 / 2`; the headline is applied by name. -/
theorem eis_market_witness :
    ∃ B : Fin 1 → ℝ, (∀ k, 0 < B k ∧ B k ≤ 1) ∧
      ∃ x q, EISMarket.FEq (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) B x q ∧
        (∀ k, B k = sav 1 1 (1 / 2) (x k 0 / B k)) ∧
        ∀ k (z : Fin 1 → ℝ), (∀ j, 0 ≤ z j) →
          z 0 ≤ x k 0 / B k * ∑ j, q j * z j :=
  eis_market (M := fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0)
    (y := fun _ : Fin 1 => (1 : ℝ)) (γ := fun _ : Fin 1 => (1 : ℝ))
    (ρ := fun _ : Fin 1 => (1 / 2 : ℝ))
    (fun k => continuous_apply 0)
    (fun k z t _ _ => by simp [Pi.smul_apply, smul_eq_mul])
    (fun k z z' _ hz' => hz' 0)
    (fun k => one_pos)
    (fun k => one_pos)
    (fun k => one_pos)
    (fun k => by norm_num)
    eis_market_model_hexist
    eis_market_model_hval

/-- NEGATIVE for `eis_market`: same model as the witness except
`ρ = 2`, with every other hypothesis retained but the named
hypothesis `hρ1` dropped. -/
theorem eis_market_hρ1_drop_NEGATIVE :
    (∀ k : Fin 1, Continuous ((fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) k)) ∧
    (∀ (k : Fin 1) (z : Fin 1 → ℝ) (t : ℝ), (∀ j, 0 ≤ z j) → 0 < t →
      (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) k (t • z) =
        t * (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) k z) ∧
    (∀ (k : Fin 1) (z z' : Fin 1 → ℝ), (∀ j, 0 ≤ z j) → (∀ j, z j ≤ z' j) →
      (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) k z ≤
        (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) k z') ∧
    (∀ k : Fin 1, 0 < (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) k (fun _ => 1)) ∧
    (∀ k : Fin 1, 0 < (fun _ : Fin 1 => (1 : ℝ)) k) ∧
    (∀ k : Fin 1, 0 < (fun _ : Fin 1 => (1 : ℝ)) k) ∧
    ¬ (∀ k : Fin 1, (fun _ : Fin 1 => (2 : ℝ)) k < 1) ∧
    (∀ B : Fin 1 → ℝ, (∀ k, 0 < B k) →
      ∃ x q, EISMarket.FEq (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) B x q) ∧
    (∀ B : Fin 1 → ℝ, (∀ k, 0 < B k) →
      ∀ x q x' q', EISMarket.FEq (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) B x q →
        EISMarket.FEq (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) B x' q' →
        ∀ k, (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) k (x k) =
          (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) k (x' k)) ∧
    ¬ ∃ B : Fin 1 → ℝ, (∀ k, 0 < B k ∧ B k ≤ 1) ∧
      ∃ x q, EISMarket.FEq (fun _ : Fin 1 => fun z : Fin 1 → ℝ => z 0) B x q ∧
        (∀ k, B k = sav 1 1 2 (x k 0 / B k)) ∧
        ∀ k (z : Fin 1 → ℝ), (∀ j, 0 ≤ z j) →
          z 0 ≤ x k 0 / B k * ∑ j, q j * z j := by
  refine ⟨fun k => continuous_apply 0,
    fun k z t _ _ => by simp [Pi.smul_apply, smul_eq_mul],
    fun k z z' _ hz' => hz' 0, fun k => one_pos, fun k => one_pos,
    fun k => one_pos, ?_, eis_market_model_hexist, eis_market_model_hval, ?_⟩
  · intro hρ1
    have h := hρ1 0
    norm_num at h
  · rintro ⟨B, hB, x, q, hF, hfix, -⟩
    have hx : x 0 0 = 1 := by
      have h := hF.2.1 0
      simpa [Fin.sum_univ_one] using h
    have hfix0 := hfix 0
    rw [hx] at hfix0
    have hkap : kap 1 2 (1 / B 0) = B 0 ^ 2 := by
      unfold kap
      rw [show (1 : ℝ) / (1 - 2) = -1 by norm_num, Real.rpow_neg_one, one_mul,
        Real.rpow_two, div_pow, one_pow, one_div, inv_inv]
    have hsav : sav 1 1 2 (1 / B 0) = B 0 ^ 2 / (1 + B 0 ^ 2) := by
      unfold sav
      rw [hkap, one_mul]
    rw [hsav] at hfix0
    have hden : (0 : ℝ) < 1 + B 0 ^ 2 := by nlinarith [sq_nonneg (B 0)]
    rw [eq_div_iff hden.ne'] at hfix0
    have hcube : (0 : ℝ) < B 0 ^ 3 := pow_pos (hB 0).1 3
    have hsqle : B 0 ^ 2 ≤ B 0 := by
      nlinarith [mul_nonneg (hB 0).1.le (show (0 : ℝ) ≤ 1 - B 0 by linarith [(hB 0).2])]
    nlinarith [hfix0, hcube, hsqle]

end EISBox

end

#print axioms EISBox.box_exists
#print axioms EISBox.eis_market
#print axioms EISBox.eis_market_witness
#print axioms EISBox.eis_market_hρ1_drop_NEGATIVE
