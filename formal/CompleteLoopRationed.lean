/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopCRRAGeneric
import CompleteLoopChain

/-!
# Production when compute capacity binds

**Status: PROVED.**

On the production core output uses compute bought at unit cost. When
firm demand at unit cost exceeds capacity, the compute market clears
above unit cost (B1) and firms get only the capacity. This file puts
that rationed output into the economy.

Output is `outR K = min (outY K) (capY K)`, where `capY K` is output with
compute at total capacity: below the switch the market is slack and
firms buy `computeAt K`; above it they get the capacity. Resources are
`resR K = (1 - δ) K + α outR K`.

- `clearQ`, `outR_market` (**PROVED**): the clearing quantity of the
  compute market (Stage 1247/B1) is `min (computeAt K) capacity`, and
  `outR K` is output at that quantity, so the economy's output is the
  market's.
- `resR_props` (**PROVED**): `resR` is positive, increasing, continuous,
  and falls per unit of capital, the four properties the CRRA equilibrium
  needs (`CompleteLoopCRRAGeneric`).
- `rationed_equilibrium` (**PROVED**): with CRRA owners, an
  infinite-horizon equilibrium on rationed output; at every date every
  owner's saving fraction is the CRRA optimum, the compute market clears
  at the date's price and quantity, compute is paid its output share,
  the rent `(p - unit cost) C` is nonnegative and positive exactly when
  capacity binds, and the rent pays the upkeep of a Stage 1139 project
  exactly when it covers it (W4).
- `rationed_witness`: `witY` (capacity 16), curvature 2, band
  `[1/64, 256]`; at capital 256 in the band capacity binds and the rent
  is positive.
- `pinned_price_fails_in_band_NEGATIVE`: at capital 256 no clearing at
  unit cost exists, so the production core's unrationed output is not
  feasible there.

**Limit.** Compute rent goes to nobody. When capacity binds, compute's whole share of output is counted as used up, so the rent leaves the economy. CompleteLoopTreeEconomy pays it to the owners of capital.
The rent is compared with the upkeep it could pay, but the goods balance does not pay it to anyone.

**Limit.** Part of the levy goes to nobody. The maintenance action raises four times the administration cost, and one times that cost is used. The whole levy is counted as used up. The rest stays in the institution's budget until a budget cut removes it.

The later tree files close both leaks: `CompleteLoopTreeRange` pays the rent to the owners of capital,
and `CompleteLoopVoteTight` and `CompleteLoopVoteTreeJoin` name every use of the levy.
-/

namespace CompleteLoopRationed

open Filter Topology Finset Set
open CompleteLoopProduction CompleteLoopCRRADated CRRAValueIteration CompleteLoopJoins
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  EndogenousLoopKappa CompleteLoopCore

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- Total compute capacity. -/
noncomputable def capTot (P : CanonicalPrimitives I κ J) : ℝ := ∑ j, P.cap j

/-- The production base `A K^α L^{1-α-γ}`. -/
noncomputable def bse (P : CanonicalPrimitives I κ J) (K : ℝ) : ℝ :=
  FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar

/-- Output with compute at total capacity. -/
noncomputable def capY (P : CanonicalPrimitives I κ J) (K : ℝ) : ℝ := bse P K * capTot P ^ P.γ

/-- **Rationed output.** -/
noncomputable def outR (P : CanonicalPrimitives I κ J) (K : ℝ) : ℝ := min (outY P K) (capY P K)

/-- Resources with rationed output. -/
noncomputable def resR (P : CanonicalPrimitives I κ J) (K : ℝ) : ℝ :=
  (1 - P.δ) * K + P.α * outR P K

section Props

variable {P : CanonicalPrimitives I κ J} (hP : Regular P)
include hP

theorem bse_pos {K : ℝ} (hK : 0 < K) : 0 < bse P K :=
  FirmOptimalComputeDemand.base_pos _ _ _ _ _ hP.A_pos hK hP.Lbar_pos

theorem bse_mono {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') : bse P K ≤ bse P K' := by
  unfold bse FirmOptimalComputeDemand.base
  have := Real.rpow_le_rpow hK.le hKK hP.α_pos.le
  have hL := Real.rpow_nonneg hP.Lbar_pos.le (1 - P.α - P.γ)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hP.A_pos.le) hL

theorem capTot_pos : 0 < capTot P := hP.cap_pos

theorem capY_pos {K : ℝ} (hK : 0 < K) : 0 < capY P K :=
  mul_pos (bse_pos hP hK) (Real.rpow_pos_of_pos (capTot_pos hP) _)

theorem outR_pos {K : ℝ} (hK : 0 < K) : 0 < outR P K :=
  lt_min (outY_pos hP hK) (capY_pos hP hK)

theorem resR_pos {K : ℝ} (hK : 0 < K) : 0 < resR P K := by
  unfold resR
  have := mul_pos hP.α_pos (outR_pos hP hK)
  have : 0 ≤ (1 - P.δ) * K := mul_nonneg (by linarith [hP.δ_le_one]) hK.le
  linarith

theorem resR_mono {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') : resR P K ≤ resR P K' := by
  unfold resR outR
  have h1 : min (outY P K) (capY P K) ≤ min (outY P K') (capY P K') :=
    min_le_min (outY_mono hP hK hKK)
      (mul_le_mul_of_nonneg_right (bse_mono hP hK hKK)
        (Real.rpow_nonneg (capTot_pos hP).le _))
  have h2 := mul_le_mul_of_nonneg_left hKK (by linarith [hP.δ_le_one] : (0 : ℝ) ≤ 1 - P.δ)
  nlinarith [hP.α_pos]

theorem outY_contOn : ContinuousOn (outY P) (Ioi 0) := by
  refine ContinuousOn.congr (f := fun K => Atil P * K ^ theta P)
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx => Or.inl (ne_of_gt hx)))
    fun K hK => outY_power hP hK

omit [Fintype I] [Fintype κ] hP in
theorem capY_contOn : ContinuousOn (capY P) (Ioi 0) := by
  unfold capY bse FirmOptimalComputeDemand.base
  exact ((continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx => Or.inl (ne_of_gt hx))).mul
    continuousOn_const).mul continuousOn_const

theorem resR_contOn : ContinuousOn (resR P) (Ioi 0) :=
  (continuousOn_const.mul continuousOn_id).add
    (continuousOn_const.mul ((outY_contOn hP).inf capY_contOn))

theorem outY_div {K : ℝ} (hK : 0 < K) : outY P K / K = Atil P * K ^ (theta P - 1) := by
  rw [outY_power hP hK, Real.rpow_sub_one hK.ne']; ring

omit [Fintype I] [Fintype κ] hP in
theorem capY_div {K : ℝ} (hK : 0 < K) :
    capY P K / K = P.A * P.Lbar ^ (1 - P.α - P.γ) * capTot P ^ P.γ * K ^ (P.α - 1) := by
  unfold capY bse FirmOptimalComputeDemand.base
  rw [Real.rpow_sub_one hK.ne']; ring

theorem resR_ratio_anti (hαγ : P.α + P.γ < 1) {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') :
    resR P K' / K' ≤ resR P K / K := by
  have hK' : 0 < K' := lt_of_lt_of_le hK hKK
  have e : ∀ {x : ℝ}, 0 < x → resR P x / x
      = (1 - P.δ) + P.α * min (outY P x / x) (capY P x / x) := by
    intro x hx
    unfold resR outR
    rw [min_div_div_right hx.le]
    field_simp
  rw [e hK, e hK']
  have hθ : theta P - 1 ≤ 0 := by
    have : theta P < 1 := by
      unfold theta; rw [div_lt_one (by linarith [hP.γ_lt_one])]; linarith
    linarith
  have h1 : outY P K' / K' ≤ outY P K / K := by
    rw [outY_div hP hK, outY_div hP hK']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hK hKK hθ) (Atil_pos hP).le
  have h2 : capY P K' / K' ≤ capY P K / K := by
    rw [capY_div hK, capY_div hK']
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hK hKK
      (by linarith [hP.α_lt_one])) ?_
    exact mul_nonneg (mul_nonneg hP.A_pos.le (Real.rpow_nonneg hP.Lbar_pos.le _))
      (Real.rpow_nonneg (capTot_pos hP).le _)
  nlinarith [min_le_min h1 h2, hP.α_pos]

/-- **The four properties the CRRA equilibrium needs (PROVED).** -/
theorem resR_props (hαγ : P.α + P.γ < 1) :
    (∀ {K}, 0 < K → 0 < resR P K) ∧
    (∀ {K K'}, 0 < K → K ≤ K' → resR P K ≤ resR P K') ∧
    ContinuousOn (resR P) (Ioi 0) ∧
    (∀ {K K'}, 0 < K → K ≤ K' →
      CompleteLoopCRRAGeneric.retG (resR P) K' ≤ CompleteLoopCRRAGeneric.retG (resR P) K) :=
  ⟨resR_pos hP, resR_mono hP, resR_contOn hP, resR_ratio_anti hP hαγ⟩

end Props

/-! ## The market's quantity is the rationed quantity -/

section Market

variable [DecidableEq J] {P : CanonicalPrimitives I κ J} (hP : Regular P)
include hP

/-- **The clearing quantity is `min (computeAt K) capacity` (PROVED).** -/
theorem clearQ {K : ℝ} (hK : 0 < K) :
    (clearPC P K).2 = min (computeAt P K) (capTot P) := by
  obtain ⟨⟨w, r, cons, invG, Mh, x, h⟩, -, hiff, -, -⟩ := clearing_at hP hK
  rcases EndogenousFactorPriceClearing.clearing_regimes P.A P.α P.γ K P.Lbar P.q P.a P.cap _ _ _ _ _
    _ _ x hP.A_pos hK hP.Lbar_pos hP.γ_pos h with ⟨hp, -, hle⟩ | ⟨hlt, -, hC, -⟩
  · have hq : (clearPC P K).2 = computeAt P K := by rw [h.firm_optimal, hp]; rfl
    rw [hq, min_eq_left]; rw [← hq]; exact hle
  · have hnot : ¬ computeAt P K ≤ capTot P := fun hfit => hlt.ne' (hiff.mpr hfit)
    rw [hC, min_eq_right (le_of_lt (not_le.mp hnot))]
    rfl

/-- **Rationed output is output at the market's quantity (PROVED).** -/
theorem outR_market {K : ℝ} (hK : 0 < K) :
    outR P K = bse P K * (clearPC P K).2 ^ P.γ := by
  rw [clearQ hP hK]
  unfold outR outY capY
  have hc := computeAt_pos hP hK
  have hb := bse_pos hP hK
  rcases le_total (computeAt P K) (capTot P) with h | h
  · have hle : bse P K * computeAt P K ^ P.γ ≤ bse P K * capTot P ^ P.γ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc.le h hP.γ_pos.le) hb.le
    rw [min_eq_left h]
    exact min_eq_left hle
  · have hle : bse P K * capTot P ^ P.γ ≤ bse P K * computeAt P K ^ P.γ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (capTot_pos hP).le h hP.γ_pos.le) hb.le
    rw [min_eq_right h]
    exact min_eq_right hle

/-- **Compute is paid its output share at the market price (PROVED).** -/
theorem compute_share (hαγ : P.α + P.γ < 1) {K : ℝ} (hK : 0 < K) :
    (clearPC P K).1 * (clearPC P K).2 = P.γ * outR P K := by
  obtain ⟨⟨w, r, cons, invG, Mh, x, h⟩, -⟩ := clearing_at hP hK
  obtain ⟨-, hMh, -⟩ := EndogenousFactorPriceClearing.clearing_identities P.A P.α P.γ K P.Lbar P.q
    P.a P.cap _ _ _ _ _ _ _ x hP.α_pos hαγ hP.A_pos hK hP.Lbar_pos hP.γ_pos hP.γ_lt_one h
  rw [h.household, hMh, outR_market hP hK]
  unfold ComputeAugmentedProduction.Y bse FirmOptimalComputeDemand.base
  ring

end Market

/-! ## The equilibrium -/

variable [DecidableEq J] [Nonempty I]

/-- **CRRA owners in equilibrium on rationed output (PROVED).** -/
theorem rationed_equilibrium {P : CanonicalPrimitives I κ J} {σ : I → ℝ} {m M ρlo k : ℝ}
    (H : CompleteLoopCRRAGeneric.IHyp P (resR P) σ m M ρlo k) (hαγ : P.α + P.γ < 1) :
    ∃ L : ℕ → ℝ, CompleteLoopCRRAGeneric.IsInfEq P (resR P) σ m M L ∧
      (∀ t, (∀ i, 0 < CompleteLoopCRRAGeneric.xL P (resR P) σ L t i) ∧
        ∑ i, CompleteLoopCRRAGeneric.xL P (resR P) σ L t i = 1) ∧
      (∀ i t W, 0 < W →
        IsGreatest (obj (σ i) (P.β i) (CompleteLoopCRRAGeneric.RL (resR P) L (t + 1)) one1 one1
            (hom (σ i) (Acoef (σ i) (P.β i) (CompleteLoopCRRAGeneric.RL (resR P) L) (t + 1))) W
              '' Ioo 0 1)
          (hom (σ i) (Acoef (σ i) (P.β i) (CompleteLoopCRRAGeneric.RL (resR P) L) t) W)) ∧
      ∀ t,
        ClearsAt P (L t) (clearPC P (L t)).1 (clearPC P (L t)).2 ∧
        outR P (L t) = bse P (L t) * (clearPC P (L t)).2 ^ P.γ ∧
        (clearPC P (L t)).1 * (clearPC P (L t)).2 = P.γ * outR P (L t) ∧
        0 ≤ rent P (L t) ∧
        (0 < rent P (L t) ↔ ¬ computeAt P (L t) ≤ capTot P) ∧
        ∀ {q δB r X : ℝ}, 0 < q → 0 ≤ δB → 0 ≤ X → 0 ≤ r →
          ((OWRV.RecursiveViability.Kern
              (OWRVUpkeepBridge.projectSys q δB r X (rent P (L t)))).Nonempty
            ↔ δB ≤ r ∧ q * δB ≤ rent P (L t)) := by
  obtain ⟨L, hL, hx, hopt⟩ := CompleteLoopCRRAGeneric.crra_infinite_equilibrium H
  refine ⟨L, hL, hx, fun i t W hW => (hopt i t W hW).1, fun t => ?_⟩
  have hpos : 0 < L t := lt_of_lt_of_le H.base.m_pos (hL.2.1 t).1
  obtain ⟨hc, -, -, hnn, hrent⟩ := clearing_at H.base.reg hpos
  exact ⟨hc, outR_market H.base.reg hpos, compute_share H.base.reg hαγ hpos, hnn, hrent,
    fun hq hd hX hr => OWRVUpkeepBridge.sustainable_iff hq hd hX hr⟩

/-! ## Witness and NEGATIVE -/

theorem witY_bse {K : ℝ} (_hK : 0 < K) : bse witY K = 16 * K ^ (1 / 2 : ℝ) := by
  unfold bse FirmOptimalComputeDemand.base
  simp [witY]

theorem witY_capTot : capTot witY ^ witY.γ = 2 := by
  unfold capTot
  simp only [witY, Finset.univ_unique, Finset.sum_singleton]
  rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, CompleteLoopProduction.cube_rpow (by norm_num)]
  norm_num

theorem rpow256_half : (256 : ℝ) ^ (1 / 2 : ℝ) = 16 := by
  rw [show (256 : ℝ) = 16 ^ (2 : ℕ) by norm_num, CompleteLoopProduction.cube_rpow (by norm_num)]
  norm_num

theorem rpow256_two_thirds_ge : (32 : ℝ) ≤ (256 : ℝ) ^ (2 / 3 : ℝ) := by
  have h : (256 : ℝ) ^ (5 / 8 : ℝ) = 32 := by
    rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, CompleteLoopProduction.cube_rpow (by norm_num)]
    norm_num
  rw [← h]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

theorem witY_resR256 : resR witY 256 = 256 := by
  unfold resR outR capY
  rw [witY_out (by norm_num), witY_bse (by norm_num), witY_capTot, rpow256_half,
    min_eq_right (by nlinarith [rpow256_two_thirds_ge])]
  norm_num [witY]

theorem witY_resRm : resR witY (1 / 64) = 1 / 2 := by
  unfold resR outR capY
  rw [witY_out (by norm_num), witY_bse (by norm_num), witY_capTot,
    CompleteLoopCRRAProduction.rpow_two_thirds_inv64,
    show (1 / 64 : ℝ) ^ (1 / 2 : ℝ) = 1 / 8 by
      rw [show (1 / 64 : ℝ) = (1 / 8) ^ (2 : ℕ) by norm_num,
        CompleteLoopProduction.cube_rpow (by norm_num)]; norm_num,
    min_eq_left (by norm_num)]
  norm_num [witY]

theorem witY_retM : CompleteLoopCRRAGeneric.retG (resR witY) 256 = 1 := by
  unfold CompleteLoopCRRAGeneric.retG; rw [witY_resR256]; norm_num

theorem witY_retm : CompleteLoopCRRAGeneric.retG (resR witY) (1 / 64) = 32 := by
  unfold CompleteLoopCRRAGeneric.retG; rw [witY_resRm]; norm_num

theorem witY_beta (i : Fin 2) : 1 / 8 ≤ witY.β i ∧ witY.β i ≤ 1 / 2 := by
  fin_cases i <;> norm_num [witY]

/-- The witness conditions. -/
theorem wit_ihyp : CompleteLoopCRRAGeneric.IHyp witY (resR witY) (fun _ => 2) (1 / 64) 256
    (1 / 16) (1 / 2) := by
  have hP := witY_regular
  have hαγ : witY.α + witY.γ < 1 := by norm_num [witY]
  obtain ⟨hpos, hmono, hcont, hanti⟩ := resR_props hP hαγ
  have hR : ∀ R, CompleteLoopCRRAGeneric.retG (resR witY) 256 ≤ R → 1 ≤ R := fun R h => by
    rwa [witY_retM] at h
  refine ⟨⟨hP, hpos, hmono, hcont, hanti, fun _ => by norm_num, fun _ => by norm_num, by norm_num,
    by norm_num [witY], by norm_num [witY], by rw [witY_resR256], by norm_num,
    fun i R h1 _ => ?_, fun i R h1 h2 => ?_⟩, ?_, by norm_num, fun i R h1 _ => ?_⟩
  · have := hR R h1
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv,
      div_lt_one (by linarith)]
    linarith [(witY_beta i).2]
  · have h1' := hR R h1
    rw [witY_retm] at h2
    have hRp : 0 < R := by linarith
    unfold CompleteLoopCRRAGeneric.rhoR
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    have hb := witY_beta i
    have h3 : (1 / 256 : ℝ) ≤ witY.β i * R⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hRp]; nlinarith
    calc (1 / 16 : ℝ) = (1 / 256) ^ (1 / (2 : ℝ)) := by
          rw [show (1 / 256 : ℝ) = (1 / 16) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) h3 (by norm_num)
  · unfold CompleteLoopCRRAGeneric.Bot; rw [witY_resRm]; norm_num
  · have := hR R h1
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv,
      div_le_iff₀ (by linarith)]
    nlinarith [(witY_beta i).2]

theorem witY_binds256 : ¬ computeAt witY 256 ≤ capTot witY := by
  rw [witY_compute (by norm_num)]
  unfold capTot
  simp only [witY, Finset.univ_unique, Finset.sum_singleton]
  linarith [rpow256_two_thirds_ge]

/-- **Witness.** On `witY` (capacity 16) with curvature 2 and band
`[1/64, 256]` the conditions hold, an equilibrium on rationed output
exists, and capacity binds inside the band: at capital 256 the rent is
positive. -/
theorem rationed_witness :
    CompleteLoopCRRAGeneric.IHyp witY (resR witY) (fun _ => 2) (1 / 64) 256 (1 / 16) (1 / 2) ∧
    (∃ L, CompleteLoopCRRAGeneric.IsInfEq witY (resR witY) (fun _ => 2) (1 / 64) 256 L) ∧
    0 < rent witY 256 := by
  obtain ⟨L, hL, -⟩ := rationed_equilibrium (J := Fin 1) wit_ihyp (by norm_num [witY])
  exact ⟨wit_ihyp, ⟨L, hL⟩, (clearing_at witY_regular (by norm_num)).2.2.2.2.mpr witY_binds256⟩

/-- **NEGATIVE (the unit-cost output in the band).** At capital 256 the
compute market has no clearing at unit cost, so the production core's
output, which uses compute bought at unit cost, is not feasible there. -/
theorem pinned_price_fails_in_band_NEGATIVE :
    ¬ ∃ C, ClearsAt witY 256 (uc witY) C := by
  rintro ⟨C, w, r, cons, invG, Mh, x, h⟩
  exact witY_binds256 ((unitCost_clears_iff witY witY_regular (by norm_num)).mp
    ⟨w, r, C, cons, invG, Mh, x, h⟩)

/-! ## The milestone chain on rationed output -/

/-- The milestone chain with CRRA owners on rationed output at date `t` on the capital path `L`. -/
def RationedChainAt (P : CanonicalPrimitives I κ J) (σ : I → ℝ) (u : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) (L : ℕ → ℝ) (t : ℕ) : Prop :=
      -- Events, Evidence, Recognition
      instPath x0 d (t + 1) = successorState (instPath x0 d t)
        (maintenanceAction (instPath x0 d t)) (d t) ∧
      KEvidence (instPath x0 d t) ∧
      ((instPath x0 d t).spec = x0.spec ∧
        InteroperableUnder (instPath x0 d t).standard (instPath x0 d t).spec
          (instPath x0 d t).financingSpec) ∧
      -- Contracts and Financing: the levy escrowed by share
      (∑ i, CompleteLoopCRRAGeneric.xL P (resR P) σ L t i
          * (u * outR P (L t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ))
        = u * outR P (L t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ)) ∧
      -- Production: compute clears at the market price, paid its share
      (ClearsAt P (L t) (clearPC P (L t)).1 (clearPC P (L t)).2 ∧
        (clearPC P (L t)).1 * (clearPC P (L t)).2 = P.γ * outR P (L t)) ∧
      -- Household income: wages less the levy
      (0 ≤ (1 - P.α - P.γ) * outR P (L t)
        - u * outR P (L t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ)) ∧
      -- the rent, positive exactly when capacity binds, pays upkeep (W4)
      (0 ≤ rent P (L t) ∧ (0 < rent P (L t) ↔ ¬ computeAt P (L t) ≤ capTot P)) ∧
      -- Ownership and Governance
      ((∀ i, 0 < CompleteLoopCRRAGeneric.xL P (resR P) σ L t i) ∧
        ∑ i, CompleteLoopCRRAGeneric.xL P (resR P) σ L t i = 1) ∧
      (InstitutionalViability (instPath x0 d t) ∧
        instPath x0 d t ∈ OWRV.RecursiveViability.Kern institutionalSys) ∧
      -- Settlement: capital law and goods balance
      (L (t + 1) = ∑ i, CompleteLoopCRRAGeneric.sL P (resR P) σ L i t
          * (CompleteLoopCRRAGeneric.xL P (resR P) σ L t i * resR P (L t)) ∧
        (∑ i, (1 - CompleteLoopCRRAGeneric.sL P (resR P) σ L i t)
            * (CompleteLoopCRRAGeneric.xL P (resR P) σ L t i * resR P (L t))) + L (t + 1)
          + (1 - P.α - P.γ) * outR P (L t) + (clearPC P (L t)).1 * (clearPC P (L t)).2
          = (1 - P.δ) * L t + outR P (L t))

/-- **The milestone chain with CRRA owners on rationed output (PROVED).**
One path: the infinite-horizon CRRA equilibrium on rationed output, the
institution under disturbances that respect the levy bound, evidence,
recognition, escrow by share, levy financing, workers' net wage,
compute clearing at the market price with the rent paying upkeep, and
goods balance with compute paid at the market price. -/
theorem rationed_chain_closes {P : CanonicalPrimitives I κ J} {σ : I → ℝ} {m M ρlo k : ℝ}
    (H : CompleteLoopCRRAGeneric.IHyp P (resR P) σ m M ρlo k) (hαγ : P.α + P.γ < 1)
    (u : ℝ) (x0 : InstitutionalState) (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance)
    (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :
    ∃ L : ℕ → ℝ, CompleteLoopCRRAGeneric.IsInfEq P (resR P) σ m M L ∧ ∀ t,
      RationedChainAt P σ u x0 d L t := by
  obtain ⟨L, hL, hx, -, hmk⟩ := rationed_equilibrium H hαγ
  refine ⟨L, hL, fun t => ?_⟩
  unfold RationedChainAt
  have hpos : 0 < L t := lt_of_lt_of_le H.base.m_pos (hL.2.1 t).1
  obtain ⟨hc, -, hshare, hnn, hrent, -⟩ := hmk t
  have hviab := instPath_viable x0 hx0 d t
  have hY := outR_pos H.base.reg hpos
  refine ⟨rfl, hviab.1, ⟨CompleteLoopChain.spec_instPath x0 d t, hviab.2.1.2.2.2.2.1⟩, ?_,
    ⟨hc, hshare⟩, ?_, ⟨hnn, hrent⟩, hx t, ⟨hviab, viable_subset_kernel hviab⟩, hL.2.2 t, ?_⟩
  · rw [← Finset.sum_mul, (hx t).2, one_mul]
  · have := hLevy t
    nlinarith
  · have hsplit : (∑ i, (1 - CompleteLoopCRRAGeneric.sL P (resR P) σ L i t)
        * (CompleteLoopCRRAGeneric.xL P (resR P) σ L t i * resR P (L t)))
        + ∑ i, CompleteLoopCRRAGeneric.sL P (resR P) σ L i t
          * (CompleteLoopCRRAGeneric.xL P (resR P) σ L t i * resR P (L t)) = resR P (L t) := by
      rw [← Finset.sum_add_distrib]
      have e : ∀ i, (1 - CompleteLoopCRRAGeneric.sL P (resR P) σ L i t)
          * (CompleteLoopCRRAGeneric.xL P (resR P) σ L t i * resR P (L t))
          + CompleteLoopCRRAGeneric.sL P (resR P) σ L i t
          * (CompleteLoopCRRAGeneric.xL P (resR P) σ L t i * resR P (L t))
          = CompleteLoopCRRAGeneric.xL P (resR P) σ L t i * resR P (L t) := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_mul, (hx t).2, one_mul]
    rw [← hL.2.2 t] at hsplit
    rw [hshare]
    have hres : resR P (L t) = (1 - P.δ) * L t + P.α * outR P (L t) := rfl
    linarith

/-- **Witness of the rationed chain.** `witY` with capacity 16, curvature 2,
levy rate `1/2000`, the canonical institution and any disturbance path
without cost surges. -/
theorem rationed_chain_witness {d : ℕ → Disturbance} (hd : ∀ t, d t ≠ Disturbance.costSurge) :
    ∃ L, CompleteLoopCRRAGeneric.IsInfEq witY (resR witY) (fun _ => 2) (1 / 64) 256 L ∧
      ∀ t, RationedChainAt witY (fun _ => 2) (1 / 2000) canonicalInstitutionalState d L t := by
  obtain ⟨L, hL, hc⟩ := rationed_chain_closes (J := Fin 1) wit_ihyp (by norm_num [witY]) (1 / 2000)
    canonicalInstitutionalState canonical_institutional_viability d fun t => by
      have h : ((maintenanceAction (instPath canonicalInstitutionalState d t)).funding : ℝ)
          = 400 := by
        show ((4 * adminCost (instPath canonicalInstitutionalState d t) : ℕ) : ℝ) = 400
        rw [CompleteLoopChain.adminCost_instPath_of_no_surge _ hd]
        norm_num [adminCost, canonicalInstitutionalState]
      rw [h]; norm_num [witY]
  exact ⟨L, hL, hc⟩

end CompleteLoopRationed

#print axioms CompleteLoopRationed.bse_pos
#print axioms CompleteLoopRationed.bse_mono
#print axioms CompleteLoopRationed.capTot_pos
#print axioms CompleteLoopRationed.capY_pos
#print axioms CompleteLoopRationed.outR_pos
#print axioms CompleteLoopRationed.resR_pos
#print axioms CompleteLoopRationed.resR_mono
#print axioms CompleteLoopRationed.outY_contOn
#print axioms CompleteLoopRationed.capY_contOn
#print axioms CompleteLoopRationed.resR_contOn
#print axioms CompleteLoopRationed.outY_div
#print axioms CompleteLoopRationed.capY_div
#print axioms CompleteLoopRationed.resR_ratio_anti
#print axioms CompleteLoopRationed.resR_props
#print axioms CompleteLoopRationed.clearQ
#print axioms CompleteLoopRationed.outR_market
#print axioms CompleteLoopRationed.compute_share
#print axioms CompleteLoopRationed.rationed_equilibrium
#print axioms CompleteLoopRationed.witY_bse
#print axioms CompleteLoopRationed.witY_capTot
#print axioms CompleteLoopRationed.rpow256_half
#print axioms CompleteLoopRationed.rpow256_two_thirds_ge
#print axioms CompleteLoopRationed.witY_resR256
#print axioms CompleteLoopRationed.witY_resRm
#print axioms CompleteLoopRationed.witY_retM
#print axioms CompleteLoopRationed.witY_retm
#print axioms CompleteLoopRationed.witY_beta
#print axioms CompleteLoopRationed.wit_ihyp
#print axioms CompleteLoopRationed.witY_binds256
#print axioms CompleteLoopRationed.rationed_witness
#print axioms CompleteLoopRationed.pinned_price_fails_in_band_NEGATIVE
#print axioms CompleteLoopRationed.rationed_chain_closes
#print axioms CompleteLoopRationed.rationed_chain_witness
