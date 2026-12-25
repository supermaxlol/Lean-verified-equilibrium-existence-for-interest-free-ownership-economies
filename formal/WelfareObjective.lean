import ChosenContributions
import EvidenceMechanism

/-! Stage 822 : the welfare objective, and the test that maximises it.

**Status: PROVED.**

Before this stage no welfare objective was specified. Here it is stated: the utilitarian sum of members' lifetime
utilities `Σ_h U_h` (819), where the fund's gross return is `R(σ) = 1 + n(σ) / S*`, `S*` the chosen total contribution
(819) and `n(σ)` the expected net productive inflow per date under test `σ` (the 804 floor numerator: expected
certified dividend minus expected payments on false accepts, 821).

(i)   `utility_mono`: each member's utility at its chosen contribution rises with the fund return.
(ii)  `every_member_prefers`: among the tests that stop false claims, the 821 test `σ*` gives every member at least the
      utility of any other such test. So it is a Pareto-best test, not only a utilitarian one.
(iii) `welfare_max`: hence `σ*` maximises the utilitarian sum, and any other objective that increases in each
      member's utility.
(iv)  `welfare_equilibrium`: at `σ*` with a non-negative expected net inflow, every member also does at least as well
      as with any storage plan (819 (iv)).

The objective is stated, not derived: a different social objective (for example one that weighs the seller or
outsiders) may choose differently. Not claimed: optimality over rules outside the stated family (test family of 821,
fair shares of 802, steady state of 801). -/
noncomputable section
open scoped BigOperators
open Finset

namespace WelfareObjective
open ChosenContributions EvidenceMechanism

/-- The fund return at net inflow `n` and total contribution `S`. -/
def R (S n : ℝ) : ℝ := 1 + n / S

/-- (i) Utility at the chosen contribution rises with the return. -/
theorem utility_mono {δ w R₁ R₂ : ℝ} (hδ : 0 < δ) (hw : 0 < w) (h1 : 0 < R₁) (h12 : R₁ ≤ R₂) :
    U δ w R₁ (tstar δ w) ≤ U δ w R₂ (tstar δ w) := by
  obtain ⟨hs, _⟩ := tstar_mem hδ hw
  unfold U
  have := Real.log_le_log (mul_pos h1 hs) (mul_le_mul_of_nonneg_right h12 hs.le)
  nlinarith

theorem R_mono {S n₁ n₂ : ℝ} (hS : 0 < S) (h : n₁ ≤ n₂) : R S n₁ ≤ R S n₂ := by
  unfold R
  have := div_le_div_of_nonneg_right h hS.le
  linarith

/-- (ii) Every member weakly prefers the test `σ*` to every other test that stops false claims. -/
theorem every_member_prefers {π d w a b lo Sv σ δh wh : ℝ} (hS : 0 < Sv) (hδ : 0 < δh) (hw : 0 < wh)
    (hlo : lo ≤ σ) (h1 : σ ≤ 1) (hR : 0 < R Sv (fl π d w a b σ)) :
    U δh wh (R Sv (fl π d w a b σ)) (tstar δh wh)
      ≤ U δh wh (R Sv (fl π d w a b (sstar π d w a b lo))) (tstar δh wh) :=
  utility_mono hδ hw hR (R_mono hS (best_test hlo h1).2.2)

variable {H : Type*} [Fintype H]

/-- The utilitarian objective. -/
def W (δ wv : H → ℝ) (Rv : ℝ) : ℝ := ∑ h, U (δ h) (wv h) Rv (tstar (δ h) (wv h))

/-- (iii) The test `σ*` maximises utilitarian welfare among tests that stop false claims. -/
theorem welfare_max {δ wv : H → ℝ} (hδ : ∀ h, 0 < δ h) (hw : ∀ h, 0 < wv h) {π d w a b lo Sv σ : ℝ}
    (hS : 0 < Sv) (hlo : lo ≤ σ) (h1 : σ ≤ 1) (hR : 0 < R Sv (fl π d w a b σ)) :
    W δ wv (R Sv (fl π d w a b σ)) ≤ W δ wv (R Sv (fl π d w a b (sstar π d w a b lo))) :=
  sum_le_sum (fun h _ => every_member_prefers hS (hδ h) (hw h) hlo h1 hR)

/-- (iv) The welfare-best test with the members' chosen contributions, and participation. -/
theorem welfare_equilibrium [Nonempty H] {δ wv : H → ℝ} (hδ : ∀ h, 0 < δ h) (hw : ∀ h, 0 < wv h)
    {π d w a b B k : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hk : 0 < k)
    (hR : ∀ σ, s0 a B k ≤ σ → σ ≤ 1 → 0 < R (S δ wv) (fl π d w a b σ))
    (hn : 0 ≤ fl π d w a b (sstar π d w a b (s0 a B k))) :
    let σs := sstar π d w a b (s0 a B k)
    ClaimsIncentive.gain (1 - al a σs) B k ≤ 0 ∧
    (∀ σ, s0 a B k ≤ σ → σ ≤ 1 →
      W δ wv (R (S δ wv) (fl π d w a b σ)) ≤ W δ wv (R (S δ wv) (fl π d w a b σs))) ∧
    (∀ h, ∀ τ, 0 < τ → τ < wv h → U (δ h) (wv h) 1 τ ≤ U (δ h) (wv h) (R (S δ wv) (fl π d w a b σs)) (tstar (δ h) (wv h))) := by
  intro σs
  have hS := S_pos hδ hw
  have he := evidence_equilibrium (π := π) (d := d) (w := w) (b := b) (m := 0) ha hB hk
  refine ⟨he.2.2.1, fun σ h0 h1 => welfare_max hδ hw hS h0 h1 (hR σ h0 h1), fun h τ h0 h1 => ?_⟩
  exact (join_beats_storage (hδ h) (hw h) hS hn h0 h1).1

/-- Witness for `welfare_equilibrium`: two members with patience `1` and endowment `2`,
`π = 1 / 2`, `d = 2`, `w = 2`, `a = b = 1 / 2`, `B = 2`, `k = 1` (so the floor numerator is
the constant `1 / 2`); the headline is applied by name. -/
theorem welfare_equilibrium_witness :
    let σs := sstar (1 / 2) 2 2 (1 / 2) (1 / 2) (s0 (1 / 2) 2 1)
    ClaimsIncentive.gain (1 - al (1 / 2) σs) 2 1 ≤ 0 ∧
    (∀ σ : ℝ, s0 (1 / 2) 2 1 ≤ σ → σ ≤ 1 →
      W (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ))
          (R (S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ)))
            (fl (1 / 2) 2 2 (1 / 2) (1 / 2) σ))
        ≤ W (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ))
          (R (S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ)))
            (fl (1 / 2) 2 2 (1 / 2) (1 / 2) σs))) ∧
    (∀ h : Bool, ∀ τ : ℝ, 0 < τ → τ < (fun _ : Bool => (2 : ℝ)) h →
      U ((fun _ : Bool => (1 : ℝ)) h) ((fun _ : Bool => (2 : ℝ)) h) 1 τ
        ≤ U ((fun _ : Bool => (1 : ℝ)) h) ((fun _ : Bool => (2 : ℝ)) h)
          (R (S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ)))
            (fl (1 / 2) 2 2 (1 / 2) (1 / 2) σs))
          (tstar ((fun _ : Bool => (1 : ℝ)) h) ((fun _ : Bool => (2 : ℝ)) h))) := by
  have hδ : ∀ h : Bool, 0 < (fun _ : Bool => (1 : ℝ)) h := fun _ => one_pos
  have hw : ∀ h : Bool, 0 < (fun _ : Bool => (2 : ℝ)) h := fun _ => by norm_num
  have hSval : S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ)) = 2 := by
    unfold S tstar
    rw [Fintype.sum_bool]
    norm_num
  have hR : ∀ σ : ℝ, s0 (1 / 2) 2 1 ≤ σ → σ ≤ 1 →
      0 < R (S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ)))
        (fl (1 / 2) 2 2 (1 / 2) (1 / 2) σ) := by
    intro σ _ _
    have hfl : fl (1 / 2) 2 2 (1 / 2) (1 / 2) σ = 1 / 2 := by
      rw [fl_linear]
      ring
    rw [hfl, hSval]
    unfold R
    norm_num
  have hn : 0 ≤ fl (1 / 2) 2 2 (1 / 2) (1 / 2) (sstar (1 / 2) 2 2 (1 / 2) (1 / 2) (s0 (1 / 2) 2 1)) := by
    have hfl : fl (1 / 2) 2 2 (1 / 2) (1 / 2)
        (sstar (1 / 2) 2 2 (1 / 2) (1 / 2) (s0 (1 / 2) 2 1)) = 1 / 2 := by
      rw [fl_linear]
      ring
    rw [hfl]
    norm_num
  exact welfare_equilibrium (δ := fun _ : Bool => (1 : ℝ)) (wv := fun _ : Bool => (2 : ℝ))
    (π := (1 / 2 : ℝ)) (d := (2 : ℝ)) (w := (2 : ℝ)) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (B := (2 : ℝ)) (k := (1 : ℝ))
    hδ hw (by norm_num) (by norm_num) (by norm_num) hR hn

/-- NEGATIVE for `welfare_equilibrium`: in the same model with `b = 5 / 2`, dropping the named
hypothesis `hn` (`0 ≤ fl π d w a b σs`) breaks participation. Here `σs = s0 (1 / 2) 2 1 = 1 / 3`,
`fl (1 / 2) 2 2 (1 / 2) (5 / 2) σs = -1 / 6`, so the fund return is `11 / 12 < 1` and the storage
plan `τ = 1` beats the fund; the other hypotheses `ha`, `hB`, `hk` and `hR` still hold
(`fl (1 / 2) 2 2 (1 / 2) (5 / 2) σ = 1 / 2 - 2σ ≥ -3 / 2` on `[σs, 1]`, so the return is at
least `1 / 4`). -/
theorem welfare_equilibrium_NEGATIVE :
    ¬ ∀ τ : ℝ, 0 < τ → τ < 2 →
      U 1 2 1 τ ≤ U 1 2
        (R (S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ)))
          (fl (1 / 2) 2 2 (1 / 2) (5 / 2) (sstar (1 / 2) 2 2 (1 / 2) (5 / 2) (s0 (1 / 2) 2 1))))
        (tstar 1 2) := by
  have hσs : sstar (1 / 2) 2 2 (1 / 2) (5 / 2) (s0 (1 / 2) 2 1) = 1 / 3 := by
    have hslope : ¬ (0 : ℝ) ≤ 1 / 2 * (1 - 1 / 2) * 2 - 1 / 2 * (5 / 2) * 2 := by norm_num
    unfold sstar s0
    rw [ite_eq_right hslope]
    norm_num
  have hfl : fl (1 / 2) 2 2 (1 / 2) (5 / 2) (sstar (1 / 2) 2 2 (1 / 2) (5 / 2) (s0 (1 / 2) 2 1))
      = -1 / 6 := by
    rw [hσs, fl_linear]
    ring
  have hSval : S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ)) = 2 := by
    unfold S tstar
    rw [Fintype.sum_bool]
    norm_num
  have hRval : R (S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ)))
        (fl (1 / 2) 2 2 (1 / 2) (5 / 2) (sstar (1 / 2) 2 2 (1 / 2) (5 / 2) (s0 (1 / 2) 2 1)))
      = 11 / 12 := by
    rw [hfl, hSval]
    unfold R
    norm_num
  have hlog : Real.log (11 / 12 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  intro hcon
  have h := hcon 1 one_pos (by norm_num)
  have ht : tstar (1 : ℝ) 2 = 1 := by
    unfold tstar
    norm_num
  rw [hRval, ht] at h
  unfold U at h
  have hsub : (2 : ℝ) - 1 = 1 := by norm_num
  rw [hsub] at h
  simp only [Real.log_one, mul_one, one_mul, zero_add, add_zero] at h
  linarith

#print axioms WelfareObjective.utility_mono
#print axioms WelfareObjective.R_mono
#print axioms WelfareObjective.every_member_prefers
#print axioms WelfareObjective.welfare_max
#print axioms WelfareObjective.welfare_equilibrium
#print axioms WelfareObjective.welfare_equilibrium_witness
#print axioms WelfareObjective.welfare_equilibrium_NEGATIVE

end WelfareObjective
