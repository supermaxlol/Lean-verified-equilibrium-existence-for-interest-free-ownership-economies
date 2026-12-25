import WelfareObjective

/-! Stage 824 : the best test exists for any continuous evidence technology.

**Status: PROVED.**

821 uses the linear family `α(σ) = a (1 − σ)`, `β(σ) = b σ`. Here `α` and `β` are any continuous functions of the
strictness `σ ∈ [0, 1]` (no monotonicity needed). The claimant's stake `k > 0` and the claim benefit `B ≥ 0` are as in
805.

(i)   `ic_on`: false claims do not pay at a test `σ` exactly when `α(σ) (B + k) ≤ k`.
(ii)  `feasible_compact`: the tests that stop false claims form a compact set; it is nonempty when the strictest test
      `σ = 1` stops them.
(iii) `best_exists`: the 804 floor numerator `π (1 − β(σ)) d − α(σ) (1 − π) w` has a maximiser `σ*` on that set.
(iv)  `general_equilibrium`: at `σ*` false claims do not pay, every member's utility (819) is at least its utility under
      any other test that stops false claims, and so is the utilitarian sum (822); accepted honest claims are
      `(1 − β(σ*)) m`.

Not claimed: uniqueness of `σ*`; a formula for it (821 gives one for the linear family). -/
noncomputable section
open scoped BigOperators
open Finset Set

namespace GeneralEvidence
open ChosenContributions WelfareObjective

/-- Tests that stop false claims. -/
def feas (al : ℝ → ℝ) (B k : ℝ) : Set ℝ := Icc 0 1 ∩ {σ | al σ * (B + k) ≤ k}

/-- The floor numerator under a general test family. -/
def flg (π d w : ℝ) (al be : ℝ → ℝ) (σ : ℝ) : ℝ := π * (1 - be σ) * d - al σ * (1 - π) * w

/-- (i) False claims do not pay exactly on the feasible tests. -/
theorem ic_on {al : ℝ → ℝ} {B k σ : ℝ} :
    ClaimsIncentive.gain (1 - al σ) B k ≤ 0 ↔ al σ * (B + k) ≤ k := by
  unfold ClaimsIncentive.gain
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- (ii) The feasible tests form a compact set, nonempty if the strictest test is feasible. -/
theorem feasible_compact {al : ℝ → ℝ} (hal : Continuous al) (B k : ℝ) : IsCompact (feas al B k) :=
  isCompact_Icc.inter_right (isClosed_le (hal.mul continuous_const) continuous_const)

theorem one_mem {al : ℝ → ℝ} {B k : ℝ} (h1 : al 1 * (B + k) ≤ k) : (1 : ℝ) ∈ feas al B k :=
  ⟨⟨zero_le_one, le_rfl⟩, h1⟩

/-- (iii) A best test exists. -/
theorem best_exists {al be : ℝ → ℝ} (hal : Continuous al) (hbe : Continuous be) {π d w B k : ℝ}
    (h1 : al 1 * (B + k) ≤ k) :
    ∃ σs ∈ feas al B k, ∀ σ ∈ feas al B k, flg π d w al be σ ≤ flg π d w al be σs := by
  have hc : Continuous (flg π d w al be) := by
    unfold flg
    fun_prop
  obtain ⟨σs, hm, hmax⟩ := (feasible_compact hal B k).exists_isMaxOn ⟨1, one_mem h1⟩ hc.continuousOn
  exact ⟨σs, hm, fun σ hσ => hmax hσ⟩

variable {H : Type*} [Fintype H]

/-- (iv) The best general test: incentive compatible and welfare-best among feasible tests. -/
theorem general_equilibrium [Nonempty H] {δ wv : H → ℝ} (hδ : ∀ h, 0 < δ h) (hw : ∀ h, 0 < wv h)
    {al be : ℝ → ℝ} (hal : Continuous al) (hbe : Continuous be) {π d w B k m : ℝ}
    (h1 : al 1 * (B + k) ≤ k) (hR : ∀ σ ∈ feas al B k, 0 < R (S δ wv) (flg π d w al be σ)) :
    ∃ σs ∈ feas al B k, ClaimsIncentive.gain (1 - al σs) B k ≤ 0 ∧
      (∀ σ ∈ feas al B k, ∀ h,
        U (δ h) (wv h) (R (S δ wv) (flg π d w al be σ)) (tstar (δ h) (wv h))
          ≤ U (δ h) (wv h) (R (S δ wv) (flg π d w al be σs)) (tstar (δ h) (wv h))) ∧
      (∀ σ ∈ feas al B k,
        W δ wv (R (S δ wv) (flg π d w al be σ)) ≤ W δ wv (R (S δ wv) (flg π d w al be σs))) ∧
      (1 - be σs) * m = m - be σs * m := by
  obtain ⟨σs, hm, hmax⟩ := best_exists (π := π) (d := d) (w := w) hal hbe h1
  have hS := S_pos hδ hw
  have each : ∀ σ ∈ feas al B k, ∀ h,
      U (δ h) (wv h) (R (S δ wv) (flg π d w al be σ)) (tstar (δ h) (wv h))
        ≤ U (δ h) (wv h) (R (S δ wv) (flg π d w al be σs)) (tstar (δ h) (wv h)) :=
    fun σ hσ h => utility_mono (hδ h) (hw h) (hR σ hσ) (R_mono hS (hmax σ hσ))
  exact ⟨σs, hm, ic_on.2 hm.2, each, fun σ hσ => sum_le_sum (fun h _ => each σ hσ h), by ring⟩

/-- Witness for `general_equilibrium`: two members with patience `1` and endowment `2`, the
linear evidence technology `al = EvidenceMechanism.al (1 / 2)`,
`be = EvidenceMechanism.be (1 / 2)`, `π = 1 / 2`, `d = 2`, `w = 2`, claim benefit `B = 2`,
stake `k = 1`, honest claims `m = 4` (the floor numerator is constantly `1 / 2`); the
headline is applied by name. -/
theorem general_equilibrium_witness :
    ∃ σs ∈ feas (EvidenceMechanism.al (1 / 2)) 2 1,
      ClaimsIncentive.gain (1 - EvidenceMechanism.al (1 / 2) σs) 2 1 ≤ 0 ∧
      (∀ σ ∈ feas (EvidenceMechanism.al (1 / 2)) 2 1, ∀ h : Bool,
        U ((fun _ : Bool => (1 : ℝ)) h) ((fun _ : Bool => (2 : ℝ)) h)
            (R (S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ)))
              (flg (1 / 2) 2 2 (EvidenceMechanism.al (1 / 2)) (EvidenceMechanism.be (1 / 2)) σ))
            (tstar ((fun _ : Bool => (1 : ℝ)) h) ((fun _ : Bool => (2 : ℝ)) h))
          ≤ U ((fun _ : Bool => (1 : ℝ)) h) ((fun _ : Bool => (2 : ℝ)) h)
            (R (S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ)))
              (flg (1 / 2) 2 2 (EvidenceMechanism.al (1 / 2)) (EvidenceMechanism.be (1 / 2)) σs))
            (tstar ((fun _ : Bool => (1 : ℝ)) h) ((fun _ : Bool => (2 : ℝ)) h))) ∧
      (∀ σ ∈ feas (EvidenceMechanism.al (1 / 2)) 2 1,
        W (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ))
            (R (S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ)))
              (flg (1 / 2) 2 2 (EvidenceMechanism.al (1 / 2)) (EvidenceMechanism.be (1 / 2)) σ))
          ≤ W (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ))
            (R (S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ)))
              (flg (1 / 2) 2 2 (EvidenceMechanism.al (1 / 2)) (EvidenceMechanism.be (1 / 2)) σs))) ∧
      (1 - EvidenceMechanism.be (1 / 2) σs) * 4 = 4 - EvidenceMechanism.be (1 / 2) σs * 4 := by
  have hal : Continuous (EvidenceMechanism.al (1 / 2)) :=
    (continuous_const (y := (1 / 2 : ℝ))).mul
      ((continuous_const (y := (1 : ℝ))).sub continuous_id)
  have hbe : Continuous (EvidenceMechanism.be (1 / 2)) :=
    (continuous_const (y := (1 / 2 : ℝ))).mul continuous_id
  have h1 : EvidenceMechanism.al (1 / 2) 1 * (2 + 1) ≤ 1 := by
    unfold EvidenceMechanism.al
    norm_num
  have hSval : S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ)) = 2 := by
    unfold S tstar
    rw [Fintype.sum_bool]
    norm_num
  have hR : ∀ σ ∈ feas (EvidenceMechanism.al (1 / 2)) 2 1,
      0 < R (S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ)))
        (flg (1 / 2) 2 2 (EvidenceMechanism.al (1 / 2)) (EvidenceMechanism.be (1 / 2)) σ) := by
    intro σ _
    have hflg : flg (1 / 2) 2 2 (EvidenceMechanism.al (1 / 2)) (EvidenceMechanism.be (1 / 2)) σ
        = 1 / 2 := by
      unfold flg EvidenceMechanism.al EvidenceMechanism.be
      ring
    rw [hflg, hSval]
    unfold WelfareObjective.R
    norm_num
  exact general_equilibrium (δ := fun _ : Bool => (1 : ℝ)) (wv := fun _ : Bool => (2 : ℝ))
    (al := EvidenceMechanism.al (1 / 2)) (be := EvidenceMechanism.be (1 / 2))
    (π := (1 / 2 : ℝ)) (d := (2 : ℝ)) (w := (2 : ℝ)) (B := (2 : ℝ)) (k := (1 : ℝ))
    (m := (4 : ℝ))
    (fun _ => one_pos) (fun _ => by norm_num) hal hbe h1 hR

/-- NEGATIVE for `general_equilibrium`: in the same model, dropping the named hypothesis `h1`
(`al 1 * (B + k) ≤ k`) by taking the constant technology `al = fun _ => 1` breaks the
conclusion: no test stops false claims (`1 * (2 + 1) = 3 > 1`), so the feasible set is empty
and no equilibrium test exists. The other hypotheses `hδ`, `hw`, `hal`, `hbe` and `hR`
(the last vacuously, over the empty feasible set) still hold. -/
theorem general_equilibrium_NEGATIVE :
    ¬ ∃ σs ∈ feas (fun _ : ℝ => (1 : ℝ)) 2 1,
      ClaimsIncentive.gain (1 - (fun _ : ℝ => (1 : ℝ)) σs) 2 1 ≤ 0 := by
  intro h
  obtain ⟨σs, hσ, -⟩ := h
  have h2 := hσ.2
  change (1 : ℝ) * (2 + 1) ≤ 1 at h2
  norm_num at h2

#print axioms GeneralEvidence.ic_on
#print axioms GeneralEvidence.feasible_compact
#print axioms GeneralEvidence.one_mem
#print axioms GeneralEvidence.best_exists
#print axioms GeneralEvidence.general_equilibrium
#print axioms GeneralEvidence.general_equilibrium_witness
#print axioms GeneralEvidence.general_equilibrium_NEGATIVE

end GeneralEvidence
