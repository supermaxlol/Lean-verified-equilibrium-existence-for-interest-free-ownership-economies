import UnanimousTranche
import GeneralEvidence
import IncomeFixedPoint
import ReserveChoice
import LossReserve

/-! Stage 830: the companions of 823 inside one theorem.

**Status: PROVED.**

823 derives the constitution with one fund patience, a linear test family, no other second-date income and one
shock. 824–827 and 829 relax each of these separately. Here they hold together for one economy:

* the evidence technology is any continuous pair `α(σ)`, `β(σ)` (824);
* members have their own patiences `δ_h`, and the fund buys the tranche at a price every member accepts (825);
* members have other second-date income `y_h > 0`, so contributions depend on the return they expect (827);
* claims arrive every date, bounded by `Lmax` (826, 829).

`joint_constitution`: there is a test `σ*` and a return `R*` such that
(i)   false claims do not pay at `σ*`, and `σ*` gives the largest net productive inflow `n` among such tests;
(ii)  `(R* − 1) S(R*) = n`: given `R*`, each member's chosen contribution `τ_h(R*)` is optimal, and the fund pays
      exactly `R*` under fair shares (a rational-expectations equilibrium of the contribution stage);
(iii) the tranche price lies between the seller's valuation and the fund's contributions, and every member, paid
      in proportion to its contribution, gains from the purchase;
(iv)  with capacity `C = Lmax` and any reserve `T > 0`, the 806 constitution has fund `I + T`, capacity `Lmax`, payout
      `I − Lmax` with `I = S(R*) + n`, pays every claims path bounded by `Lmax` in full at every date, and no
      capacity that does so pays more.

Not claimed: `σ*` maximises welfare here (with other income the return `R*` need not be unique, so welfare is not
shown to rise with `n`); uniqueness of `σ*` or `R*`; a dynamic transition between steady states; the energy-to-compute
fund (807–817) is not part of this theorem. The every-path criterion is stated, not derived (829). -/
noncomputable section
open scoped BigOperators
open Finset Set

namespace JointConstitution
open SustainablePayout ClaimsIncentive ConstitutionEquilibrium

theorem joint_constitution
    {H : Type*} [Fintype H] [Nonempty H] {δ wv y : H → ℝ} (hδ : ∀ h, 0 < δ h) (hδ1 : ∀ h, δ h < 1)
    (hw : ∀ h, 0 < wv h) (hy : ∀ h, 0 < y h)
    {al be : ℝ → ℝ} (hal : Continuous al) (hbe : Continuous be) {πp wf B k : ℝ} (h1 : al 1 * (B + k) ≤ k)
    {g A c δs : ℝ} (hg : 0 < g) (hAc : c < A) (hs0 : 0 ≤ δs) (hsf : δs < UnanimousTranche.dmin δ)
    (hS1 : 0 < IncomeFixedPoint.S δ wv y 1)
    (hcap : TrancheFromProduction.val δs (TrancheFromProduction.D g A c) ≤ IncomeFixedPoint.S δ wv y 1)
    (hn1 : 0 ≤ GeneralEvidence.flg πp (TrancheFromProduction.D g A c) wf al be 1)
    {Lmax T : ℝ} (hL : 0 < Lmax) (hT : 0 < T) :
    let D := TrancheFromProduction.D g A c
    ∃ σs ∈ GeneralEvidence.feas al B k, ∃ R ∈ Icc (1 : ℝ) (1 + GeneralEvidence.flg πp D wf al be σs /
        IncomeFixedPoint.S δ wv y 1),
      let n := GeneralEvidence.flg πp D wf al be σs
      let S := IncomeFixedPoint.S δ wv y R
      let I := S + n
      let P := TrancheFromProduction.pstar (TrancheFromProduction.val δs D)
        (TrancheFromProduction.val (UnanimousTranche.dmin δ) D) S
      -- (i) evidence
      ClaimsIncentive.gain (1 - al σs) B k ≤ 0 ∧
      (∀ σ ∈ GeneralEvidence.feas al B k, GeneralEvidence.flg πp D wf al be σ ≤ n) ∧
      -- (ii) contributions and the return
      (R - 1) * S = n ∧
      (∀ h, ∀ τ, 0 ≤ τ → τ < wv h →
        IncomeFixedPoint.U (δ h) (wv h) (y h) R τ
          ≤ IncomeFixedPoint.U (δ h) (wv h) (y h) R (IncomeFixedPoint.ts (δ h) (wv h) (y h) R)) ∧
      -- (iii) the tranche
      TrancheFromProduction.val δs D ≤ P ∧ P ≤ S ∧
      (∀ h, 0 ≤ IncomeFixedPoint.ts (δ h) (wv h) (y h) R / S * TrancheFromProduction.val (δ h) D
        - IncomeFixedPoint.ts (δ h) (wv h) (y h) R / S * P) ∧
      -- (iv) the reserve and payout
      (Lmax < I →
        fund (kh Lmax T) I (rh I Lmax T) = I + T ∧ capc I (rh I Lmax T) (kh Lmax T) = Lmax ∧
        pay (kh Lmax T) I (rh I Lmax T) = I - Lmax ∧ ReserveChoice.covers Lmax Lmax T ∧
        ∀ C T', 0 ≤ T' → ReserveChoice.covers Lmax C T' → I - C ≤ I - Lmax) := by
  intro D
  obtain ⟨σs, hσ, hmax⟩ := GeneralEvidence.best_exists (π := πp) (d := D) (w := wf) hal hbe h1
  have hn : 0 ≤ GeneralEvidence.flg πp D wf al be σs := hn1.trans (hmax 1 (GeneralEvidence.one_mem h1))
  obtain ⟨R, hRI, hRe⟩ := IncomeFixedPoint.fixed_point (w := wv) hδ hy hn hS1
  refine ⟨σs, hσ, R, hRI, ?_⟩
  intro n S I P
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hRI.1
  have hSR : IncomeFixedPoint.S δ wv y 1 ≤ S := IncomeFixedPoint.S_mono (w := wv) hδ hy one_pos hRI.1
  have hS : 0 < S := hS1.trans_le hSR
  have hcapR : TrancheFromProduction.val δs D ≤ S := hcap.trans hSR
  have hsh : ∀ h, 0 ≤ IncomeFixedPoint.ts (δ h) (wv h) (y h) R / S := fun h =>
    div_nonneg (IncomeFixedPoint.ts_mem (hδ h) (hw h) hR0 (hy h)).1 hS.le
  have ut := UnanimousTranche.unanimous_trade hδ1 hsh hg hAc hs0 hsf hcapR
  refine ⟨GeneralEvidence.ic_on.2 hσ.2, hmax, hRe,
    fun h τ h0 h1 => IncomeFixedPoint.optimal_y (hδ h) (hw h) hR0 (hy h) h0 h1,
    ut.1, ut.2.1, ut.2.2, fun hLI => ?_⟩
  have hk := kh_mem hT hL
  have hr := rh_mem (I := I) hT hLI hL
  have hpc := pay_add_cap (I := I) hk.1 hk.2 hr.1.le
  have hc := capc_hat (I := I) hT hLI hL
  have bw := ReserveChoice.best_worst_case (I := I) hL.le
  exact ⟨fund_hat hT hLI hL, hc, by linarith, bw.1 T hT.le, bw.2.1⟩

/-- Aggregate contributions at return 1 for the witness households. -/
theorem S_one_wit : IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] 1
    = 7 / 6 + 11 / 7 := by
  simp [IncomeFixedPoint.S, IncomeFixedPoint.ts, Fin.sum_univ_two]
  norm_num

theorem dmin_wit : UnanimousTranche.dmin ![1 / 2, 3 / 4] = 1 / 2 := by
  apply le_antisymm
  · have h := UnanimousTranche.dmin_le ![1 / 2, 3 / 4] 0
    norm_num at h ⊢
    exact h
  · obtain ⟨h, hh⟩ := UnanimousTranche.dmin_mem ![1 / 2, 3 / 4]
    fin_cases h <;> norm_num at hh ⊢ <;> linarith

/-- Joint satisfiability witness for `joint_constitution`.
Two households have patiences `1 / 2` and `3 / 4`.
Wealth is `4` for each household.
Other income is `1 / 4` for each household.
The evidence functions are `σ / 4` and `σ / 2`.
Every hypothesis is discharged at these concrete primitives.
The headline is then applied by name. -/
theorem joint_constitution_witness :
    let D := TrancheFromProduction.D 1 2 1
    ∃ σs ∈ GeneralEvidence.feas (fun σ => σ / 4) 1 1,
      ∃ R ∈ Icc (1 : ℝ) (1 + GeneralEvidence.flg (1 / 2) D 1 (fun σ => σ / 4)
          (fun σ => σ / 2) σs / IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] 1),
      let n := GeneralEvidence.flg (1 / 2) D 1 (fun σ => σ / 4) (fun σ => σ / 2) σs
      let S := IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] R
      let I := S + n
      let P := TrancheFromProduction.pstar (TrancheFromProduction.val (1 / 4) D)
        (TrancheFromProduction.val (UnanimousTranche.dmin ![1 / 2, 3 / 4]) D) S
      ClaimsIncentive.gain (1 - σs / 4) 1 1 ≤ 0 ∧
      (∀ σ ∈ GeneralEvidence.feas (fun σ => σ / 4) 1 1,
        GeneralEvidence.flg (1 / 2) D 1 (fun σ => σ / 4) (fun σ => σ / 2) σ ≤ n) ∧
      (R - 1) * S = n ∧
      (∀ h, ∀ τ, 0 ≤ τ → τ < ![4, 4] h →
        IncomeFixedPoint.U (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R τ
          ≤ IncomeFixedPoint.U (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R
            (IncomeFixedPoint.ts (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R)) ∧
      TrancheFromProduction.val (1 / 4) D ≤ P ∧ P ≤ S ∧
      (∀ h, 0 ≤ IncomeFixedPoint.ts (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R / S
          * TrancheFromProduction.val (![1 / 2, 3 / 4] h) D
        - IncomeFixedPoint.ts (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R / S * P) ∧
      ((1 : ℝ) < I →
        fund (kh 1 1) I (rh I 1 1) = I + 1 ∧ capc I (rh I 1 1) (kh 1 1) = 1 ∧
        pay (kh 1 1) I (rh I 1 1) = I - 1 ∧ ReserveChoice.covers 1 1 1 ∧
        ∀ C T', 0 ≤ T' → ReserveChoice.covers 1 C T' → I - C ≤ I - 1) := by
  have hS1 : 0 < IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] 1 := by
    rw [S_one_wit]; norm_num
  exact joint_constitution
    (H := Fin 2) (δ := ![1 / 2, 3 / 4]) (wv := ![4, 4]) (y := ![1 / 4, 1 / 4])
    (by intro h; fin_cases h <;> norm_num)
    (by intro h; fin_cases h <;> norm_num)
    (by intro h; fin_cases h <;> norm_num)
    (by intro h; fin_cases h <;> norm_num)
    (al := fun σ => σ / 4) (be := fun σ => σ / 2)
    (by continuity) (by continuity)
    (πp := 1 / 2) (wf := 1) (B := 1) (k := 1) (by norm_num)
    (g := 1) (A := 2) (c := 1) (δs := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [dmin_wit]; norm_num)
    hS1
    (by
      simp only [TrancheFromProduction.val, TrancheFromProduction.D,
        TrancheFromProduction.pistar]
      rw [S_one_wit]; norm_num)
    (by simp [GeneralEvidence.flg, TrancheFromProduction.D,
      TrancheFromProduction.pistar]; norm_num)
    (Lmax := 1) (T := 1) (by norm_num) (by norm_num)

/-- NEGATIVE for `joint_constitution`.
The same primitives are kept, except the tranche share is `g = 100`.
This drops the named hypothesis `hcap`.
The seller valuation is then `200 / 3`.
Total contributions stay below `8` at every return.
So no price can lie between the valuation and contributions.
The full headline conclusion is false. -/
theorem joint_constitution_NEGATIVE :
    ¬ (let D := TrancheFromProduction.D 100 2 1
    ∃ σs ∈ GeneralEvidence.feas (fun σ => σ / 4) 1 1,
      ∃ R ∈ Icc (1 : ℝ) (1 + GeneralEvidence.flg (1 / 2) D 1 (fun σ => σ / 4)
          (fun σ => σ / 2) σs / IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] 1),
      let n := GeneralEvidence.flg (1 / 2) D 1 (fun σ => σ / 4) (fun σ => σ / 2) σs
      let S := IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] R
      let I := S + n
      let P := TrancheFromProduction.pstar (TrancheFromProduction.val (1 / 4) D)
        (TrancheFromProduction.val (UnanimousTranche.dmin ![1 / 2, 3 / 4]) D) S
      ClaimsIncentive.gain (1 - σs / 4) 1 1 ≤ 0 ∧
      (∀ σ ∈ GeneralEvidence.feas (fun σ => σ / 4) 1 1,
        GeneralEvidence.flg (1 / 2) D 1 (fun σ => σ / 4) (fun σ => σ / 2) σ ≤ n) ∧
      (R - 1) * S = n ∧
      (∀ h, ∀ τ, 0 ≤ τ → τ < ![4, 4] h →
        IncomeFixedPoint.U (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R τ
          ≤ IncomeFixedPoint.U (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R
            (IncomeFixedPoint.ts (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R)) ∧
      TrancheFromProduction.val (1 / 4) D ≤ P ∧ P ≤ S ∧
      (∀ h, 0 ≤ IncomeFixedPoint.ts (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R / S
          * TrancheFromProduction.val (![1 / 2, 3 / 4] h) D
        - IncomeFixedPoint.ts (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R / S * P) ∧
      ((1 : ℝ) < I →
        fund (kh 1 1) I (rh I 1 1) = I + 1 ∧ capc I (rh I 1 1) (kh 1 1) = 1 ∧
        pay (kh 1 1) I (rh I 1 1) = I - 1 ∧ ReserveChoice.covers 1 1 1 ∧
        ∀ C T', 0 ≤ T' → ReserveChoice.covers 1 C T' → I - C ≤ I - 1)) := by
  rintro ⟨σs, _hσ, R, hR, _hgain, _hmax, _hRe, _hopt, hvalP, hPS, _hgains, _hres⟩
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le one_pos hR.1
  have hval : TrancheFromProduction.val (1 / 4) (TrancheFromProduction.D 100 2 1)
      = 200 / 3 := by
    norm_num [TrancheFromProduction.val, TrancheFromProduction.D,
      TrancheFromProduction.pistar]
  have hSlt : IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] R < 8 := by
    unfold IncomeFixedPoint.S
    rw [Fin.sum_univ_two]
    have h0 := (IncomeFixedPoint.ts_mem (δ := (1 : ℝ) / 2) (w := 4) (y := 1 / 4)
      (R := R) (by norm_num) (by norm_num) hR0 (by norm_num)).2
    have h1 := (IncomeFixedPoint.ts_mem (δ := (3 : ℝ) / 4) (w := 4) (y := 1 / 4)
      (R := R) (by norm_num) (by norm_num) hR0 (by norm_num)).2
    norm_num at h0 h1 ⊢
    linarith
  rw [hval] at hvalP
  have h1 : (200 : ℝ) / 3 ≤ TrancheFromProduction.pstar (200 / 3)
      (TrancheFromProduction.val (UnanimousTranche.dmin ![1 / 2, 3 / 4])
        (TrancheFromProduction.D 100 2 1))
      (IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] R) := hvalP
  have h2 : TrancheFromProduction.pstar
      (TrancheFromProduction.val (1 / 4) (TrancheFromProduction.D 100 2 1))
      (TrancheFromProduction.val (UnanimousTranche.dmin ![1 / 2, 3 / 4])
        (TrancheFromProduction.D 100 2 1))
      (IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] R)
      ≤ IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] R := hPS
  rw [hval] at h2
  linarith

#print axioms JointConstitution.joint_constitution
#print axioms JointConstitution.S_one_wit
#print axioms JointConstitution.dmin_wit
#print axioms JointConstitution.joint_constitution_witness
#print axioms JointConstitution.joint_constitution_NEGATIVE

end JointConstitution
