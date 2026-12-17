/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OwnershipDynamicsRegimes
import LeviesAndInheritance
import EndogenousIncomeExpenditureSaving

/-!
# Ownership successor at derived kappa (Stage 1674)

Roadmap Closure 1667--1716, Milestone 46, Stage 1674:
`OwnershipSuccessorDerivedKappa`. Integrated in v2.34. Classified BRIDGE by the overlap audit.

Stage 1640 composed the next-distribution map (regime successor
then levy step). This stage reads the ownership successor at the
derived fractions of Stage 1668 (`weightsOf par`, patience
weights): the Stage 1257 successor `shareSuccessor par c γi x` is
the issuance step at the used rule applied to `saveStep` at the
derived fractions, stays on the simplex with its equal-part floor
and conditional strict positivity (`successor_simplex_floor`), the
Stage 1261 levy successor at the derived fractions stays on the
simplex with floor `τ / card I`
(`levySuccessor_simplex_floor`), zero interest recovers the derived-fraction successor
from the regime successor (`zero_interest_recovers`),
and -- the M47 identification input -- rescaling the derived
fractions by any nonzero factor leaves the saving step, hence the
successor shares, unchanged (Stage 1249
`saving_weights_not_identified`).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par`, validity, constitution `c` with bounds, issuance rate, levy rate, shares `x` simplex | Supplied |
| Successor at derived fractions: simplex, equal-part floor, conditional positivity | Derived (Stage 1257) |
| Levy successor at derived fractions: simplex, floor `τ / card I` | Derived (Stage 1261) |
| Zero-interest recovery of levy successor | Derived (Stage 1297) |
| Scale invariance of saving step at derived fractions | Derived (Stage 1249) |
| Level of derived fractions from successor shares | Not derived; NEGATIVE below, M47 |
| Issuance rate / levy rate derived from optimality | Not claimed; M49 |

**NEGATIVE.** `successor_does_not_pin_kappa_level_NEGATIVE`: for
every nonzero rescaling, the saving step at rescaled derived
fractions equals the step at the derived fractions, so successor
shares cannot pin the level of `κ`. At zero issuance the
equal-part floor is not positive either: any unconditional floor
must come from the levy leg, not from issuance that does not
happen.

**Non-vacuity.** `witness_concrete`: Stage 1257
`share_map_witness` successor `(3/8, 5/8)` at equal shares and
Stage 1261 `levy_witness` levy successor `(1/8, 7/8)`.

**Status: PARTIAL (BRIDGE).** The ownership successor at derived
`κ` is characterised with simplex, floors and scale invariance.
Pinning the level of `κ` from observables is M47.
-/

namespace OwnershipSuccessorDerivedKappa

/-- **Headline (BRIDGE, PARTIAL).** Successor and levy successor
at derived fractions on the simplex with floors, conditional
positivity, zero-interest recovery, and scale invariance of the
saving step. -/
theorem ownership_successor_derived_kappa_PARTIAL
    {I κ J P : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype κ] [Fintype J] [DecidableEq J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (c : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1)
    (γi τ : ℝ) (hγi : 0 ≤ γi)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (lender : I) (x : I → ℝ) (hx : VotedOwnership.Simplex x)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (hsx : VotedOwnership.Simplex s.x) :
    VotedOwnership.Simplex
        (OwnershipShareMap.shareSuccessor par c γi x) ∧
    (∀ i, (1 - GovernanceFeedbackAndAmendment.lamUsed c x) * γi
            / (Fintype.card I : ℝ) / (1 + γi)
          ≤ OwnershipShareMap.shareSuccessor par c γi x i) ∧
    (0 < γi → GovernanceFeedbackAndAmendment.lamUsed c x < 1 →
        ∀ i, 0 < OwnershipShareMap.shareSuccessor par c γi x i) ∧
    VotedOwnership.Simplex
        (LeviesAndInheritance.levySuccessor γi
          (GovernanceFeedbackAndAmendment.lamUsed c x)
          (OwnershipShareMap.weightsOf par) τ x) ∧
    (∀ i, τ / (Fintype.card I : ℝ)
        ≤ LeviesAndInheritance.levySuccessor γi
            (GovernanceFeedbackAndAmendment.lamUsed c x)
            (OwnershipShareMap.weightsOf par) τ x i) ∧
    OwnershipDynamicsRegimes.regimeSuccessor par c γi 0 lender x
      = OwnershipShareMap.shareSuccessor par c γi x ∧
    ∀ cscale : ℝ, cscale ≠ 0 →
      ConstrainedShares.saveStep
          (fun i => cscale * OwnershipShareMap.weightsOf par i) s.x
        = ConstrainedShares.saveStep
            (OwnershipShareMap.weightsOf par) s.x := by
  have hlam := OwnershipShareMap.lamUsed_mem_Icc c x hlo0 hlo1
  obtain ⟨hsucc_simplex, hsucc_floor, -, hsucc_pos⟩ :=
    OwnershipShareMap.successor_simplex_floor par V c hlo0 hlo1 γi
      hγi x hx
  obtain ⟨hlevy_simplex, hlevy_floor⟩ :=
    LeviesAndInheritance.levySuccessor_simplex_floor hγi hlam.1
      hlam.2 hτ0 hτ1 (fun i => V.hβi i) hx
  have hscale :=
    (EndogenousIncomeExpenditureSaving.saving_weights_not_identified
      par s V hsx).1
  exact ⟨hsucc_simplex, hsucc_floor, hsucc_pos, hlevy_simplex,
    hlevy_floor,
    OwnershipDynamicsRegimes.zero_interest_recovers par c γi lender x,
    fun cscale hc => hscale cscale (OwnershipShareMap.weightsOf par)
      hc⟩

/-- **NEGATIVE.** Rescaling derived fractions changes no saving
step, so successor shares do not pin the level of `κ`; and at zero
issuance the equal-part floor is not positive. -/
theorem successor_does_not_pin_kappa_level_NEGATIVE
    {I κ J P : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype κ] [Fintype J] [DecidableEq J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (c : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1)
    (x : I → ℝ) (hx : VotedOwnership.Simplex x)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (hsx : VotedOwnership.Simplex s.x) :
    (∀ cscale : ℝ, cscale ≠ 0 →
      ConstrainedShares.saveStep
          (fun i => cscale * OwnershipShareMap.weightsOf par i) s.x
        = ConstrainedShares.saveStep
            (OwnershipShareMap.weightsOf par) s.x) ∧
    ¬ 0 < (1 - GovernanceFeedbackAndAmendment.lamUsed c x) * (0 : ℝ)
        / (Fintype.card I : ℝ) / (1 + 0) := by
  have hscale :=
    (EndogenousIncomeExpenditureSaving.saving_weights_not_identified
      par s V hsx).1
  refine ⟨fun cscale hc =>
    hscale cscale (OwnershipShareMap.weightsOf par) hc, fun hpos => ?_⟩
  obtain ⟨-, -, hiff, -⟩ :=
    OwnershipShareMap.successor_simplex_floor par V c hlo0 hlo1 0
      le_rfl x hx
  exact lt_irrefl 0 (hiff.mp hpos).1

/-- **Non-vacuity witness.** Successor `(3/8, 5/8)` at equal
shares, levy successor `(1/8, 7/8)` from `(0, 1)`. -/
theorem witness_concrete :
    DynamicComputeEquilibriumState.ParamsValid
        (OwnershipShareMap.witnessParamsOf 1) ∧
    VotedOwnership.Simplex (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
    OwnershipShareMap.shareSuccessor
        (OwnershipShareMap.witnessParamsOf 1)
        OwnershipShareMap.witnessConstitution (1 / 4)
        ![1 / 2, 1 / 2] = ![3 / 8, 5 / 8] ∧
    LeviesAndInheritance.levySuccessor (1 / 4) 1 ![1 / 2, 5 / 6]
        (1 / 4) ![0, 1] = ![1 / 8, 7 / 8] := by
  obtain ⟨hV, -, hsimplex, -, -, -, -, hsucc, -, -, -⟩ :=
    OwnershipShareMap.share_map_witness
  exact ⟨hV, hsimplex, hsucc, LeviesAndInheritance.levy_witness.1⟩


/-- Concrete two-type state for the strict witness: unit stocks,
equal shares. -/
noncomputable def witnessState :
    DynamicComputeEquilibriumState.DynamicState (Fin 2) Unit :=
  ⟨1, 1, ![1 / 2, 1 / 2], fun _ => 1 / 4,
    ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      0, 0⟩,
    ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩,
    ⟨∅, ∅, 1 / 2, 0⟩,
    ⟨(), (), 0, 0, fun _ => [], fun _ => DisputeFinality.init⟩⟩

/-- **Strict witness.** The headline applied at the witness
parameters and constitution, issuance and levy rates `1 / 4`,
lender `0`, equal shares, and the concrete state above. The
simplex and floor legs are stated; the full application is in
the proof. -/
theorem headline_witness :
    VotedOwnership.Simplex
        (OwnershipShareMap.shareSuccessor
          (OwnershipShareMap.witnessParamsOf 1)
          OwnershipShareMap.witnessConstitution (1 / 4)
          ![1 / 2, 1 / 2]) ∧
      VotedOwnership.Simplex
        (LeviesAndInheritance.levySuccessor (1 / 4)
          (GovernanceFeedbackAndAmendment.lamUsed
            OwnershipShareMap.witnessConstitution ![1 / 2, 1 / 2])
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1)) (1 / 4)
          ![1 / 2, 1 / 2]) := by
  have h := ownership_successor_derived_kappa_PARTIAL
    (OwnershipShareMap.witnessParamsOf 1)
    (OwnershipShareMap.witness_valid 1 one_pos)
    OwnershipShareMap.witnessConstitution
    (by norm_num [OwnershipShareMap.witnessConstitution])
    (by norm_num [OwnershipShareMap.witnessConstitution])
    (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    0 ![1 / 2, 1 / 2]
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩
    witnessState
    ⟨fun i => by fin_cases i <;> norm_num [witnessState],
      by norm_num [witnessState, Fin.sum_univ_two]⟩
  exact ⟨h.1, h.2.2.2.1⟩

/-- **Strict NEGATIVE: `hτ1` dropped.** Same witness model with
levy rate `2` in place of `1 / 4`: the levy floor leg fails at
type `0`. The levy successor there is `5 / 8`, below the floor
`2 / 2 = 1`. -/
theorem levy_rate_two_drop_NEGATIVE :
    ¬ (2 : ℝ) / (Fintype.card (Fin 2) : ℝ)
      ≤ LeviesAndInheritance.levySuccessor (1 / 4)
          (GovernanceFeedbackAndAmendment.lamUsed
            OwnershipShareMap.witnessConstitution ![1 / 2, 1 / 2])
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1)) 2
          ![1 / 2, 1 / 2] 0 := by
  have hlam := OwnershipShareMap.share_map_witness.2.2.2.1
  have hsucc := OwnershipShareMap.share_map_witness.2.2.2.2.2.2.2.1
  have hlevy : LeviesAndInheritance.levySuccessor (1 / 4)
        (GovernanceFeedbackAndAmendment.lamUsed
          OwnershipShareMap.witnessConstitution ![1 / 2, 1 / 2])
        (OwnershipShareMap.weightsOf
          (OwnershipShareMap.witnessParamsOf 1)) 2
        ![1 / 2, 1 / 2] 0 = 5 / 8 := by
    unfold LeviesAndInheritance.levySuccessor
      LeviesAndInheritance.levyStep
    rw [hlam]
    have hstep : ConstrainedShares.stepK (1 / 4) 1
        (OwnershipShareMap.weightsOf
          (OwnershipShareMap.witnessParamsOf 1)) ![1 / 2, 1 / 2]
        = ![3 / 8, 5 / 8] := by
      unfold OwnershipShareMap.shareSuccessor at hsucc
      rwa [hlam] at hsucc
    rw [hstep]
    norm_num
  rw [hlevy]
  norm_num

end OwnershipSuccessorDerivedKappa

#print axioms
  OwnershipSuccessorDerivedKappa.ownership_successor_derived_kappa_PARTIAL
#print axioms
  OwnershipSuccessorDerivedKappa.successor_does_not_pin_kappa_level_NEGATIVE
#print axioms OwnershipSuccessorDerivedKappa.witness_concrete

#print axioms OwnershipSuccessorDerivedKappa.witnessState
#print axioms OwnershipSuccessorDerivedKappa.headline_witness
#print axioms OwnershipSuccessorDerivedKappa.levy_rate_two_drop_NEGATIVE
