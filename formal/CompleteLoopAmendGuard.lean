/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopAmendMotion

/-!
# Who guards the upper limit on the levy

`CompleteLoopAmend.Keeps` holds two limits on a levy rule: never raise more than
`hi`, and cover a repair when the books show that one has failed. The lower
limit is guarded in `CompleteLoopAmendForever`, by voters who compare whole
economies. This file is about the upper one, and here voters who see only
their own dues are enough.

## PROVED

- `breaks_iff`: a rule breaks the limits exactly when it raises more than `hi`
  somewhere, or less than two administrations at a state whose stock is below
  one.
- `raise_never_gains`: a motion that lowers a household's dues nowhere and opens
  no shut gate is no gain for it.
- `raise_never_carries`: so under a quota of a half or more it does not carry.
- `over_limit_witness`: numbers for `breaks_iff`. The yearly rule keeps both
  limits, and a rule that raises 201 breaks the upper one.

## NEGATIVE

- In `CompleteLoopAmendMotion`, `last_levy_falls`: the same voters end the levy
  one date before the end. So what guards the upper limit does not guard the
  lower one.

## Limits

- **A rule above the largest levy that also opens a gate is not covered.** Nor is
  one that raises dues at some nodes and lowers them at others.
- Voters take returns, output, later splits and later investment as given.
- Whole economies with a levy above the limit are not compared here.
- The tree is finite.
-/

namespace CompleteLoopAmendGuard

open Finset
open DatedJointExistence InstitutionalAccessControl CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopAmend CompleteLoopAmendMotion
  CrraGeneralSigma

/-! ## Breaking the two limits -/

/-- **Breaking the limits, exactly.** A rule is outside `Keeps c hi` when
it raises more than `hi` somewhere, or raises less than two
administrations at a state whose budget is below one administration. -/
theorem breaks_iff {St : Type*} {c hi : ℕ} {g : LevyRule St} :
    g ∉ Keeps c hi ↔ (∃ h x, hi < g h x) ∨
      (∃ h x, x.budget < adminCost x ∧ g h x < 2 * c) := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    exact h fun k x => ⟨hne.1 k x, hne.2 k x⟩
  · rintro (⟨k, x, h1⟩ | ⟨k, x, h1, h2⟩) hk
    · exact absurd (hk k x).1 (not_le.2 h1)
    · exact absurd ((hk k x).2 h1) (not_le.2 h2)

/-! ## The upper limit: a motion that only raises dues never carries -/

section Upper

variable {Nd I κ J : Type*} [Fintype Nd] [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ} {lam' kap' : Nd → ℝ} {m : Nd}

/-- **Raising dues everywhere is never a gain (PROVED).** If a
motion opens no shut gate and what household `j` owes does not fall at any
node, then `j` does not gain from it. In particular a motion whose only
effect is to break the largest levy upwards gains nobody. -/
theorem raise_never_gains {j : I} (hσ : 1 < V.σ j)
    (hπ : ∀ k, 0 < V.P.β j ^ V.tr.rank k * V.pr k)
    (hb : BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums V plain z).1
      (nums V plain z).2 j (a j))
    (hshut : ∀ k, V.kap k = 0 → kap' k = 0)
    (hraise : ∀ k, (V.lam k - lam' k) * yN V plain z k * bears V z a k j ≤ 0) :
    ¬ GainsMotion V z a lam' kap' m j := by
  intro hg
  have hpos := motion_gain_le hσ hπ hb hshut hg
  have hnonpos : ∑ k, mu V plain z a j k *
      ((V.lam k - lam' k) * yN V plain z k * bears V z a k j) ≤ 0 :=
    sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hπ k).le (Real.rpow_nonneg (hb.2.1 k).le _)) (hraise k)
  linarith

/-- **Such a motion never carries.** Under a quota of at least a half and
nonnegative claim shares, a decisive coalition is nonempty, and nobody in
it gains from a motion that only raises dues and opens no gate. -/
theorem raise_never_carries (hq : 1 / 2 ≤ (V.rl m).quota)
    (hx : ∀ i, 0 ≤ xN V plain z a m i)
    (hσ : ∀ j, 1 < V.σ j)
    (hπ : ∀ j k, 0 < V.P.β j ^ V.tr.rank k * V.pr k)
    (hb : ∀ j, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums V plain z).1
      (nums V plain z).2 j (a j))
    (hshut : ∀ k, V.kap k = 0 → kap' k = 0)
    (hraise : ∀ j k, (V.lam k - lam' k) * yN V plain z k * bears V z a k j ≤ 0) :
    ¬ MotionCarries V z a lam' kap' m := by
  rintro ⟨G, hG, hg⟩
  obtain ⟨i, hi⟩ := decisive_nonempty hq hx hG
  exact raise_never_gains (hσ i) (hπ i) (hb i) hshut (hraise i) (hg i hi)

end Upper

/-- **Witness (PROVED).** The yearly rule keeps both limits. Raising 201 everywhere
breaks the upper one. -/
theorem over_limit_witness :
    (raiseRule 150 200 : LevyRule Disturbance) ∈
        Keeps (adminCost canonicalInstitutionalState) 200 ∧
      (fun _ _ => 201 : LevyRule Disturbance) ∉
        Keeps (adminCost canonicalInstitutionalState) 200 :=
  ⟨cutBack_keeps.1, breaks_iff.2 (.inl ⟨[], canonicalInstitutionalState, by norm_num⟩)⟩

end CompleteLoopAmendGuard

#print axioms CompleteLoopAmendGuard.breaks_iff
#print axioms CompleteLoopAmendGuard.raise_never_gains
#print axioms CompleteLoopAmendGuard.raise_never_carries
#print axioms CompleteLoopAmendGuard.over_limit_witness
