/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopAmendGuard
import CompleteLoopAmendForever

/-!
# Who guards the upper limit on the levy, with no last date

`CompleteLoopAmendGuard.raise_never_carries` guards the upper limit on a
finite tree: a motion that lowers nobody's dues and opens no shut gate never
carries. `CompleteLoopAmendForever.voters_guard_the_limit` guards the lower
limit with no last date, for voters who compare whole economies. This file
guards the upper limit with no last date, for voters who see only their own
dues, in the gain sense of `CompleteLoopVoteTreeCut.VInf.Gains`: some plan
ahead by a fixed amount at infinitely many depths.

## PROVED

- `raise_never_gains_inf`: in an allocation with no last date, a household
  does not gain when its incomes fall at no node. Its plan under the lower
  incomes consumes no more, node by node, than the same plan under the
  incomes in force, and that plan already catches up with every rival.
- `raise_never_carries_inf`: so no decisive coalition carries such a change,
  under a quota of at least a half and nonnegative claim shares.
- `dues_raise_never_carries_inf`: the same for a motion that raises the levy
  share at every node, read through `CompleteLoopAmendMotion.yMotion`, when
  what each household bears and output are nonnegative.
- `over_limit_still_breaks`: the yearly rule keeps both limits and a rule
  raising 201 breaks the upper one (`CompleteLoopAmendGuard`).

## Limits

- A motion that opens a shut gate is not covered: `VInf.Gains` keeps the
  gates in force, so opening one is a whole-economy comparison, as in
  `CompleteLoopAmendForever`. Nor is a motion that raises dues at some nodes
  and lowers them at others.
- Voters take returns, output, later splits and later investment as given.
- This guards motions against the upper limit. It does not choose the levy
  rule, and it does not guard the lower limit.
-/

namespace CompleteLoopAmendGuardInfinite

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl CompleteLoopRepairTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeCut
  CompleteLoopTreeInf CompleteLoopAmendGuard CompleteLoopAmendMotion
  CompleteLoopTreeRangeInfinite CrraGeneralSigma

universe u

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I]
  [Fintype κ] [Fintype J] {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)}
  {a : I → IHist S → ℝ}

/-- **Raising dues everywhere is never a gain, with no last date (PROVED).**
If household `j`'s incomes under the motion are no higher at any node, it
does not gain in the sense of `VInf.Gains`. -/
theorem raise_never_gains_inf (hA : W.Alloc c z a) (hσ : ∀ j, 1 < W.σ j)
    (hπ : ∀ j n, 0 ≤ (W.house c).π j n) {j : I} {n : IHist S}
    {y' : I → IHist S → ℝ} (hle : ∀ k, y' j k ≤ W.y c z j k) :
    ¬ W.Gains c z a j n y' := by
  rintro ⟨b, hbl, -, hbp, η, hη, hfr⟩
  have hcons : ∀ k, cN (W.house c) (W.r c z) y' j b k
      ≤ cN (W.house c) (W.r c z) (W.y c z) j b k := by
    intro k
    unfold cN
    linarith [hle k]
  have hpos : ∀ k, 0 < cN (W.house c) (W.r c z) (W.y c z) j b k :=
    fun k => (hbp k).trans_le (hcons k)
  have hval : ∀ N, valN (W.at c z y') 0 j b N
      ≤ valN (W.at c z (W.y c z)) 0 j b N := by
    intro N
    unfold valN dsum
    refine sum_le_sum fun t _ => sum_le_sum fun h _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hπ j ⟨t, h⟩)
    show (W.at c z y').u j (CompleteLoopTree.cnsA (W.at c z y') 0 j b ⟨t, h⟩)
      ≤ (W.at c z (W.y c z)).u j (CompleteLoopTree.cnsA (W.at c z (W.y c z)) 0 j b ⟨t, h⟩)
    rw [show CompleteLoopTree.cnsA (W.at c z y') 0 j b ⟨t, h⟩
        = cN (W.house c) (W.r c z) y' j b ⟨t, h⟩ from rfl,
      show CompleteLoopTree.cnsA (W.at c z (W.y c z)) 0 j b ⟨t, h⟩
        = cN (W.house c) (W.r c z) (W.y c z) j b ⟨t, h⟩ from rfl]
    show crraE (W.σ j) _ ≤ crraE (W.σ j) _
    rw [crraE_eq (hbp ⟨t, h⟩), crraE_eq (hpos ⟨t, h⟩)]
    exact CompleteLoopTreeRange.crra_mono (by linarith [hσ j])
      (by linarith [hσ j]) (hbp ⟨t, h⟩) (hcons ⟨t, h⟩)
  have hbest := hA.best j b hbl hpos (η / 2) (half_pos hη)
  obtain ⟨N, h1, h2⟩ := (hfr.and_eventually hbest).exists
  have h3 := hval N
  linarith

/-- **Such a motion never carries, with no last date (PROVED).** Under a
quota of at least a half and nonnegative claim shares, a decisive coalition
is nonempty, and nobody in it gains from incomes that fall at no node. -/
theorem raise_never_carries_inf (hA : W.Alloc c z a) (hσ : ∀ j, 1 < W.σ j)
    (hπ : ∀ j n, 0 ≤ (W.house c).π j n) {n : IHist S}
    (hq : 1 / 2 ≤ (W.rl n).quota)
    (hx : ∀ i, 0 ≤ xN (W.full c) plain z a n i)
    {y' : I → IHist S → ℝ} (hle : ∀ j k, y' j k ≤ W.y c z j k) :
    ¬ W.Moves c z a n y' := by
  rintro ⟨G, hG, hg⟩
  obtain ⟨i, hi⟩ := decisive_nonempty hq hx hG
  exact raise_never_gains_inf hA hσ hπ (hle i) (hg i hi)

/-- **A motion that only raises the levy share never carries (PROVED).**
The changed incomes are those of `yMotion`: each household saves its part
of the fall in the levy, and here there is no fall. -/
theorem dues_raise_never_carries_inf (hA : W.Alloc c z a) (hσ : ∀ j, 1 < W.σ j)
    (hπ : ∀ j n, 0 ≤ (W.house c).π j n) {n : IHist S}
    (hq : 1 / 2 ≤ (W.rl n).quota)
    (hx : ∀ i, 0 ≤ xN (W.full c) plain z a n i) {lam' : IHist S → ℝ}
    (hraise : ∀ j k, ((W.full c).lam k - lam' k)
      * yN (W.full c) plain z k * bears (W.full c) z a k j ≤ 0) :
    ¬ W.Moves c z a n (yMotion (W.full c) z a lam') := by
  refine raise_never_carries_inf hA hσ hπ hq hx fun j k => ?_
  show yMotion (W.full c) z a lam' j k ≤ W.y c z j k
  unfold yMotion
  have : (nums (W.full c) plain z).2 j k = W.y c z j k := rfl
  rw [this]
  linarith [hraise j k]

/-- **Witness (PROVED).** The yearly rule keeps both limits. Raising 201
everywhere breaks the upper one, so the motion guarded above is the motion
that would break it. -/
theorem over_limit_still_breaks :
    (raiseRule 150 200 : LevyRule Disturbance) ∈
        CompleteLoopAmend.Keeps (adminCost canonicalInstitutionalState) 200 ∧
      (fun _ _ => 201 : LevyRule Disturbance) ∉
        CompleteLoopAmend.Keeps (adminCost canonicalInstitutionalState) 200 :=
  over_limit_witness

end CompleteLoopAmendGuardInfinite

#print axioms CompleteLoopAmendGuardInfinite.raise_never_gains_inf
#print axioms CompleteLoopAmendGuardInfinite.raise_never_carries_inf
#print axioms CompleteLoopAmendGuardInfinite.dues_raise_never_carries_inf
#print axioms CompleteLoopAmendGuardInfinite.over_limit_still_breaks
