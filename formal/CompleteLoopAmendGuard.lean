/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopAmendValue
import CompleteLoopAmendFloor

/-!
# Who guards the two limits

`CompleteLoopAmend.Keeps` is the two limits on a levy rule: never raise
more than `hi`, and raise at least two administrations when the books show
a failed repair. `CompleteLoopAmendFloor` left open who guards them. This
file attempts that point. The answer is in two parts, and they are not the
same kind of guard.

## PARTIAL

- `breaks_iff`: breaking the limits is exactly breaking the largest levy
  somewhere, or breaking the repair floor at a short state.
- Upper limit, own dues: `raise_never_gains` and `raise_never_carries`. A
  motion that raises what a household owes everywhere and opens no shut
  gate is never a gain for that household, so under a quota of at least a
  half it never carries. This uses `motion_gain_le`. Voters here look at
  their own dues, as in `CompleteLoopAmendMotion`, not at the whole
  economy.
- Lower limit, whole economy: `patient_guards_lower`. Patient voters who
  compare whole equilibria, as in `CompleteLoopAmendValue`, guard the
  floor against ending the levy: from some length on, every household is
  worth strictly more under a rule in the band than under no levy, and no
  decisive coalition prefers ending it. This composes `levy_worth_more`
  with `ending_never_carries`. Patience is
  `1 ≤ β j * ((1 - δ) ^ θ) ^ (1 - σ j)` for every household.
- `guard_witness`: the yearly rule keeps both limits, a rule raising 201
  breaks the largest levy, and no levy breaks the repair floor at a state
  with an empty budget.

## Limits, exact

- The lower guard is against ending the levy at the first date only. A
  rule that breaks the floor by a little, raising something but less than
  two administrations at a short state, is not compared. A motion late in
  the tree is not covered; near the last date the levy falls, by
  `last_levy_falls`.
- The upper guard is against a motion that raises dues everywhere and
  opens no gate. A rule breaking the largest levy while opening gates, or
  lowering dues somewhere, is not ruled out by it. No whole-economy worth
  comparison against a rule above the largest levy is proved here.
- Length and patience cannot be dropped: `one_date_NEGATIVE` (one date,
  everybody who owes part of the levy prefers ending it) and
  `closed_agenda_NEGATIVE` (if the levy may not be proposed again, it
  stays ended although everybody would restore it).
- The tree is finite. No last date is not claimed. The patience needed
  here is high; it is the opposite direction from the patience condition
  for owners who never work, so the two regimes must be stated apart.
-/

namespace CompleteLoopAmendGuard

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CompleteLoopVoteTreeBounds CompleteLoopAmend CompleteLoopAmendMotion CompleteLoopAmendValue
  CompleteLoopAmendFloor CrraGeneralSigma

universe w'

/-! ## Breaking the two limits -/

/-- **Breaking the limits, exactly.** A rule is outside `Keeps c hi` when
it raises more than `hi` somewhere, or raises less than two
administrations at a state whose budget is below one administration. -/
theorem breaks_iff {St : Type*} {c hi : ℕ} {g : LevyRule St} :
    g ∉ Keeps c hi ↔ (∃ h x, hi < g h x) ∨
      (∃ h x, x.budget < adminCost x ∧ g h x < 2 * c) := by
  unfold Keeps
  simp only [Set.mem_setOf_eq, not_forall, not_and, not_le, not_imp]
  constructor
  · rintro ⟨h, x, hh | hh⟩
    · exact Or.inl ⟨h, x, hh⟩
    · exact Or.inr ⟨h, x, hh⟩
  · rintro (⟨h, x, hh⟩ | ⟨h, x, hh⟩)
    · exact ⟨h, x, Or.inl hh⟩
    · exact ⟨h, x, Or.inr hh⟩

/-! ## The upper limit: a motion that only raises dues never carries -/

section Upper

variable {Nd I κ J : Type*} [Fintype Nd] [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ} {lam' kap' : Nd → ℝ} {m : Nd}

/-- **Raising dues everywhere is never a gain (PARTIAL guard).** If a
motion opens no shut gate and what household `j` owes does not fall at any
node, valued at its own marginal utility, then `j` does not gain from it.
In particular a motion whose only effect is to break the largest levy
upwards gains nobody. -/
theorem raise_never_gains {j : I} (hσ : 1 < V.σ j)
    (hπ : ∀ k, 0 < V.P.β j ^ V.tr.rank k * V.pr k)
    (hb : BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums V plain z).1
      (nums V plain z).2 j (a j))
    (hshut : ∀ k, V.kap k = 0 → kap' k = 0)
    (hmu : ∀ k, 0 ≤ mu V plain z a j k)
    (hraise : ∀ k, (V.lam k - lam' k) * yN V plain z k * bears V z a k j ≤ 0) :
    ¬ GainsMotion V z a lam' kap' m j := by
  intro hg
  have hpos := motion_gain_le hσ hπ hb hshut hg
  have hnonpos : ∑ k, mu V plain z a j k *
      ((V.lam k - lam' k) * yN V plain z k * bears V z a k j) ≤ 0 :=
    sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hmu k) (hraise k)
  linarith

/-- **Such a motion never carries.** Under a quota of at least a half and
nonnegative claim shares, a decisive coalition is nonempty, and nobody in
it gains from a motion that only raises dues and opens no gate. -/
theorem raise_never_carries (hq : 1 / 2 ≤ V.rule.quota)
    (hx : ∀ i, 0 ≤ xN V plain z a m i)
    (hσ : ∀ j, 1 < V.σ j)
    (hπ : ∀ j k, 0 < V.P.β j ^ V.tr.rank k * V.pr k)
    (hb : ∀ j, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums V plain z).1
      (nums V plain z).2 j (a j))
    (hshut : ∀ k, V.kap k = 0 → kap' k = 0)
    (hmu : ∀ j k, 0 ≤ mu V plain z a j k)
    (hraise : ∀ j k, (V.lam k - lam' k) * yN V plain z k * bears V z a k j ≤ 0) :
    ¬ MotionCarries V z a lam' kap' m := by
  rintro ⟨G, hG, hg⟩
  obtain ⟨i, hi⟩ := decisive_nonempty hq hx hG
  exact raise_never_gains (hσ i) (hπ i) (hb i) hshut (hmu i) (hraise i) (hg i hi)

end Upper

/-! ## The lower limit: patient voters seeing the whole economy -/

section Lower

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **Patient voters guard the repair floor against ending the levy
(PARTIAL).** Under the conditions of `levy_worth_more`, from some length
on every household is worth strictly more under the rule in force than
under no levy from the first date, in every pair of equilibria compared,
and no decisive coalition at the first claims prefers ending it. The
guard is the voters themselves, when they are patient enough against the
wear of capital and compare whole economies. It does not cover a rule
that breaks the floor by a little, or a motion late in the tree. -/
theorem patient_guards_lower [Nonempty I] {D : VData I κ J} {lbar u : ℝ} (b : VoteBase D lbar)
    (hℓ : ∀ j, 0 < D.ℓ j) (hu : 0 ≤ u) (k : ℕ) {B θ : ℝ} (hB : PowTop D.prod B θ)
    (hβ : ∀ j, 1 ≤ D.P.β j * ((1 - D.P.δ) ^ θ) ^ (1 - D.σ j)) :
    ∃ m0 M c N, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St : Type w') [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState)
        (f : LevyRule St) (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)]
        [DecidableEq (RHist P T)], N ≤ T → InstitutionalViability x0 →
        x0.budget < 2 * adminCost x0 → (∀ h s, 0 ≤ P h s) → (∀ h, ∑ s, P h s = 1) →
        (∀ n : RHist P T, levyAt e x0 f (nodeList n.1) * u ≤ lbar) →
        (∀ n, row (reachTree P T) (fun n => switchAt e x0 f (nodeList n.1)) n ≤ k) →
        (∃ z a, VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u fun _ => c)
            plain z a ∧
          ∀ n, (∃ i, (reachTree P T).par i = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
        ∀ z a, VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u fun _ => c)
            plain z a →
          (∀ n, (∃ i, (reachTree P T).par i = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) →
          ∀ cl z' a', VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0
              (amend f noLevy []) P D u cl) plain z' a' →
            (∀ n, VoteAt (voteOn (reachTree P T) (fun n => nodeList n.1) e x0
              (amend f noLevy []) P D u cl) z' a' n) →
            (∀ j, worth (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy [])
                P D u cl) z' a' j
              < worth (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u fun _ => c)
                z a j) ∧
            ¬ ∃ G : Finset I, VotingPower.Decisive (D.rule.weights D.x0) D.rule.quota G ∧
              ∀ i ∈ G, worth (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 f P D u
                  fun _ => c) z a i
                < worth (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy [])
                  P D u cl) z' a' i := by
  obtain ⟨m0, M, c, N, h1, h2, h3, h4, h⟩ := levy_worth_more b hℓ hu k hB hβ
  refine ⟨m0, M, c, N, h1, h2, h3, h4, fun St _ e x0 f P T _ _ hT hx0 hs hP0 hP1 hlev hrow => ?_⟩
  obtain ⟨hex, hworth⟩ := h St e x0 f P T hT hx0 hs hP0 hP1 hlev hrow
  refine ⟨hex, fun z a hv hr cl z' a' hv' hch' => ⟨fun j => ?_, ?_⟩⟩
  · exact hworth z a hv hr cl z' a' hv' hch' j
  · exact ending_never_carries b.quota b.x0_nonneg
      (fun j => hworth z a hv hr cl z' a' hv' hch' j)

end Lower

/-! ## Witness -/

/-- **Witness.** The yearly rule keeps both limits. Raising 201 breaks the
largest levy. No levy breaks the repair floor at a state with an empty
budget. -/
theorem guard_witness :
    (raiseRule 150 200 : LevyRule Disturbance) ∈
        Keeps (adminCost canonicalInstitutionalState) 200 ∧
      (fun _ _ => 201 : LevyRule Disturbance) ∉
        Keeps (adminCost canonicalInstitutionalState) 200 ∧
      (noLevy : LevyRule Disturbance) ∉
        Keeps (adminCost canonicalInstitutionalState) 200 := by
  refine ⟨cutBack_keeps.1, ?_, ?_⟩
  · rw [breaks_iff]
    exact Or.inl ⟨[], canonicalInstitutionalState, by norm_num⟩
  · rw [breaks_iff]
    refine Or.inr ⟨[], { canonicalInstitutionalState with budget := 0 }, by decide, ?_⟩
    show (0 : ℕ) < 2 * adminCost canonicalInstitutionalState
    decide

#print axioms CompleteLoopAmendGuard.breaks_iff
#print axioms CompleteLoopAmendGuard.raise_never_carries
#print axioms CompleteLoopAmendGuard.patient_guards_lower
#print axioms CompleteLoopAmendGuard.guard_witness

end CompleteLoopAmendGuard
