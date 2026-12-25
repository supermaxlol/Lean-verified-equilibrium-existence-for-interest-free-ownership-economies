/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CompleteLoopRulePath

/-!
# Several changes of the rules, all taking effect at one later date

Reconciliation against main `49bf9c62`. Exact reuse, applied in proofs:
`CompleteLoopRulePath.plan_stands` already lets people choose once,
before the first date, among finitely many plans, with some plan beaten
by no other when the first quota is at least `1 - 1 / p`;
`one_change_stands` is the case of two plans at quota one half, and
`dated` is one change taking effect from a named date. What is not
stated there is the case asked for here: several alternative changes,
every one of them taking effect at the same later date, the terms in
force before that date being the same under every option.

This module is only that remainder: each option is `dated T m0 (m q)`,
so before date `T` every option is the standing terms `m0` and from
date `T` on it is that option's terms `m q`, and `plan_stands` is
applied to exactly those plans.

**Status: PARTIAL.** The vote is held once, before the first date, and
the promise is kept; nobody can reopen it at date `T`. That people
would still want the chosen change when date `T` comes is not claimed
and remains OPEN, as in `CompleteLoopRulePath`. The quota needed grows
with the number of options, and the NEGATIVE below shows one half does
not suffice for three options when worths are given numbers; whether
the core itself brings such worths is OPEN. The levy rule and the
shocks are the same under every option, and an outcome is picked for
each option.
-/

namespace SeveralChangesOneLaterDate

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  CompleteLoopProduction CompleteLoopRationed CompleteLoopTree
  CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairInfinite
  CompleteLoopRepairTree CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CompleteLoopVoteTreeBounds
  CompleteLoopNodeRange
open CompleteLoopConstitution (BeatsBy)
open CompleteLoopRulePath
open CoreByPlace
open VotingRulesOnMenu (VotingRule)

noncomputable section

universe u

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] {e : St → Disturbance} {x0 : InstitutionalState}
  {f : LevyRule St} {P : List St → St → ℝ} {D : VData I κ J} {u lbar : ℝ}
  {k : ℕ} {lq : ℝ} {lab : I → IHist St → ℝ}

/-- Before the later date, every option is the standing terms. -/
theorem dated_before {M : Type*} {T : ℕ} {m0 m1 : M} {n : IHist St}
    (hn : n.1 < T) : dated T m0 m1 n = m0 := by
  unfold dated
  rw [if_pos hn]

/-- From the later date on, an option is its own new terms. -/
theorem dated_from {M : Type*} {T : ℕ} {m0 m1 : M} {n : IHist St}
    (hn : T ≤ n.1) : dated T m0 m1 n = m1 := by
  unfold dated
  rw [if_neg (by omega)]

/-- **Several changes at one later date (PROVED).** There are finitely
many options `q`. Under every option the standing terms `m0` are in
force before date `T` and that option's terms `m q` from date `T` on,
after every history. People choose once, before the first date, with a
first quota of at least `1 - 1 / p` for `p` options. Every option has
an outcome, the complete loop with no last date; and for any outcomes
picked, every worth is a finite number and some option is beaten by no
other. Exact reuse of `CompleteLoopRulePath.plan_stands` applied to
the dated plans. -/
theorem several_changes_stand [DecidableEq St] [Nonempty St] [Nonempty I]
    {Q M : Type*} [Fintype Q] [Nonempty Q] {g : M → Terms I}
    {lo hi : IHist St → ℝ} {rl : IHist St → VotingRule I}
    (b : VoteBase D lbar)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.P.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k)
    (hg : ∀ m, (g m).Fits D)
    (hN : NodeData D.ℓ D.tlo D.thi D.rule (itree St)
      (fun n => switchAt e x0 f (ihl n)) lq lab lo hi rl)
    (T : ℕ) (m0 : M) (m : Q → M) {R : VotingRule I}
    (hR : 1 - 1 / (Fintype.card Q : ℝ) ≤ R.quota) :
    (∀ q n, n.1 < T → dated T m0 (m q) n = m0) ∧
    (∀ q n, T ≤ n.1 → dated T m0 (m q) n = m q) ∧
    (∀ q, ∃ c z a, Outcome e x0 f P u
      (under e x0 f P D u hg hN (dated T m0 (m q))) c z a) ∧
    ∀ (c : Q → ℝ) (z : Q → Plan (IHist St))
      (a : Q → I → IHist St → ℝ),
      (∀ q, Outcome e x0 f P u
        (under e x0 f P D u hg hN (dated T m0 (m q))) (c q) (z q) (a q)) →
      ∃ v : Q → I → ℝ,
        (∀ q, IsWorth (under e x0 f P D u hg hN (dated T m0 (m q)))
          (c q) (z q) (a q) (v q)) ∧
        ∃ q, ∀ q', ¬ BeatsBy R D.x0 v q' q := by
  obtain ⟨hout, hstand⟩ := plan_stands b hj hu hx0 hP hP1 hlev hrow hg hN
    (fun q => dated T m0 (m q)) hR
  exact ⟨fun q n hn => dated_before hn, fun q n hn => dated_from hn,
    hout, hstand⟩

/-! ## Witness at yearly numbers: three changes from date 10 -/

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CoreSectors
  CompleteLoopOutcomes CompleteLoopRepairLedger

/-- Three sets of terms: votes by claims with the whole split on the
ballot, votes by heads, and votes by claims with the ballot narrowed
to `[1/4, 3/4]`. -/
noncomputable def threeTerms : Fin 3 → Terms (Fin 2) :=
  ![twoTerms false, twoTerms true,
    ⟨VotingRulesOnMenu.majorityRule, 1 / 4, 3 / 4⟩]

theorem threeTerms_fits (q : Fin 3) : (threeTerms q).Fits ownD := by
  fin_cases q
  · exact twoTerms_fits false
  · exact twoTerms_fits true
  · refine ⟨?_, by norm_num, ?_, ?_, fun j => continuous_apply j⟩
    · show ownD.tlo ≤ 1 / 4
      norm_num [ownD, yearD]
    · show (3 : ℝ) / 4 ≤ ownD.thi
      norm_num [ownD, yearD]
    · show (1 : ℝ) / 2 ≤ VotingRulesOnMenu.majorityRule.quota
      norm_num [VotingRulesOnMenu.majorityRule]

/-- **Witness (PROVED).** Yearly numbers, and a cut with chance `1/4`
after every history. Three options, all taking effect at date 10:
keep votes by claims, change to votes by heads, or narrow the ballot
to `[1/4, 3/4]`. Before date 10 every option is votes by claims. The
first vote is by claims at quota `2/3`. Every option has an outcome,
and whichever outcomes are picked, some option is beaten by no other. -/
theorem three_changes_witness :
    (∀ q : Fin 3, ∀ n : IHist Bool, n.1 < 10 →
      dated 10 (0 : Fin 3) q n = 0) ∧
    (∀ q, ∃ c z a, Outcome shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP (1 / 10000)
      (under shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000)
        threeTerms_fits
        (nodeData_same ownD.ℓ ownD.tlo ownD.thi ownD.rule (itree Bool)
          fun n => switchAt shock canonicalInstitutionalState
            (tightRule canonicalInstitutionalState) (ihl n))
        (dated 10 (0 : Fin 3) q)) c z a) ∧
    ∀ (c : Fin 3 → ℝ) (z : Fin 3 → Plan (IHist Bool))
      (a : Fin 3 → Fin 2 → IHist Bool → ℝ),
      (∀ q, Outcome shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP (1 / 10000)
        (under shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000)
          threeTerms_fits
          (nodeData_same ownD.ℓ ownD.tlo ownD.thi ownD.rule (itree Bool)
            fun n => switchAt shock canonicalInstitutionalState
              (tightRule canonicalInstitutionalState) (ihl n))
          (dated 10 (0 : Fin 3) q)) (c q) (z q) (a q)) →
      ∃ v : Fin 3 → Fin 2 → ℝ,
        (∀ q, IsWorth
          (under shock canonicalInstitutionalState
            (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000)
            threeTerms_fits
            (nodeData_same ownD.ℓ ownD.tlo ownD.thi ownD.rule (itree Bool)
              fun n => switchAt shock canonicalInstitutionalState
                (tightRule canonicalInstitutionalState) (ihl n))
            (dated 10 (0 : Fin 3) q)) (c q) (z q) (a q) (v q)) ∧
        ∃ q, ∀ q', ¬ BeatsBy (VotingRulesOnMenu.supermajorityRule (2 / 3))
          ownD.x0 v q' q := by
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s :=
    fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨hbefore, -, hout, hstand⟩ := several_changes_stand
    (St := Bool) (e := shock) (x0 := canonicalInstitutionalState)
    (P := cutP) (u := 1 / 10000)
    (f := tightRule canonicalInstitutionalState) (k := 1) (D := ownD)
    (g := threeTerms) ownD_base
    (fun j => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num)
    hv hP (fun _ => by norm_num [cutP])
    (fun n => by
      have h1 : levyAt shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) (ihl n) ≤ 200 := by
        show (if _ then 2 * 100 else 100) ≤ 200
        split_ifs <;> norm_num
      have h2 : (levyAt shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) (ihl n) : ℝ) ≤ 200 := by
        exact_mod_cast h1
      linarith)
    (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc) threeTerms_fits
    (nodeData_same ownD.ℓ ownD.tlo ownD.thi ownD.rule (itree Bool) _)
    10 0 id
    (R := VotingRulesOnMenu.supermajorityRule (2 / 3))
    (by norm_num [VotingRulesOnMenu.supermajorityRule])
  refine ⟨fun q n hn => hbefore q n hn, hout, hstand⟩

/-- **NEGATIVE (PROVED).** One half is not enough for three options:
at quota `1/2`, below `1 - 1/3`, there are given worths for three
options and three voters with one vote each under which every option
is beaten by another. Exact reuse of
`CompleteLoopConstitution.small_quota_NEGATIVE`. The worths are given
numbers; whether the core itself brings such worths is OPEN. -/
theorem half_quota_three_NEGATIVE :
    ∃ v : Fin (1 + 2) → Fin (1 + 2) → ℝ, ∀ k,
      BeatsBy (VotingRulesOnMenu.supermajorityRule (1 / 2))
        (fun _ => 1 / ((1 : ℝ) + 2)) v (k + 1) k :=
  CompleteLoopConstitution.small_quota_NEGATIVE 1 (by norm_num)

end

end SeveralChangesOneLaterDate

#print axioms SeveralChangesOneLaterDate.several_changes_stand
#print axioms SeveralChangesOneLaterDate.three_changes_witness
#print axioms SeveralChangesOneLaterDate.half_quota_three_NEGATIVE
