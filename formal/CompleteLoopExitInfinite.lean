/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeJoin
import CompleteLoopAmendFloor

/-!
# The right to leave, with no last date

In the economy that `CompleteLoopVoteTreeJoin.complete_no_last_date` gives,
any one household may stop holding claims at any node, under any levy rule
that theorem allows. This file does not prove leaving again: it applies
`CompleteLoopAmendFloor.exit_always` and `exit_consumes`, which are stated
for any node type, to the infinite tree, and supplies their hypotheses from
the chain (`NodeLinks`) of the complete loop: returns are not negative,
net wages are positive, and consumption in the equilibrium is positive.

## Results

- PROVED `exit_no_last_date`: for any levy rule whose levies cost at most
  `lbar` of output and whose closures come at most `k` in a row, there is a
  complete equilibrium with no last date in which every household, at every
  node, has an exit plan (`ExitRight`): it carries no claims out of that
  node or any node after it, the plan keeps the limits whatever gates are
  set inside that subtree afterwards, at the node it consumes all its
  claims bring and its income, after the node it consumes its income, and
  before the node nothing changes. A household with some labour consumes a
  positive amount at every node.
- PROVED `exit_witness`: the same on `risk_witness`, the yearly economy
  with chosen hours, votes by claims, the tight rule and a cut with chance
  `1/4` after every history. Both households have some labour, so each
  consumes a positive amount at every node after leaving at any node.
- NEGATIVE `exit_shut_gate_NEGATIVE`: leaving is not the right to invest.
  At the closed node of `risk_witness` after a first cut, some household
  with claims brought in cannot even keep them: it carries out strictly
  less than it brought in (`shut_gate_NEGATIVE` at that real node).
- NEGATIVE `exit_no_labour_NEGATIVE`: positive consumption after leaving
  needs labour. In `owner_risk_witness` the household that never works,
  after leaving at the first node, consumes exactly nothing at the next
  node: its income there is zero. So "any household consumes a positive
  amount after leaving" is false without some labour, and the headline
  states the positive part only for households with some labour.

## Limits

- One household leaves; the others, the votes, the levy rule and the
  returns and incomes it faces are as in the equilibrium. Nothing is said
  about all households leaving together, or about the equilibrium that
  would form afterwards.
- The gates clause is the one `exit_always` proves: inside the subtree
  below the leaving node the gates may be anything; outside it, a gate
  shut by the new rule was already shut. A rule change that shuts a gate
  outside the subtree where financing was open is not covered.
- After leaving, consumption is income from work alone. It is positive at
  every node exactly when the household has some labour; a household that
  never works consumes nothing after the leaving node.
-/

namespace CompleteLoopExitInfinite

open Finset Filter
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopVoteTreeJoin CompleteLoopAmendFloor
open CompleteLoopTreeRangeInfinite (ich ipar_ich)

universe u

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St}
  {P : List St → St → ℝ} {D : VData I κ J} {u lbar : ℝ} {k : ℕ}

/-- **The right to leave at a node, with no last date.** Household `j` stops
carrying claims from node `m` on (`leaveAt`): the plan keeps the limits,
whatever gates are set inside the subtree afterwards; at `m` it consumes
all its claims bring and its income; after `m` it consumes its income;
before `m` its consumption is unchanged; and with some labour it consumes
a positive amount at every node. -/
structure ExitRight (W : VInf St I κ J) (cT : ℝ) (z : Plan (IHist St))
    (a : I → IHist St → ℝ) (j : I) (m : IHist St) : Prop where
  limits : Limits (W.house cT) j (leaveAt (itree St) (a j) m)
  stops : ∀ n, Below (itree St) m n → leaveAt (itree St) (a j) m n = 0
  at_node : cN (W.house cT) (W.r cT z) (W.y cT z) j (leaveAt (itree St) (a j) m) m
    = W.r cT z m * ain (W.house cT) j (a j) m + W.y cT z j m
  after : ∀ n i, (itree St).par n = some i → Below (itree St) m i →
    cN (W.house cT) (W.r cT z) (W.y cT z) j (leaveAt (itree St) (a j) m) n = W.y cT z j n
  before : ∀ n, ¬ Below (itree St) m n →
    cN (W.house cT) (W.r cT z) (W.y cT z) j (leaveAt (itree St) (a j) m) n
      = cN (W.house cT) (W.r cT z) (W.y cT z) j (a j) n
  consumes_pos : 0 < W.ℓ j → ∀ n,
    0 < cN (W.house cT) (W.r cT z) (W.y cT z) j (leaveAt (itree St) (a j) m) n
  gates : ∀ κ' : IHist St → ℝ,
    (∀ n, ¬ Below (itree St) m n → κ' n = 0 → (W.house cT).κ n = 0) →
    Limits { W.house cT with κ := κ' } j (leaveAt (itree St) (a j) m)

/-- **Leaving in a complete equilibrium (PROVED).** The hypotheses of
`exit_always` and `exit_consumes` are supplied from the chain: capital's
part of output net of its part of the levy is positive, the rent not
invested is not negative and undepreciated capital is positive, so returns
are not negative; net wages are positive, so a household with some labour
has positive income at every node. -/
theorem exit_of_complete [Fintype St] {cT : ℝ} {z : Plan (IHist St)}
    {a : I → IHist St → ℝ} (b : VoteBase D lbar)
    (hc : Complete e x0 f P D u cT z a) (j : I) (m : IHist St) :
    ExitRight (onTree e x0 f P D u) cT z a j m := by
  set W := onTree e x0 f P D u with hW
  set V := voteOn (itree St) ihl e x0 f P D u fun _ => cT with hV
  have hfull : W.full cT = V := onTree_full cT
  have ha : Limits (W.house cT) j (a j) := hc.votes.limits j
  have hdep : (W.house cT).dep ≤ 1 := by
    show D.P.δ ≤ 1
    linarith [b.δ_lt_one]
  have hF : 0 ≤ (W.house cT).F0 j := by
    show 0 ≤ D.x0 j * D.P.K0
    exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
  have hr : ∀ n, 0 ≤ W.r cT z n := by
    intro n
    have hch := (hc.chain n).1
    have hY : 0 < yN V plain z n := b.mreg.Y_pos hch.room hch.owned.1
    have hcapI : 0 ≤ capI V plain z n := by
      unfold capI
      have h1 := mul_pos hch.covers.1 hY
      have h2 : 0 ≤ rnN V plain z n - iN V plain z n :=
        sub_nonneg.mpr hch.capacity.2.1
      have h3 : 0 ≤ (1 - V.P.δ) * kN V plain z n :=
        mul_nonneg (show 0 ≤ 1 - D.P.δ by linarith [b.δ_lt_one]) hch.owned.1.le
      exact add_nonneg (add_nonneg h1.le h2) h3
    show 0 ≤ capI V plain z n / kN V plain z n
    exact div_nonneg hcapI hch.owned.1.le
  have hy : ∀ n, 0 < D.ℓ j → 0 < W.y cT z j n := by
    intro n hj
    have hch := (hc.chain n).1
    show 0 < D.ℓ j * wgN V plain z n
    exact mul_pos hj hch.covers.2
  obtain ⟨hlim, hat, haft, hbef⟩ := exit_always (E := W.house cT) (r := W.r cT z)
    (y := W.y cT z) ha hdep hF m (κ' := (W.house cT).κ) (fun _ _ h => h)
  refine ⟨hlim, fun n hn => ite_eq_left hn, hat, haft, hbef, fun hj n => ?_,
    fun κ' hκ => (exit_always (E := W.house cT) (r := W.r cT z) (y := W.y cT z)
      ha hdep hF m (κ' := κ') hκ).1⟩
  exact exit_consumes (E := W.house cT) (r := W.r cT z) (y := W.y cT z) ha hF hr
    (fun n => hy n hj) (hc.votes.pos j) hdep m n

/-- **The right to leave with no last date, under any allowed levy rule
(PROVED).** Take a levy rule whose levies cost at most `lbar` of output and
whose closures come at most `k` in a row, chances positive at every history
that add up, and households that each have some labour, or never work and
have `β (1 - δ) ^ (1 - σ) < 1`. Then the complete equilibrium with no last
date of `complete_no_last_date` exists, and in it any one household can stop
holding claims at any node: it consumes all its claims bring and its income
there, its income afterwards, and a positive amount at every node if it has
some labour. -/
theorem exit_no_last_date [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      Complete e x0 f P D u cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      ∀ j m, ExitRight (onTree e x0 f P D u) cT z a j m := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hc, h3, h4⟩ :=
    complete_no_last_date b hj hu hx0 hP hP1 hlev hrow
  exact ⟨m0, M, cT, ch, z, a, h1, h2, hc, h3, h4, fun j m => exit_of_complete b hc j m⟩

/-! ## The yearly economy with real risk -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeHours

/-- **Leaving in the yearly economy (PROVED).** In `risk_witness` each
household has some labour, so each may leave at any node and still consume
a positive amount at every node, although a cut may close financing at any
date. -/
theorem exit_witness : ∃ (m0 M cT ch : ℝ) (z : Plan (IHist Bool))
    (a : Fin 2 → IHist Bool → ℝ), 0 < m0 ∧ 0 < cT ∧
    Complete shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000) cT z a ∧
    (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
    (∀ j, 0 < (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule).ℓ j) ∧
    ∀ j m, ExitRight (onTree shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP
      (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a j m ∧
      ∀ n, 0 < cN ((onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
          (1 / 10000)).house cT)
        ((onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
          (1 / 10000)).r cT z)
        ((onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
          (1 / 10000)).y cT z) j (leaveAt (itree Bool) (a j) m) n := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hc, h3, h4, -, -⟩ := CompleteLoopVoteTreeJoin.risk_witness
  have hℓ : ∀ j, 0 < (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule).ℓ j :=
    fun j => div_pos (CompleteLoopHours.eff_pos yearG_base.hreg (by fin_cases j <;> norm_num [yearG]))
      (CompleteLoopHours.Th_pos yearG_base.hreg)
  refine ⟨m0, M, cT, ch, z, a, h1, h2, hc, h3, h4, hℓ, fun j m => ?_⟩
  have hex := exit_of_complete (hours_base yearG_base) hc j m
  exact ⟨hex, hex.consumes_pos (hℓ j)⟩

/-- **NEGATIVE: leaving is not the right to invest (PROVED).** At the closed
node of `risk_witness` after a first cut, some household brings in positive
claims and cannot even keep them: it carries out strictly less than it
brought in. The right to leave does not contain the right to stay whole. -/
theorem exit_shut_gate_NEGATIVE : ∃ (m0 cT : ℝ) (z : Plan (IHist Bool))
    (a : Fin 2 → IHist Bool → ℝ) (j : Fin 2) (n : IHist Bool), 0 < m0 ∧
    Complete shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000) cT z a ∧
    ihl n = [true] ∧
    ((onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
      (1 / 10000)).house cT).κ n = 0 ∧
    0 < ain ((onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
      (1 / 10000)).house cT) j (a j) n ∧
    a j n < ain ((onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
      (1 / 10000)).house cT) j (a j) n := by
  obtain ⟨m0, M, cT, -, z, a, h1, -, hc, h3, -, -, hclosed⟩ := CompleteLoopVoteTreeJoin.risk_witness
  set W := onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
    (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000) with hW
  set root : IHist Bool := ⟨0, Fin.elim0⟩ with hroot
  set n : IHist Bool := ich root true with hn
  have hihl : ihl n = [true] := by
    rw [hn, ihl_ich]; simp [ihl, root]
  have hκ : (W.house cT).κ n = 0 := by
    show switchAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
      (ihl n) = 0
    rw [hihl]
    exact ite_eq_right hclosed
  have hdep : 0 < (W.house cT).dep := yearG_base.δ_pos
  have hpar : (itree Bool).par n = some root := ipar_ich root true
  have hain : ∀ j, ain (W.house cT) j (a j) n = a j root := by
    intro j
    unfold ain
    rw [show (W.house cT).tr.par n = some root from hpar]
  have hsum : 0 < ∑ j, a j root := by
    have hclear := hc.votes.clear root
    have hband := (h3 root).1
    linarith
  obtain ⟨j, hj⟩ : ∃ j, 0 < a j root := by
    by_contra hcon
    push Not at hcon
    exact absurd (Finset.sum_nonpos fun j _ => hcon j) (not_le.mpr hsum)
  exact ⟨m0, cT, z, a, j, n, h1, hc, hihl, hκ, by rw [hain j]; exact hj,
    shut_gate_NEGATIVE (hc.votes.limits j) hκ hdep (by rw [hain j]; exact hj)⟩

open CompleteLoopVoteTreeOwners in
/-- **NEGATIVE: positive consumption after leaving needs labour (PROVED).**
In `owner_risk_witness` the second household never works. After leaving at
the first node it consumes exactly nothing at the next node, because its
income there is zero. -/
theorem exit_no_labour_NEGATIVE : ∃ (m0 cT : ℝ) (z : Plan (IHist Bool))
    (a : Fin 2 → IHist Bool → ℝ), 0 < m0 ∧
    Complete shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000) cT z a ∧
    cN ((onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
        (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
        (1 / 10000)).house cT)
      ((onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
        (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
        (1 / 10000)).r cT z)
      ((onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
        (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
        (1 / 10000)).y cT z) 1
      (leaveAt (itree Bool) (a 1) ⟨0, Fin.elim0⟩) (ich ⟨0, Fin.elim0⟩ true) = 0 := by
  obtain ⟨m0, -, cT, -, z, a, h1, -, hc, -, -, hℓ⟩ := owner_risk_witness
  set W := onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
    (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000) with hW
  have hex := exit_of_complete (hours_base ownG_base) hc 1 ⟨0, Fin.elim0⟩
  have hafter := hex.after (ich ⟨0, Fin.elim0⟩ true) ⟨0, Fin.elim0⟩
    (ipar_ich ⟨0, Fin.elim0⟩ true) (Below.refl)
  refine ⟨m0, cT, z, a, h1, hc, ?_⟩
  rw [hafter]
  show (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule).ℓ 1 *
    wgN (voteOn (itree Bool) ihl shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP
      (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000)
      fun _ => cT) plain z (ich ⟨0, Fin.elim0⟩ true) = 0
  rw [hℓ, zero_mul]

end Witness

end CompleteLoopExitInfinite

#print axioms CompleteLoopExitInfinite.exit_of_complete
#print axioms CompleteLoopExitInfinite.exit_no_last_date
#print axioms CompleteLoopExitInfinite.exit_witness
#print axioms CompleteLoopExitInfinite.exit_shut_gate_NEGATIVE
#print axioms CompleteLoopExitInfinite.exit_no_labour_NEGATIVE
