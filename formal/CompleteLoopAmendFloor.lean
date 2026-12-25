/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopAmend
import CompleteLoopVoteTreeBounds

/-!
# What no allowed change of the levy rule can take away

People may change the levy rule. Two things stay out of reach of every change
that keeps the two limits of `CompleteLoopAmend.Keeps`: a floor under each
household's income and consumption, and the right to take one's claims out.

## PROVED

- `floor_under_any_rule`: one set of numbers from the primitives serves every
  procedure of amendment, every law of shocks and every length. In every
  equilibrium in the band each household earns at least `yLow j` from work at
  every node, and consumes at least `cLow`, which is above zero.
- `exit_always`: at any node, with financing open or shut, a household may stop
  carrying claims. It consumes all that they bring there and lives from its
  income afterwards. This keeps the limits whatever gates a rule sets later.
- `exit_consumes`: a household that leaves still consumes at every node.

## NEGATIVE

- `floor_NEGATIVE`: drop the largest levy. A levy as large as labour's share,
  put on labour, leaves nobody any income from work.
- `shut_gate_NEGATIVE`: the right to leave is not a right to stay whole. Behind
  a shut gate a household cannot even keep the claims it brought in.

## Limits

- The floor of income does not depend on the date. The floor of consumption does:
  it falls with the chance of a node and with its date.
- The floor counts income from work, so it needs some labour in every household.
- `exit_always` takes returns and incomes as given. It is about one household
  that leaves, not about all of them leaving together.
- The two limits themselves are assumed to be out of reach of the procedure.
  Who guards them is **OPEN**.
- The tree is finite, and shocks to the running costs of the institution are left
  out.
-/

namespace CompleteLoopAmendFloor

universe w'

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange
  CompleteLoopVoteTreeBounds CompleteLoopAmend CrraGeneralSigma

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## A floor under every procedure -/

/-- **One floor of income under every allowed procedure (PROVED).** Take any way of
changing the levy rule, node by node and as often as one likes, that only
adopts rules within the two limits. One set of numbers, fixed by the
primitives alone, serves all of them, all chances and all lengths. An
equilibrium exists, and in every equilibrium in the band each household earns
at least `yLow j` from its work at every node, and it consumes at least
`cLow`, which is above zero. No sequence of motions can go below. -/
theorem floor_under_any_rule [Nonempty I] {D : VData I κ J} {lbar u : ℝ} (b : VoteBase D lbar)
    (hℓ : ∀ j, 0 < D.ℓ j) (hu : 0 ≤ u) :
    ∃ m0 M c cT ch, 0 < m0 ∧ 0 < c ∧ (∀ j, 0 < yLow D lbar m0 c j) ∧
      ∀ (St : Type w') [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState) (hi : ℕ)
        (A : Procedure St) (f0 : LevyRule St) (P : List St → St → ℝ) (T : ℕ)
        [Fintype (RHist P T)] [DecidableEq (RHist P T)], InstitutionalViability x0 →
        (∀ h s, Reach P (s :: h) → e s ≠ Disturbance.costSurge) → (∀ h s, 0 ≤ P h s) →
        (∀ h, ∑ s, P h s = 1) → (hi : ℝ) * u ≤ lbar → f0 ∈ Keeps (adminCost x0) hi →
        (∀ h x, ∀ g ∈ Keeps (adminCost x0) hi, A h x g ∈ Keeps (adminCost x0) hi) →
        (∃ z a, VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amended e x0 A f0) P D
            u fun _ => cT) plain z a ∧
          ∀ n, (∃ k, (reachTree P T).par k = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
        ∀ z a, VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amended e x0 A f0) P D
            u fun _ => cT) plain z a →
          (∀ n, (∃ k, (reachTree P T).par k = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) →
          ∀ n, NodeBounds (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amended e x0 A f0)
              P D u fun _ => cT) lbar m0 M c ch z a n ∧
            ∀ j, 0 < cLow (D.σ j) (D.P.β j) (yLow D lbar m0 c j) ((reachTree P T).rank n)
              (histProb P (nodeList n.1)) := by
  obtain ⟨m0, M, c, cT, ch, h1, -, -, h4, -, h6, h⟩ := votes_consumption_floor.{w'} b 1
  refine ⟨m0, M, c, cT, ch, h1, h4, fun j => h6 j (hℓ j), fun St _ e x0 hi A f0 P T _ _ hx0 hs hP0 hP1 hl h0 hA => ?_⟩
  have hw := reach_weights (T := T) hP0 hP1 (E := houses (full D) D.x0 (reachTree P T)
    (fun _ => 1) fun n => nodeProb P n.1) rfl b.reg.β_pos fun j n => rfl
  obtain ⟨-, ⟨z, a, e1, -, e3⟩, e4⟩ := h _ (voteOn (reachTree P T) (fun n => nodeList n.1) e x0
    (amended e x0 A f0) P D u fun _ => cT) rfl rfl
    { lam_nonneg := fun n => mul_nonneg (Nat.cast_nonneg _) hu
      lam_le := fun n => by
        have h5 := (law_mem (e := e) (x0 := x0) h0 hA (nodeList n.1) (nodeList n.1)
          (stateAt e x0 (amended e x0 A f0) (nodeList n.1))).1
        refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hu).trans hl
        rw [amended_levy]; exact h5
      open_or := fun n => by
        show switchAt e x0 _ _ = 0 ∨ switchAt e x0 _ _ = 1
        unfold switchAt; split_ifs <;> simp
      rows := amended_row hx0 hs h0 hA
      pr_pos := hw.p_pos
      pr_sum := hw.p_children } reach_root
  exact ⟨⟨z, a, e1, e3⟩, fun z a hv hr n => ⟨e4 z a hv hr n, fun j =>
    cLow_pos (b.reg.β_pos j) (b.β_lt_one j) (h6 j (hℓ j)) ((histProb_pos_iff hP0 _).2 n.2) _⟩⟩

/-- **NEGATIVE: without the limit on the size of the levy there is no floor.** A
levy as large as labour's share of output, put on labour, leaves nobody any
income from work. -/
theorem floor_NEGATIVE {Nd : Type*} {V : VTree Nd I κ J} {z : Plan Nd} {n : Nd}
    (hℓ : ∀ j, 0 ≤ V.lab j n) (hY : 0 ≤ yN V plain z n) (hτ : z n 2 = 0) (hl : V.prod.ω ≤ V.lam n)
    (j : I) : (nums V plain z).2 j n ≤ 0 := by
  show V.lab j n * ((V.prod.ω - (1 - z n 2) * V.lam n) * yN V plain z n) ≤ 0
  rw [hτ]
  exact mul_nonpos_of_nonneg_of_nonpos (hℓ j)
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hY)

/-! ## The right to leave -/

section Exit

variable {Nd : Type*} {E : TreeEcon Nd I} {r : Nd → ℝ} {y : I → Nd → ℝ} {j : I} {a : Nd → ℝ}

open Classical in
/-- The plan `a` up to node `m`, and no claims carried out from `m` on. -/
noncomputable def leaveAt (tr : CompleteLoopTree.Tree Nd) (a : Nd → ℝ) (m : Nd) : Nd → ℝ :=
  fun k => if Below tr m k then 0 else a k

omit [Fintype I] [DecidableEq I] in
/-- **Anyone may take out all their claims, at any node, under any rule (PROVED).**
Take a plan that keeps the limits, and any node, with financing open or shut.
The household stops carrying claims from there on. That plan keeps the limits,
whatever gates a rule sets from that node on. At the node it consumes all its
claims bring and its income, and afterwards it lives from its income. So
no allowed amendment can lock a household in. -/
theorem exit_always (ha : Limits E j a) (hdep : E.dep ≤ 1) (hF : 0 ≤ E.F0 j) (m : Nd) {κ' : Nd → ℝ}
    (hκ : ∀ k, ¬ Below E.tr m k → κ' k = 0 → E.κ k = 0) :
    Limits { E with κ := κ' } j (leaveAt E.tr a m) ∧
      cN E r y j (leaveAt E.tr a m) m = r m * ain E j a m + y j m ∧
      (∀ k i, E.tr.par k = some i → Below E.tr m i → cN E r y j (leaveAt E.tr a m) k = y j k) ∧
      ∀ k, ¬ Below E.tr m k → cN E r y j (leaveAt E.tr a m) k = cN E r y j a k := by
  classical
  have hin : ∀ k i, E.tr.par k = some i → Below E.tr m i → ain E j (leaveAt E.tr a m) k = 0 :=
    fun k i hp hb => by unfold ain; rw [hp]; exact ite_eq_left hb
  have hout : ∀ k, (∀ i, E.tr.par k = some i → ¬ Below E.tr m i) →
      ain E j (leaveAt E.tr a m) k = ain E j a k := fun k hk => by
    unfold ain
    rcases hp : E.tr.par k with _ | i
    · rfl
    · exact ite_eq_right (hk i hp)
  have hpar : ∀ i, E.tr.par m = some i → ¬ Below E.tr m i := fun i hi hb => by
    have h1 : ∀ k, Below E.tr m k → E.tr.rank m ≤ E.tr.rank k := fun k hk => by
      induction hk with
      | refl => exact le_rfl
      | step _ hp ih => have := E.tr.rank_par _ _ hp; omega
    have := h1 i hb
    have := E.tr.rank_par m i hi
    omega
  have hout' : ∀ k, ¬ Below E.tr m k → ain E j (leaveAt E.tr a m) k = ain E j a k := fun k hk =>
    hout k fun i hp hb => hk (hb.step hp)
  have hnn : ∀ k, 0 ≤ ain E j (leaveAt E.tr a m) k := fun k => by
    unfold ain
    rcases E.tr.par k with _ | i
    · exact hF
    · show 0 ≤ leaveAt E.tr a m i
      unfold leaveAt; split_ifs
      · exact le_rfl
      · exact (ha i).1
  refine ⟨fun k => ?_, ?_, fun k i hp hb => ?_, fun k hk => ?_⟩
  · show 0 ≤ leaveAt E.tr a m k ∧ (κ' k = 0 →
      leaveAt E.tr a m k ≤ (1 - E.dep) * ain E j (leaveAt E.tr a m) k)
    by_cases hk : Below E.tr m k
    · rw [show leaveAt E.tr a m k = 0 from ite_eq_left hk]
      exact ⟨le_rfl, fun _ => mul_nonneg (by linarith) (hnn k)⟩
    · rw [show leaveAt E.tr a m k = a k from ite_eq_right hk, hout' k hk]
      exact ⟨(ha k).1, fun h0 => (ha k).2 (hκ k hk h0)⟩
  · unfold cN
    rw [hout m hpar, show leaveAt E.tr a m m = 0 from ite_eq_left .refl, sub_zero]
  · unfold cN
    rw [hin k i hp hb, show leaveAt E.tr a m k = 0 from ite_eq_left (hb.step hp)]; ring
  · unfold cN
    rw [hout' k hk, show leaveAt E.tr a m k = a k from ite_eq_right hk]

omit [Fintype I] [DecidableEq I] in
/-- **Leaving never ruins a household (PROVED).** With returns that are not
negative and some income at every node, a household that leaves still consumes
something at every node. -/
theorem exit_consumes (ha : Limits E j a) (hF : 0 ≤ E.F0 j) (hr : ∀ n, 0 ≤ r n)
    (hy : ∀ n, 0 < y j n) (hc : ∀ n, 0 < cN E r y j a n) (hdep : E.dep ≤ 1) (m k : Nd) :
    0 < cN E r y j (leaveAt E.tr a m) k := by
  obtain ⟨-, h2, h3, h4⟩ := exit_always (r := r) (y := y) ha hdep hF m (κ' := E.κ) fun _ _ h => h
  by_cases hk : Below E.tr m k
  · cases hk with
    | refl =>
      rw [h2]
      refine add_pos_of_nonneg_of_pos (mul_nonneg (hr m) ?_) (hy m)
      unfold ain
      rcases E.tr.par m with _ | i
      · exact hF
      · exact (ha i).1
    | step hb hp => rw [h3 _ _ hp hb]; exact hy _
  · rw [h4 k hk]; exact hc k

omit [Fintype I] [DecidableEq I] in
/-- **NEGATIVE: leaving is possible, staying whole is not.** Shut the gate and a
household cannot add to its claims, nor even keep them: it carries out at
most what wear leaves. The right to leave does not contain the right to
invest. -/
theorem shut_gate_NEGATIVE (ha : Limits E j a) {n : Nd} (h0 : E.κ n = 0) (hd : 0 < E.dep)
    (hx : 0 < ain E j a n) : a n < ain E j a n := by
  have := (ha n).2 h0
  nlinarith

end Exit

end CompleteLoopAmendFloor

#print axioms CompleteLoopAmendFloor.floor_under_any_rule
#print axioms CompleteLoopAmendFloor.floor_NEGATIVE
#print axioms CompleteLoopAmendFloor.exit_always
#print axioms CompleteLoopAmendFloor.exit_consumes
#print axioms CompleteLoopAmendFloor.shut_gate_NEGATIVE
