/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopSurprise

/-!
# Planning again after a shock nobody forecast

**Status: PROVED.**

`CompleteLoopSurprise` says when the institution survives a bill that is on
nobody's list. The households gave it no chance, so their plans say nothing
about it. Here they plan again, from the capital, the compute capacity, the
claims and the stock that are there. The question is whether the floors under
capital and capacity fall each time. They do not.

## Results

- `after_surprise` (**PROVED**): a surprise that fits in the reserve, together with
  that date's planned bill, leaves people at a start inside the same band. The
  date settles with the surprise as its own use, paid in full.
- `replan` (**PROVED**): one floor and one top for capital and for capacity are
  chosen once, from technology, patience and the bound on the levy. After any
  number of surprises that fit, people are inside that band, and from there an
  equilibrium with votes exists on every finite tree of shocks, new ones
  included, with every use of output named.

The range behind this is `CompleteLoopVoteTreeRange.votes_from_every_start`. A
start may be as low as the floor when financing is open there. Capital after
the next open date is back above the higher level, so a low start is not passed
on.

## Witness and NEGATIVE

- `replan_witness`: yearly numbers, any number of surprises that each double a
  date's cost of administration.
- `too_big_NEGATIVE`: a surprise of one unit more than the reserve leaves no
  start to plan from.

## Remaining gaps

- **The size of a surprise is assumed**: with that date's planned bill it is at most
  the reserve `R`, and it does not fall on the date of a cut. A larger one closes
  financing. Nothing here is safe against anything at all.
- **A surprise is a bill.** It does not destroy capital, claims or compute, and it
  does not change technology, patience or the reserve.
- **Nobody is said to have done well against it.** The plans before it were best only
  for the shocks on the list.
- **Each tree is finite.** People plan again before its last date.
- The other limits are those of `CompleteLoopRepairReserve`.
-/

namespace CompleteLoopReplan

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairSurge CompleteLoopRepairReserve CompleteLoopSurprise
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode CrraGeneralSigma

universe w'

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **Where people stand when they plan**: capital, compute capacity, each
household's share of the claims, and the institution with its stock. -/
structure Start (I : Type*) where
  K : ℝ
  C : ℝ
  x : I → ℝ
  inst : InstitutionalState

/-- **A start inside the band**, with one administration `A` and a reserve `R`. -/
structure InBand (D : VData I κ J) (m0 M c ch : ℝ) (A R : ℕ) (s : Start I) : Prop where
  K_mem : m0 ≤ s.K ∧ s.K ≤ M
  C_mem : c ≤ s.C ∧ s.C ≤ ch
  shares : Shares D s.x
  viable : InstitutionalViability s.inst
  cost : adminCost s.inst = A
  stock : s.inst.budget ≤ A + R

/-- The economy's data from a start. -/
noncomputable abbrev dataAt (D : VData I κ J) (s : Start I) : VData I κ J := startV D s.K s.C s.x

/-- **What people do from a start**: a vote equilibrium on the tree of shocks they
have in mind, with every account, that stays in the band. -/
structure Held (D : VData I κ J) (m0 M c ch u : ℝ) (R : ℕ) (s0 : Start I) {St : Type*}
    (e : St → Disturbance) (g : St → ℕ) (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)]
    (z : Plan (RHist P T)) (a : I → RHist P T → ℝ) : Prop where
  votes : ReserveVotes e g s0.inst P T R (dataAt D s0) u c z a
  capital : ∀ n, (∃ k, (reachTree P T).par k = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M
  capacity : ∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch

/-- **Where a surprise leaves people.** It comes on the date after `m`, on top of
the planned shock `s`. Capital, capacity and claims are those carried out of
`m`, and the institution is what is left after both bills. -/
noncomputable def after {St : Type*} (e : St → Disturbance) (g : St → ℕ) (R : ℕ) (s0 : Start I)
    {P : List St → St → ℝ} {T : ℕ} (z : Plan (RHist P T)) (a : I → RHist P T → ℝ) (m : RHist P T)
    (s : St) (v : ℕ) : Start I where
  K := z m 0
  C := z m 1
  x := fun j => a j m / z m 0
  inst := surprised e g s0.inst (refill R) (nodeList m.1) s v

/-- **A surprise that fits**: shock `s` may follow `m`, it is not a cut, and its
bill and the surprise are together at most the reserve. -/
structure Fits {St : Type*} (e : St → Disturbance) (g : St → ℕ) (P : List St → St → ℝ) (T R : ℕ)
    (m : RHist P T) (s : St) (v : ℕ) : Prop where
  next : (nodeList m.1).length < T ∧ 0 < P (nodeList m.1) s
  no_cut : e s ≠ Disturbance.budgetCut
  size : g s + v ≤ R

/-- **Settlement on the date of the surprise**, at the prices of `m`. The uses are
those planned, and the surprise by its own name. The stock that is carried on is
the one people start from again. -/
def SurpriseSplit {Nd St : Type*} (hl : Nd → List St) (e : St → Disturbance) (g : St → ℕ)
    (x0 : InstitutionalState) (R : ℕ) (u : ℝ) (V : VTree Nd I κ J) (z : Plan Nd)
    (a : I → Nd → ℝ) (m : Nd) (s : St) (v : ℕ) : Prop :=
  ∑ j, eats V z a j m + z m 0 + iN V plain z m
      + V.prod.uc * min (V.prod.D (kN V plain z m)) (cap V z m)
      + g s * (u * yN V plain z m) + v * (u * yN V plain z m)
      + paidAdmin (afterBill (billAt e g x0 (refill R) (hl m)) (billLevy e g x0 (refill R) (hl m))
          (g s + v)) (billLevy e g x0 (refill R) (hl m) - (g s + v)) (e s) * (u * yN V plain z m)
      + (surprised e g x0 (refill R) (hl m) s v).budget * (u * yN V plain z m)
    = yN V plain z m + (1 - V.P.δ) * kN V plain z m
      + (billAt e g x0 (refill R) (hl m)).budget * (u * yN V plain z m)

section Step

variable {D : VData I κ J} {m0 M c ch u lbar : ℝ} {A R : ℕ} {s0 : Start I} {St : Type*}
  {e : St → Disturbance} {g : St → ℕ} {P : List St → St → ℝ} {T : ℕ} [Fintype (RHist P T)]
  {z : Plan (RHist P T)} {a : I → RHist P T → ℝ} {m : RHist P T} {s : St} {v : ℕ}

/-- **A surprise that fits leaves people inside the same band (PROVED)**, able to
start again, and the date settles with the surprise named. -/
theorem after_surprise (hA : 0 < A) (hm0 : 0 < m0) (h0 : InBand D m0 M c ch A R s0)
    (hS : Passing e g R) (h : Held D m0 M c ch u R s0 e g P T z a) (hv : Fits e g P T R m s v) :
    InBand D m0 M c ch A R (after e g R s0 z a m s v) ∧
      SurpriseSplit (fun n : RHist P T => nodeList n.1) e g s0.inst R u
        (reserveV e g s0.inst P T R (dataAt D s0) u c) z a m s v := by
  obtain ⟨n, hn⟩ := node_exists (P := P) (T := T) (s :: nodeList m.1) ⟨hv.next.2, m.2⟩ hv.next.1
  have hp : (reachTree P T).par n = some m := par_of_cons hn
  have hK := h.capital m ⟨n, hp⟩
  have hK0 := hm0.trans_le hK.1
  have hb : s0.inst.budget ≤ adminCost s0.inst + R := by rw [h0.cost]; exact h0.stock
  have ha : 0 < adminCost s0.inst := by rw [h0.cost]; exact hA
  have hat := h.votes.chain m
  obtain ⟨r1, r2, r3⟩ := surprise_restart (g := g) h0.viable ha hb hS.no_lasting (nodeList m.1)
    hv.no_cut hv.size
  refine ⟨⟨hK, h.capacity m, ⟨fun j => div_nonneg (hat.1.saving j).1 hK0.le, ?_, fun j => ?_⟩, r1,
    r2.trans h0.cost, ?_⟩, ?_⟩
  · show ∑ j, a j m / z m 0 = 1
    rw [← sum_div, ← hat.1.carried, div_self hK0.ne']
  · -- a household without labour must bring claims into the next date
    rcases (h0.shares.able j) with hl | -
    · exact .inl hl
    by_cases hl : 0 < D.ℓ j
    · exact .inl hl
    refine .inr (div_pos (lt_of_le_of_ne (hat.1.saving j).1 fun h3 => ?_) hK0)
    have h4 := ((h.votes.chain n).1.saving j)
    have h5 : ain (frame (reserveV e g s0.inst P T R (dataAt D s0) u c)
        fun j => crraUtility ((dataAt D s0).σ j)) j (a j) n = a j m := by
      unfold ain
      have h7 : (frame (reserveV e g s0.inst P T R (dataAt D s0) u c)
        fun j => crraUtility ((dataAt D s0).σ j)).tr.par n = some m := hp
      rw [h7]
    have h6 : cons (reserveV e g s0.inst P T R (dataAt D s0) u c) z a j n
        = (nums (reserveV e g s0.inst P T R (dataAt D s0) u c) plain z).1 n * a j m
          + D.ℓ j * wgN (reserveV e g s0.inst P T R (dataAt D s0) u c) plain z n - a j n := by
      rw [← h5]; rfl
    have h7 := (h.votes.chain n).1.covers.2
    rw [h6, ← h3, mul_zero, zero_add] at h4
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hl)) h7.le]
  · show (surprised _ _ _ _ _ _ _).budget ≤ _
    rw [r2, h0.cost] at r3; exact r3
  · have h1 := (hat.1).goods
    have h2 : (reserveV e g s0.inst P T R (dataAt D s0) u c).lam m
        = billLevy e g s0.inst (refill R) (nodeList m.1) * u := by
      show (billLevy e g s0.inst (lastFree T (refill R)) (nodeList m.1) : ℝ) * u = _
      rw [billLevy_lastFree hv.next.1]
    have h3 := (reserve_ceiling (g := g) h0.viable hb hS.no_lasting (nodeList m.1)).1
    have h4 : billLevy e g s0.inst (refill R) (nodeList m.1) = 2 * adminCost s0.inst + R
        - (billAt e g s0.inst (refill R) (nodeList m.1)).budget := by
      unfold billLevy; show 2 * adminCost _ + R - _ = _; rw [bill_cost hS.no_lasting]
    have h5 := surprise_ledger (x0 := s0.inst) (refill R) (nodeList m.1) s (v := v)
      (g := g) (e := e) (by have := hv.size; omega)
    rw [cutLoss_eq, ite_eq_right hv.no_cut, add_zero] at h5
    have h6 : ((billAt e g s0.inst (refill R) (nodeList m.1)).budget : ℝ)
        + billLevy e g s0.inst (refill R) (nodeList m.1)
        = g s + v + paidAdmin (afterBill (billAt e g s0.inst (refill R) (nodeList m.1))
            (billLevy e g s0.inst (refill R) (nodeList m.1)) (g s + v))
            (billLevy e g s0.inst (refill R) (nodeList m.1) - (g s + v)) (e s)
          + (surprised e g s0.inst (refill R) (nodeList m.1) s v).budget := by exact_mod_cast h5
    rw [h2, mul_assoc] at h1
    unfold SurpriseSplit
    linear_combination h1
      - (u * yN (reserveV e g s0.inst P T R (dataAt D s0) u c) plain z m) * h6

end Step

/-- **Where people can be after `N` surprises.** Between two of them they hold some
equilibrium on some tree of shocks, which may be new each time. -/
inductive Reached (D : VData I κ J) (m0 M c ch u : ℝ) (R : ℕ) (s0 : Start I) :
    ℕ → Start I → Prop
  | start : Reached D m0 M c ch u R s0 0 s0
  | surprise {N : ℕ} {s1 : Start I} (h : Reached D m0 M c ch u R s0 N s1) {St : Type w'}
      {e : St → Disturbance} {g : St → ℕ} {P : List St → St → ℝ} {T : ℕ} [Fintype (RHist P T)]
      {z : Plan (RHist P T)} {a : I → RHist P T → ℝ} {m : RHist P T} {s : St} {v : ℕ}
      (hS : Passing e g R) (hz : Held D m0 M c ch u R s1 e g P T z a) (hv : Fits e g P T R m s v) :
      Reached D m0 M c ch u R s0 (N + 1) (after e g R s1 z a m s v)

/-- **People can plan again after any number of surprises (PROVED).** Take the
conditions of `VoteBase`, one administration `A`, a reserve `R`, and a levy of two
administrations and `R` within `lbar` of output. One floor `m0` and one top `M`
for capital and one floor `c` and one top `ch` for capacity are chosen once. Start
anywhere inside them. After any number of surprises, each within the reserve
together with that date's planned bill, people are inside the same band. From
there an equilibrium with votes exists on every finite tree of shocks, new ones
included, with every use of output named. The band does not get worse. -/
theorem replan [Nonempty I] {D : VData I κ J} {lbar u : ℝ} (b : VoteBase D lbar) (hu : 0 ≤ u) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧ c ≤ capTot D.P ∧ capTot D.P ≤ ch ∧
      ∀ (A R : ℕ), 0 < A → ((2 * A + R : ℕ) : ℝ) * u ≤ lbar → ∀ s0 : Start I,
      InBand D m0 M c ch A R s0 → ∀ (N : ℕ) (s1 : Start I),
      Reached.{w'} D m0 M c ch u R s0 N s1 → InBand D m0 M c ch A R s1 ∧
        ∀ (St : Type w') [Fintype St] (e : St → Disturbance) (g : St → ℕ)
          (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)] [DecidableEq (RHist P T)],
          Passing e g R → (∀ h s, 0 ≤ P h s) → (∀ h, ∑ s, P h s = 1) →
          ∃ z a, Held D m0 M c ch u R s1 e g P T z a := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, h5, h6, h⟩ := votes_from_every_start.{w'} b 1
  refine ⟨m0, M, c, ch, h1, h2, h3, h4, h5, h6, fun A R hA hl s0 hs0 N s1 hN => ?_⟩
  have key : InBand D m0 M c ch A R s1 := by
    induction hN with
    | start => exact hs0
    | surprise _ hS hz hv ih => exact (after_surprise hA h1 ih hS hz hv).1
  refine ⟨key, fun St _ e g P T _ _ hS hP0 hP1 => ?_⟩
  have hb : s1.inst.budget ≤ adminCost s1.inst + R := by rw [key.cost]; exact key.stock
  have b' : VoteBase (dataAt D s1) lbar := start_base b (h1.trans_le key.K_mem.1)
    (h4.trans_le key.C_mem.1) key.shares
  obtain ⟨hV, z, a, hv, -, hr⟩ := h s1.K s1.C s1.x key.K_mem.1 key.K_mem.2 key.C_mem.1
    key.C_mem.2 key.shares _ (reserveV e g s1.inst P T R (dataAt D s1) u c) rfl rfl
    (reserve_tree b' hu key.viable hb hS hP0 hP1 (by rw [key.cost]; exact hl)) fun n hn => by
      have : nodeList n.1 = [] := reach_follows.root n hn
      show (billOn _ _ _ _ _ _ _ _ _ _).kap n = 1
      refine ite_eq_left ?_
      show FinancingOpen (billAt _ _ _ _ (nodeList n.1))
      rw [this]; exact viable_open key.viable
  obtain ⟨MM, hz⟩ := in_box hV ((voteEq_hold_iff hr).1.2 hv)
  exact ⟨z, a, reserve_of_eq b'.σ_gt_one b'.reg.β_pos key.viable hb hS hP0 hP1 hV hv hr, hr,
    fun n => (hz n).2.1⟩

/-- **NEGATIVE: a surprise that does not fit.** Drop the bound on its size. A
surprise of `R + 1` units on a date without a cut leaves an institution that is
not viable, so people are not at a start in the band, whatever they had planned. -/
theorem too_big_NEGATIVE {D : VData I κ J} {m0 M c ch : ℝ} {A R : ℕ} {s0 : Start I} {St : Type*}
    {e : St → Disturbance} {g : St → ℕ} {P : List St → St → ℝ} {T : ℕ} (hA : 0 < A)
    (h0 : InBand D m0 M c ch A R s0) (hS : Passing e g R) (z : Plan (RHist P T))
    (a : I → RHist P T → ℝ) (m : RHist P T) {s : St} (hs : e s ≠ Disturbance.budgetCut) :
    ¬ InBand D m0 M c ch A R (after e g R s0 z a m s (R + 1)) := fun h =>
  beyond_reserve_NEGATIVE (g := g) h0.viable (by rw [h0.cost]; exact hA)
    (by rw [h0.cost]; exact h0.stock) hS.no_lasting (nodeList m.1) hs (viable_open h.viable)

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopVoteTreeWitness

/-- The yearly economy at its first date, with the canonical institution. -/
noncomputable def yearStart : Start (Fin 2) where
  K := yearD.P.K0
  C := capTot yearD.P
  x := yearD.x0
  inst := canonicalInstitutionalState

/-- **Witness (PROVED).** Yearly numbers, a reserve of one administration, and a levy
of at most 2% of output. For every `N` there is a place that people reach after
`N` surprises, each of 100 units on a quiet date. That doubles the cost of the
date. From there they can plan again on trees of every length with cuts and
surges, inside the first band. -/
theorem replan_witness : ∃ m0 M c ch, 0 < m0 ∧ 0 < c ∧ ∀ N : ℕ, ∃ s1 : Start (Fin 2),
    Reached.{0} yearD m0 M c ch (1 / 15000) 100 yearStart N s1 ∧
    InBand yearD m0 M c ch 100 100 s1 ∧
    ∀ (T : ℕ) [Fintype (RHist pP T)] [DecidableEq (RHist pP T)],
      ∃ z a, Held yearD m0 M c ch (1 / 15000) 100 s1 eP gP pP T z a := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, h5, h6, h⟩ := replan.{0} yearD_base (u := 1 / 15000)
    (by norm_num)
  have h0 : InBand yearD m0 M c ch 100 100 yearStart :=
    ⟨⟨h2, h3⟩, ⟨h5, h6⟩, ⟨yearD_base.x0_nonneg, yearD_base.x0_sum, yearD_base.able⟩,
      canonical_institutional_viability, canonical_tight.2,
      canonical_tight.1.trans (by rw [canonical_tight.2]; norm_num)⟩
  have hgo := h 100 100 (by norm_num) (by norm_num) yearStart h0
  have hplan : ∀ N s1, Reached.{0} yearD m0 M c ch (1 / 15000) 100 yearStart N s1 →
      ∀ (T : ℕ) [Fintype (RHist pP T)] [DecidableEq (RHist pP T)],
        ∃ z a, Held yearD m0 M c ch (1 / 15000) 100 s1 eP gP pP T z a := fun N s1 hN T _ _ =>
    (hgo N s1 hN).2 (Fin 3) eP gP pP T eP_passing (fun h s => (pP_law.1 h s).le) pP_law.2
  refine ⟨m0, M, c, ch, h1, h4, fun N => ?_⟩
  suffices hN : ∃ s1, Reached.{0} yearD m0 M c ch (1 / 15000) 100 yearStart N s1 by
    obtain ⟨s1, hN⟩ := hN
    exact ⟨s1, hN, (hgo N s1 hN).1, hplan N s1 hN⟩
  induction N with
  | zero => exact ⟨_, .start⟩
  | succ N ih =>
    obtain ⟨s1, hs1⟩ := ih
    classical
    have : Fintype (RHist pP 1) := inferInstance
    obtain ⟨z, a, hz⟩ := hplan N s1 hs1 1
    obtain ⟨m, hm⟩ := node_exists (P := pP) (T := 1) [] trivial (Nat.zero_le _)
    exact ⟨_, .surprise (s := 0) (v := 100) hs1 eP_passing hz (m := m)
      ⟨⟨by rw [hm]; exact Nat.one_pos, pP_law.1 _ _⟩, by decide, by decide⟩⟩

end Witness

end CompleteLoopReplan

#print axioms CompleteLoopReplan.after_surprise
#print axioms CompleteLoopReplan.replan
#print axioms CompleteLoopReplan.too_big_NEGATIVE
#print axioms CompleteLoopReplan.replan_witness
