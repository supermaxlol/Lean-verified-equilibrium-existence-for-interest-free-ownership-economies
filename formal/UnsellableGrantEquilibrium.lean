/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopGrant

/-!
# An unsellable grant beside the grant equilibrium (Lane C item 24)

Reconciliation against main `49bf9c62`: most of this item is already on
main in `CompleteLoopGrant`. `grant_no_last_date` is the complete loop
with no last date and an equal grant of `θ` of output foreseen, with a
consumption floor for every household. `right_floor` is the floor
`θ / (α N)` that a right that can't be sold gives, as accounting at one
node. `lock_floor` is the floor from grants locked for `T` dates, as
accounting along one path. `grant_eaten_NEGATIVE` and `grant_witness`
show a grant that may be sold gives ownership no floor.

What no landed module states is the locked floor read inside that
equilibrium, with the equilibrium's own capital band as the cap in the
share floor. That join is the remainder proved here.

Exact reuse, applied in proofs: `CompleteLoopGrant.grant_no_last_date`,
`CompleteLoopGrant.lock_floor`, `CompleteLoopGrant.right_floor`,
`CompleteLoopGrant.grant_witness`, `CompleteLoopGrant.no_lock_NEGATIVE`.

**Status: PARTIAL.** The equilibrium here is the grant equilibrium of
the landed file, and the locked holdings are supplied: a household is
assumed to hold at least the locked grants at every date. An
equilibrium in which the lock itself forces those holdings, so capital
is more than the claims people chose, is OPEN, as the landed file
states. Nobody votes on the grant here.
-/

namespace UnsellableGrantEquilibrium

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  CompleteLoopProduction CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopRepairRisk CompleteLoopRepairTree CompleteLoopRepairInfinite
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopVoteTreeJoin
  CompleteLoopLongShare CompleteLoopLongShareWorkers CompleteLoopOneOutcome
  CompleteLoopWitness CrraGeneralSigma CompleteLoopGrant

universe u

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **The locked floor inside the grant equilibrium (PROVED, PARTIAL).**
The complete loop with no last date and the grant foreseen, as in
`grant_no_last_date`. Beside it, a household whose grants of at least
`g0` a date can't be sold for `T` dates, and who holds at least the
locked grants at every date, holds at least the locked floor in claims
and at least that floor over the equilibrium's capital cap `M` as a
part of all capital at the dates of one history. The locked holdings
are supplied, not derived from the lock. -/
theorem locked_floor_in_grant_equilibrium {St : Type u} [Fintype St]
    [DecidableEq St] [Nonempty St] [Nonempty I]
    {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St}
    {P : List St → St → ℝ} {D : VData I κ J} {u lbar θ : ℝ} {k : ℕ}
    (b : GrantBase D lbar θ) (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k)
    {δ g0 : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hg0 : 0 ≤ g0)
    {g hold : ℕ → ℝ} {T : ℕ} (hg : ∀ t, g0 ≤ g t)
    (hhold : ∀ t, locked δ g T t ≤ hold t) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ),
      0 < m0 ∧ 0 < cT ∧ Complete e x0 f P (grantD D θ) u cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      (∀ j, ∃ fl > 0, ∀ n, fl ≤ cN ((onTree e x0 f P (grantD D θ) u).house cT)
        ((onTree e x0 f P (grantD D θ) u).r cT z)
        ((onTree e x0 f P (grantD D θ) u).y cT z) j (a j) n) ∧
      ∀ t : ℕ, g0 * ((1 - (1 - δ) ^ T) / δ) ≤ hold t ∧
        g0 * ((1 - (1 - δ) ^ T) / δ) / M ≤ hold t / z (at' t) 0 := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6⟩ :=
    grant_no_last_date b hu hx0 hP hP1 hlev hrow
  refine ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6, fun t => ?_⟩
  exact lock_floor hδ hδ1 hg0 hg hhold
    (fun s => ⟨h1.trans_le (h4 (at' s)).1, (h4 (at' s)).2⟩) t

/-- **The unsellable right's floor at yearly numbers (PROVED).** Two
households, a grant of `1 / 100` of output out of claims' share
`33 / 100`, output `1`, and a household holding no claims at all: it
still gets at least the part `1 / 66` of what claims earn, before the
levy. This is `right_floor` applied, not reproved. -/
theorem right_floor_witness :
    (1 / 100 : ℝ) / ((33 / 100) * Fintype.card (Fin 2)) ≤
      (0 * (((33 / 100 : ℝ) - 1 / 100) * 1) + (1 / 100) * 1 / Fintype.card (Fin 2)) /
        ((33 / 100) * 1) ∧
    (1 / 100 : ℝ) / ((33 / 100) * Fintype.card (Fin 2)) = 1 / 66 := by
  refine ⟨right_floor (I := Fin 2) (θ := 1 / 100) (α := 33 / 100) (y := 1)
    (xj := 0) (by norm_num) (by norm_num) one_pos le_rfl, ?_⟩
  norm_num

/-- **Witness (PROVED).** At the yearly numbers of the landed file the
grant equilibrium exists, the household that never works eats above a
floor and holds no claims at dates that never stop coming when the
grant may be sold, and grants of `1 / 100` a date locked for `10` dates
at wear `1 / 10` give a locked floor above `1 / 200` in claims. The
difference between the two is the right to sell. -/
theorem unsellable_witness :
    (∃ (c fl : ℝ) (z : Plan (IHist Unit)) (a : Fin 2 → IHist Unit → ℝ),
      idleW.VoteEq c z a ∧ idleD.ℓ 1 = 0 ∧ idleD.x0 1 = 1 / 2 ∧ 0 < fl ∧
      (∀ t, fl ≤ eat idleW c z a 1 t) ∧ (∀ n, 0 < z n 0) ∧
      ∃ᶠ t in atTop, a 1 (at' t) / z (at' t) 0 = 0) ∧
    (1 / 200 : ℝ) < (1 / 100) * ((1 - (1 - 1 / 10 : ℝ) ^ 10) / (1 / 10)) := by
  refine ⟨grant_witness, ?_⟩
  norm_num

/-- **NEGATIVE: with no lock the floor is zero.** The lock length
cannot be dropped: at `T = 0` the locked floor of `lock_floor` is
exactly zero, whatever the grant. This is the landed
`no_lock_NEGATIVE` applied at the witness numbers. -/
theorem no_lock_floor_NEGATIVE :
    (1 / 100 : ℝ) * ((1 - (1 - 1 / 10 : ℝ) ^ 0) / (1 / 10)) = 0 :=
  no_lock_NEGATIVE _ _

end UnsellableGrantEquilibrium

#print axioms UnsellableGrantEquilibrium.locked_floor_in_grant_equilibrium
#print axioms UnsellableGrantEquilibrium.right_floor_witness
#print axioms UnsellableGrantEquilibrium.unsellable_witness
#print axioms UnsellableGrantEquilibrium.no_lock_floor_NEGATIVE
