/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopGrant

/-!
# An unsellable grant beside the grant equilibrium

Reconciliation against main `49bf9c62`: most of this item is already on
main in `CompleteLoopGrant`. `grant_no_last_date` is the complete loop
with no last date and an equal grant of `θ` of output foreseen, with a
consumption floor for every household. `right_floor` is the floor
`θ / (α N)` that a right that can't be sold gives, as accounting at one
node. `lock_floor` is the floor from grants locked for `T` dates, as
accounting along one path. `grant_eaten_NEGATIVE` and `grant_witness`
show a grant that may be sold gives ownership no floor.

**The leak repaired here.** The earlier draft of this file took a
`hold : ℕ → ℝ` with `locked δ g T t ≤ hold t` supplied from nowhere:
`hold` was not the equilibrium's holdings `a j n`, was not issued by
any rule in the file, and was not shown to be at most the capital
`z n 0` of the same equilibrium, so its "share of capital" could
exceed one. No supplied `hold` remains. In its place:

- the issued locked stock of one household is *defined* to be
  `CompleteLoopGrant.locked δ g T t`, the worn grants of the last
  `T` dates, and the floor is read on that defined stock;
- backing is the explicit condition that the total issued to all
  households, `(card I) * locked δ g T t`, is at most the capital
  carried out `z n 0` at the same date of the same equilibrium
  `grant_no_last_date` produces. Under backing, one household's
  issued stock is at most that capital and its share of that capital
  lies between the locked floor over the capital cap `M` and one;
- the equilibrium's own chosen holdings are also bounded exactly:
  `a j n ≤ z n 0` at every node, from clearing
  (`VoteEq.clear`: `z n 0 = ∑ j, a j n`) and no debt
  (`NodeLinks.saving`), both read off the same `Complete` equilibrium.

Exact reuse, applied in proofs: `CompleteLoopGrant.grant_no_last_date`,
`CompleteLoopGrant.lock_floor`, `CompleteLoopGrant.right_floor`,
`CompleteLoopGrant.grant_witness`, `CompleteLoopGrant.no_lock_NEGATIVE`.

**Status: PARTIAL, with the stronger claim OPEN and in one form
false.** Backing is an issuance condition, not derived here from the
grant income `θ * y / N`: if `g` is set to that income, backing must
still be checked, and `unbacked_issued_NEGATIVE` shows the share bound
fails without it. The issued stock is not claimed to sit inside the
chosen holdings `a j n` of the sellable-grant equilibrium:
`sellable_holdings_no_locked_floor_NEGATIVE` shows, from
`grant_witness`, that in that equilibrium a household holds exactly
nothing at dates that never stop coming, so no positive locked floor
holds for its `a`. An equilibrium in which the lock itself forces
those holdings, so capital is more than the claims people chose, is
OPEN, as the landed file states. Nobody votes on the grant here.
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

/-- **Chosen holdings are at most the capital of the same equilibrium
(PROVED).** At every node of a `Complete` equilibrium, one household's
claims carried out `a j n` are at most the capital carried out
`z n 0`: clearing says the claims add up to that capital, and no
household's claims are negative. -/
theorem holdings_le_capital {St : Type u} [Fintype St]
    {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St}
    {P : List St → St → ℝ} {D : VData I κ J} {u c : ℝ}
    {z : Plan (IHist St)} {a : I → IHist St → ℝ}
    (h : Complete e x0 f P D u c z a) (j : I) (n : IHist St) :
    a j n ≤ z n 0 := by
  rw [h.votes.clear n]
  exact single_le_sum (fun i _ => ((h.chain n).1.saving i).1) (mem_univ j)

omit [DecidableEq I] in
/-- **A backed issued locked stock (PROVED).** The issued stock of one
household is defined as `locked δ g T t`; no holding is supplied.
When the total issued to all households is backed by the capital
`cap t` at that date, `(card I) * locked δ g T t ≤ cap t`, and that
capital is positive and at most `M`, then one household's issued
stock is at least the locked floor, at most that capital, and its
share of that capital is at least the floor over `M` and at most
one. The floor itself is `lock_floor` applied with the issued stock
in place of a supplied holding. -/
theorem issued_backed_floor [Nonempty I] {δ g0 M cap : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {g : ℕ → ℝ} {T : ℕ}
    (hg0 : 0 ≤ g0) (hg : ∀ t, g0 ≤ g t) (t : ℕ)
    (hback : (Fintype.card I : ℝ) * locked δ g T t ≤ cap)
    (hc : 0 < cap ∧ cap ≤ M) :
    g0 * ((1 - (1 - δ) ^ T) / δ) ≤ locked δ g T t ∧
      locked δ g T t ≤ cap ∧
      g0 * ((1 - (1 - δ) ^ T) / δ) / M ≤ locked δ g T t / cap ∧
      locked δ g T t / cap ≤ 1 ∧
      (Fintype.card I : ℝ) * locked δ g T t ≤ cap := by
  obtain ⟨hfloor, hshare⟩ :=
    lock_floor hδ hδ1 hg0 hg (fun _ => le_rfl) (fun _ => hc) t
  have hlocked_nonneg : 0 ≤ locked δ g T t := by
    unfold locked
    exact sum_nonneg fun s _ =>
      mul_nonneg (pow_nonneg (by linarith) s) (hg0.trans (hg _))
  have hN : (1 : ℝ) ≤ Fintype.card I := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
  have hle_cap : locked δ g T t ≤ cap :=
    calc locked δ g T t = 1 * locked δ g T t := (one_mul _).symm
      _ ≤ (Fintype.card I : ℝ) * locked δ g T t :=
          mul_le_mul_of_nonneg_right hN hlocked_nonneg
      _ ≤ cap := hback
  exact ⟨hfloor, hle_cap, hshare, (div_le_one hc.1).mpr hle_cap, hback⟩

/-- **The locked issued floor inside the grant equilibrium (PROVED,
PARTIAL).** The complete loop with no last date and the grant
foreseen, as in `grant_no_last_date`, on the history that repeats
`s0`. Beside that same equilibrium `(z, a)`: every household's chosen
holdings are at most the capital carried out at every node; the
defined issued locked stock is at least the locked floor at every
date; and at any date where the total issued to all households is
backed by that date's capital carried out, one household's issued
stock is at most that capital and its share of it lies between the
floor over the equilibrium's capital cap `M` and one. Backing is a
condition on issuance, not derived from the grant income, and the
issued stock is not claimed to sit inside `a`: see the NEGATIVEs. -/
theorem locked_issued_in_grant_equilibrium {St : Type u} [Fintype St]
    [DecidableEq St] [Nonempty St] [Nonempty I]
    {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St}
    {P : List St → St → ℝ} {D : VData I κ J} {u lbar θ : ℝ} {k : ℕ}
    (b : GrantBase D lbar θ) (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k)
    {δ g0 : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hg0 : 0 ≤ g0)
    {g : ℕ → ℝ} {T : ℕ} (hg : ∀ t, g0 ≤ g t) (s0 : St) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ),
      0 < m0 ∧ 0 < cT ∧ Complete e x0 f P (grantD D θ) u cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      (∀ j, ∃ fl > 0, ∀ n, fl ≤ cN ((onTree e x0 f P (grantD D θ) u).house cT)
        ((onTree e x0 f P (grantD D θ) u).r cT z)
        ((onTree e x0 f P (grantD D θ) u).y cT z) j (a j) n) ∧
      (∀ j n, a j n ≤ z n 0) ∧
      ∀ t : ℕ, g0 * ((1 - (1 - δ) ^ T) / δ) ≤ locked δ g T t ∧
        ((Fintype.card I : ℝ) * locked δ g T t
            ≤ z (⟨t, fun _ => s0⟩ : IHist St) 0 →
          locked δ g T t ≤ z (⟨t, fun _ => s0⟩ : IHist St) 0 ∧
          g0 * ((1 - (1 - δ) ^ T) / δ) / M
            ≤ locked δ g T t / z (⟨t, fun _ => s0⟩ : IHist St) 0 ∧
          locked δ g T t / z (⟨t, fun _ => s0⟩ : IHist St) 0 ≤ 1) := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6⟩ :=
    grant_no_last_date b hu hx0 hP hP1 hlev hrow
  refine ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6,
    fun j n => holdings_le_capital h3 j n, fun t => ?_⟩
  have hc : 0 < z (⟨t, fun _ => s0⟩ : IHist St) 0 ∧
      z (⟨t, fun _ => s0⟩ : IHist St) 0 ≤ M :=
    ⟨h1.trans_le (h4 _).1, (h4 _).2⟩
  constructor
  · exact (lock_floor hδ hδ1 hg0 hg (fun _ => le_rfl) (fun _ => hc) t).1
  · intro hback
    obtain ⟨-, hle, hshare, hshare1, -⟩ :=
      issued_backed_floor hδ hδ1 hg0 hg t hback hc
    exact ⟨hle, hshare, hshare1⟩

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

/-- **Witness (PROVED).** Yearly numbers for the issued stock: two
households, grants of `1 / 100` a date locked for `10` dates at wear
`1 / 10`, against capital `1`. The total issued to both households
is backed by that capital, one household's issued stock is at least
the locked floor and at most the capital, its share is at most one,
and the floor itself is above `1 / 200`. Beside it, the sellable
grant equilibrium of `grant_witness` exists, in which the household
that never works eats above a floor and holds no claims at dates
that never stop coming. -/
theorem issued_witness :
    (∃ (c fl : ℝ) (z : Plan (IHist Unit)) (a : Fin 2 → IHist Unit → ℝ),
      idleW.VoteEq c z a ∧ idleD.ℓ 1 = 0 ∧ idleD.x0 1 = 1 / 2 ∧ 0 < fl ∧
      (∀ t, fl ≤ eat idleW c z a 1 t) ∧ (∀ n, 0 < z n 0) ∧
      ∃ᶠ t in atTop, a 1 (at' t) / z (at' t) 0 = 0) ∧
    (1 / 200 : ℝ) < (1 / 100) * ((1 - (1 - 1 / 10 : ℝ) ^ 10) / (1 / 10)) ∧
    (1 / 100 : ℝ) * ((1 - (1 - 1 / 10 : ℝ) ^ 10) / (1 / 10))
      ≤ locked (1 / 10) (fun _ => 1 / 100) 10 10 ∧
    locked (1 / 10) (fun _ => 1 / 100) 10 10 ≤ 1 ∧
    locked (1 / 10) (fun _ => 1 / 100) 10 10 / 1 ≤ 1 ∧
    (Fintype.card (Fin 2) : ℝ) * locked (1 / 10) (fun _ => 1 / 100) 10 10 ≤ 1 := by
  have hbound : locked (1 / 10 : ℝ) (fun _ => 1 / 100) 10 10 ≤ 1 / 10 := by
    unfold locked
    calc ∑ s ∈ range 10, (1 - 1 / 10 : ℝ) ^ s * (1 / 100)
        ≤ ∑ _s ∈ range 10, (1 / 100 : ℝ) := by
          refine sum_le_sum fun s _ => ?_
          have hpow : (1 - 1 / 10 : ℝ) ^ s ≤ 1 :=
            pow_le_one₀ (by norm_num) (by norm_num)
          calc (1 - 1 / 10 : ℝ) ^ s * (1 / 100) ≤ 1 * (1 / 100) :=
                mul_le_mul_of_nonneg_right hpow (by norm_num)
            _ = 1 / 100 := one_mul _
      _ = 1 / 10 := by norm_num [sum_const, Finset.card_range]
  have hback : (Fintype.card (Fin 2) : ℝ)
      * locked (1 / 10) (fun _ => 1 / 100) 10 10 ≤ 1 := by
    norm_num [Fintype.card_fin]
    linarith [hbound]
  obtain ⟨hfloor, hle, -, hshare1, htotal⟩ :=
    issued_backed_floor (I := Fin 2) (δ := 1 / 10) (g0 := 1 / 100)
      (M := 1) (cap := 1) (g := fun _ => 1 / 100) (T := 10)
      (by norm_num) (by norm_num) (by norm_num) (fun _ => le_rfl) 10
      hback ⟨one_pos, le_rfl⟩
  exact ⟨grant_witness, by norm_num, hfloor, hle, hshare1, htotal⟩

/-- **NEGATIVE: backing cannot be dropped.** Grants of `1` locked for
one date at wear `1` issue a stock of `1` to one household. Against
capital `1 / 2` that stock is not at most the capital and its share
of the capital is `2`, not at most one. A supplied holding with no
backing condition could say exactly this and call it a share. -/
theorem unbacked_issued_NEGATIVE :
    locked 1 (fun _ => 1) 1 0 = 1 ∧
    ¬ locked 1 (fun _ => (1 : ℝ)) 1 0 ≤ 1 / 2 ∧
    locked 1 (fun _ => (1 : ℝ)) 1 0 / (1 / 2) = 2 := by
  norm_num [locked, Finset.sum_range_one]

/-- **NEGATIVE: the locked floor does not sit inside the sellable
equilibrium's holdings.** In the grant equilibrium of
`grant_witness`, the household that never works holds exactly
nothing at dates that never stop coming, so no positive floor, in
particular `1 / 200`, bounds its chosen holdings `a 1` at every
date. Identifying a supplied `hold` with `a` in the same equilibrium
is therefore false; an equilibrium where the lock forces the
holdings is a different economy, and OPEN. -/
theorem sellable_holdings_no_locked_floor_NEGATIVE :
    ∃ (c fl : ℝ) (z : Plan (IHist Unit)) (a : Fin 2 → IHist Unit → ℝ),
      idleW.VoteEq c z a ∧ 0 < fl ∧ (∀ n, 0 < z n 0) ∧
      (∃ᶠ t in atTop, a 1 (at' t) = 0) ∧
      ¬ ∀ t, (1 / 200 : ℝ) ≤ a 1 (at' t) := by
  obtain ⟨c, fl, z, a, hv, -, -, hfl, -, hz, hfreq⟩ := grant_witness
  have hzero : ∃ᶠ t in atTop, a 1 (at' t) = 0 :=
    hfreq.mono fun t ht => by
      rcases div_eq_zero_iff.mp ht with h | h
      · exact h
      · exact absurd h (ne_of_gt (hz _))
  refine ⟨c, fl, z, a, hv, hfl, hz, hzero, fun hall => ?_⟩
  obtain ⟨t, ht0, ht1⟩ :=
    (hzero.and_eventually (Eventually.of_forall hall)).exists
  rw [ht0] at ht1
  norm_num at ht1

/-- **NEGATIVE: with no lock the floor is zero.** The lock length
cannot be dropped: at `T = 0` the locked floor of `lock_floor` is
exactly zero, whatever the grant. This is the landed
`no_lock_NEGATIVE` applied at the witness numbers. -/
theorem no_lock_floor_NEGATIVE :
    (1 / 100 : ℝ) * ((1 - (1 - 1 / 10 : ℝ) ^ 0) / (1 / 10)) = 0 :=
  no_lock_NEGATIVE _ _

end UnsellableGrantEquilibrium

#print axioms UnsellableGrantEquilibrium.holdings_le_capital
#print axioms UnsellableGrantEquilibrium.issued_backed_floor
#print axioms UnsellableGrantEquilibrium.locked_issued_in_grant_equilibrium
#print axioms UnsellableGrantEquilibrium.right_floor_witness
#print axioms UnsellableGrantEquilibrium.issued_witness
#print axioms UnsellableGrantEquilibrium.unbacked_issued_NEGATIVE
#print axioms UnsellableGrantEquilibrium.sellable_holdings_no_locked_floor_NEGATIVE
#print axioms UnsellableGrantEquilibrium.no_lock_floor_NEGATIVE
