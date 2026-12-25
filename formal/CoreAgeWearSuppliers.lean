/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreWear

/-!
# Stocks that age at unlike rates, mended by named suppliers

`CoreWear` lets each stock wear at its own rate through use: a sector mends
its own stock with a part `ν g` of what it makes. It records the limit:
"The part of wear that comes with age is one rate for all stocks. Unlike
rates of that part move the best split of capital with the amount of
capital, and they stop the core (`CoreSectors.unlike_wear_NEGATIVE`). OPEN."
And a stock there is mended only with its own sector's good.

This file takes that limit in the form the core allows. Each stock ages at
its own extra rate `ε g` on top of the common age rate and its use wear, so
its whole rate is `ageRate = rate + ε g`, unlike across stocks. The extra
wear is mended: `extraMend g = ε g * stock g` is put back into the stock,
holder by holder by claim share, and it is bought from named suppliers —
sector `h` supplies the part `Ssup h g` of sector `g`'s extra mending, the
parts for each `g` adding up to one, so supplier receipts add up to the
whole extra mending (`receipts_sum`). Holders pay for the extra mending of
the stock they hold, and then every stock still returns the same, the
core's return (`returns_paid`): the extra wear and the payment for mending
it cancel. That cancellation is exactly what `unlike_wear_NEGATIVE` says
cannot be had for free at one price with no payment.

## PROVED

- `age_node`: at a node of the core, each stock rolls on less its own whole
  rate of wear — common age, use, and its own extra age rate — plus its
  mending, its extra mending from suppliers, and its new capital; the same
  holder by holder; supplier receipts add up to the extra mending; and
  with the extra mending paid, every stock returns the core's return. It
  rests on `CoreWear.wear_node`'s `WearNode`, field by field.
- `age_loop`: the complete loop with no last date and all of this at every
  node, for any extra age rates and any supplier shares. It rests on
  `CoreWear.wear_loop`.
- `age_witness`: yearly numbers, two sectors. Age wears the first stock at
  8% a year and the second at 8% plus an extra 4%, on top of use wear only
  on the second; the first sector supplies all the extra mending and
  receives a positive amount for it at every node, the second receives
  nothing, and the loop holds.

## NEGATIVE

- `unpaid_NEGATIVE`: drop the payment for the extra mending. Then a stock's
  return is the core's return less its own extra age rate
  (`unpaid_eq`), so two stocks with unlike extra age rates return unlike
  amounts and no single return is right for both. This is the node form of
  `CoreSectors.unlike_wear_NEGATIVE`: unlike age wear at one return, with
  nobody paying to mend it, is not an equilibrium of separate claims.

## Limits

- PARTIAL as a physical join. The extra mending is accounted in units of
  the final good: stocks roll, holders pay, suppliers receive, receipts
  add up. What the suppliers give up in their own goods to supply it, and
  which named final use gives way, is the displacement question for
  mending in many goods; it is not redone here. OPEN in that form.
- The best split of capital is still the core's split for the common age
  rate: extra age wear is mended in full every date, so stocks stay in the
  proportions `CoreSectors` proves best. An economy that lets a fast-ageing
  stock shrink to a new split, with a claim price that moves with the
  amount of capital, is OPEN.
- Extra age rates are given and known; no shock ages one stock alone, and
  wear by use is still a fixed part of what a sector makes, as in
  `CoreWear`.
-/

namespace CoreAgeWearSuppliers

open Finset CoreSectors CoreWear CoreFirms
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CrraGeneralSigma CoreJointTuple

universe u

variable {G : Type*} [Fintype G] [DecidableEq G]

section Node

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable (N : Net G) (ν ε : G → ℝ) (Ssup : G → G → ℝ) (V : VTree Nd I κ J) (z : Plan Nd)
  (a : I → Nd → ℝ)

/-- **The extra mending a stock needs** because it ages faster: its extra
age rate times the stock, in units of the final good. -/
noncomputable def extraMend (n : Nd) (g : G) : ℝ :=
  ε g * stock (worn N ν) V z n g

/-- **A stock's whole rate of wear**: the common age rate and use wear of
`CoreWear.rate`, and its own extra age rate. -/
noncomputable def ageRate (n : Nd) (g : G) : ℝ :=
  rate N ν V z n g + ε g

/-- **What a supplier receives** for extra mending at a node: sector `h`
supplies the part `Ssup h g` of each sector `g`'s extra mending. -/
noncomputable def supplierReceipts (n : Nd) (h : G) : ℝ :=
  ∑ g, Ssup h g * extraMend N ν ε V z n g

/-- **The return on a stock whose extra age wear nobody pays to mend**:
the `WearNode.returns` expression at the whole rate, with no extra
mending paid in. -/
noncomputable def unpaidRet (n : Nd) (g : G) : ℝ :=
  (N.α g * (pr' (worn N ν) V z n g * made (worn N ν) V z n g) + mend N ν V z n g
    - pK N g * (z n 2 * V.lam n * yN V plain z n)
    + pK N g * (rnN V plain z n - iN V plain z n)) / stock (worn N ν) V z n g
    + (1 - ageRate N ν ε V z n g)

/-- **A node where stocks age at unlike rates and suppliers mend the extra
wear.** -/
structure AgeNode (n : Nd) : Prop where
  /-- the sectors, stocks, use wear and owners, as in `CoreWear` -/
  wear : WearNode N ν V z a n
  /-- each stock at the next date is the old one, less its whole rate of
  wear, and what is put into it: mending, extra mending, new capital -/
  roll_age : ∀ k, V.tr.par k = some n → ∀ g, stock (worn N ν) V z k g
    = stock (worn N ν) V z n g - ageRate N ν ε V z n g * stock (worn N ν) V z n g
      + (mend N ν V z n g + extraMend N ν ε V z n g + newCap (worn N ν) V z n g)
  /-- the same for each holder: the whole wear and both mendings fall on
  the owners of that stock, by share -/
  roll_claim_age : ∀ k, V.tr.par k = some n → ∀ g j, claim (worn N ν) V a k g j
    = claim (worn N ν) V a n g j - ageRate N ν ε V z n g * claim (worn N ν) V a n g j
      + ((mend N ν V z n g + extraMend N ν ε V z n g)
          * (claim (worn N ν) V a n g j / stock (worn N ν) V z n g)
        + newClaim (worn N ν) V a n g j)
  /-- supplier receipts add up to the whole extra mending -/
  receipts_sum : ∑ h, supplierReceipts N ν ε Ssup V z n h
    = ∑ g, extraMend N ν ε V z n g
  /-- with the extra mending paid by the holders, every stock returns the
  same, the core's return: extra wear and its mending cancel -/
  returns_paid : ∀ g, (N.α g * (pr' (worn N ν) V z n g * made (worn N ν) V z n g)
        + mend N ν V z n g + extraMend N ν ε V z n g
        - pK N g * (z n 2 * V.lam n * yN V plain z n)
        + pK N g * (rnN V plain z n - iN V plain z n)) / stock (worn N ν) V z n g
      + (1 - ageRate N ν ε V z n g) = (nums V plain z).1 n

variable {N ν ε Ssup V z a}

/-- **Supplier receipts add up (PROVED)**, when the shares for each stock
add up to one. -/
theorem receipts_add_up (hS : ∀ g, ∑ h, Ssup h g = 1) (n : Nd) :
    ∑ h, supplierReceipts N ν ε Ssup V z n h = ∑ g, extraMend N ν ε V z n g := by
  unfold supplierReceipts
  rw [sum_comm]
  exact sum_congr rfl fun g _ => by rw [← sum_mul, hS g, one_mul]

/-- **Unlike age wear at a node, mended by suppliers (PROVED).** From a
`WearNode` and supplier shares adding up to one, the whole `AgeNode`. -/
theorem age_node {n : Nd} (h : WearNode N ν V z a n) (hS : ∀ g, ∑ h, Ssup h g = 1) :
    AgeNode N ν ε Ssup V z a n := by
  refine ⟨h, fun k hk g => ?_, fun k hk g j => ?_, receipts_add_up hS n, fun g => ?_⟩
  · rw [h.roll k hk g]
    unfold ageRate extraMend
    ring
  · rw [h.roll_claim k hk g j]
    unfold ageRate extraMend
    have hS' : stock (worn N ν) V z n g ≠ 0 := (h.sectors.stocks.1 g).ne'
    field_simp
    ring
  · have hS' : stock (worn N ν) V z n g ≠ 0 := (h.sectors.stocks.1 g).ne'
    have hr := h.returns g
    unfold ageRate extraMend
    field_simp at hr ⊢
    linarith [hr]

/-- **Unpaid extra age wear comes straight off the return (PROVED).** -/
theorem unpaid_eq {n : Nd} (h : WearNode N ν V z a n) (g : G) :
    unpaidRet N ν ε V z n g = (nums V plain z).1 n - ε g := by
  have hr := h.returns g
  unfold unpaidRet ageRate
  linarith [hr]

/-- **NEGATIVE: unlike age wear with nobody paying (PROVED).** Drop the
payment for extra mending. Two stocks with unlike extra age rates then
return unlike amounts (`unpaid_eq`), so no single return is right for
both. -/
theorem unpaid_NEGATIVE {n : Nd} (h : WearNode N ν V z a n) {g h' : G}
    (hne : ε g ≠ ε h') :
    ¬ ∃ R, ∀ i, unpaidRet N ν ε V z n i = R := by
  rintro ⟨R, hR⟩
  have hg := hR g
  have hh := hR h'
  rw [unpaid_eq h g] at hg
  rw [unpaid_eq h h'] at hh
  exact hne (by linarith [hg, hh])

end Node

/-! ## No last date -/

section Loop

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  [DecidableEq J] [Fintype S]

/-- **The complete loop with stocks ageing at unlike rates, mended by
named suppliers, and no last date (PROVED).** Any extra age rates and any
supplier shares: the loop of `CoreWear.wear_loop`, with an `AgeNode` at
every node. -/
theorem age_loop [Nonempty G] [DecidableEq S] [Nonempty S] [Nonempty I] {N : Net G}
    (r : NetReg N) (hl : ∀ g, 0 < lam N g) {ν ε : G → ℝ} (hν : ∀ g, ν g < 1)
    {Ssup : G → G → ℝ} (hS : ∀ g, ∑ h, Ssup h g = 1) {D : VData I κ J}
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S} {P : List S → S → ℝ}
    {u lbar : ℝ} {k : ℕ} (b : VoteBase D lbar) (hc : D.thi * lbar < sα N)
    (hw : (1 - D.tlo) * lbar < sω N)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < cT ∧
      SectorLoop (worn N ν) e x0 f P D u cT z a ∧
      (∀ n, AgeNode N ν ε Ssup
        (voteOn (itree S) ihl e x0 f P (netD (worn N ν) D) u fun _ => cT) z a n) ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ ∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6⟩ :=
    wear_loop r hl hν b hc hw hj hu hx0 hP hP1 hlev hrow
  exact ⟨m0, M, cT, ch, z, a, h1, h2, h3, fun n => age_node (h4 n) hS, h5, h6⟩

end Loop

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CompleteLoopCapitalRange

/-- The second stock ages an extra 4% a year; the first does not. -/
noncomputable def ageW : Fin 2 → ℝ := ![0, 1 / 25]

/-- The first sector supplies all the extra mending, for both stocks. -/
noncomputable def supW : Fin 2 → Fin 2 → ℝ := !![1, 1; 0, 0]

theorem supW_sum (g : Fin 2) : ∑ h, supW h g = 1 := by
  fin_cases g <;> norm_num [supW, Fin.sum_univ_two]

/-- **Witness (PROVED).** Yearly numbers, two sectors, real cuts. Use wears
only the second stock (`CoreWear.useW`); age wears the first at 8% a year
and the second at 8% plus an extra 4%. The first sector supplies all the
extra mending and receives a positive amount at every node; the second
receives nothing. The loop holds at every node. -/
theorem age_witness : ∃ (cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    SectorLoop (worn twoN useW) shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000) cT z a ∧
    ∀ n, let V := voteOn (itree Bool) ihl shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
          fun _ => cT
      AgeNode twoN useW ageW supW V z a n ∧ ageRate twoN useW ageW V z n 0 = 2 / 25 ∧
        2 / 25 + 1 / 25 < ageRate twoN useW ageW V z n 1 ∧
        0 < supplierReceipts twoN useW ageW supW V z n 0 ∧
        supplierReceipts twoN useW ageW supW V z n 1 = 0 := by
  obtain ⟨h1, h2, -⟩ := twoN_parts
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨m0, M, cT, ch, z, a, -, -, h3, h4, -, -⟩ := age_loop (S := Bool) (ε := ageW) (Ssup := supW)
    (e := shock) (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000)
    (f := tightRule canonicalInstitutionalState) (k := 1) twoN_reg twoN_pos useW_lt supW_sum
    ownD_base
    (by rw [h1]; norm_num [ownD, yearD]) (by rw [h2]; norm_num [ownD, yearD])
    (fun j => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num) hv hP
    (fun _ => by norm_num [cutP])
    (fun n => by
      have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) ≤ 200 := by
        show (if _ then 2 * 100 else 100) ≤ 200
        split_ifs <;> norm_num
      have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) : ℝ) ≤ 200 := by exact_mod_cast h1
      linarith)
    (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc)
  have hb := net_base (worn_reg twoN_reg useW_lt) twoN_pos ownD_base
    (by show _ < sα twoN; rw [h1]; norm_num [ownD, yearD])
    (by show _ < sω twoN; rw [h2]; norm_num [ownD, yearD])
  refine ⟨cT, z, a, h3, fun n => ?_⟩
  have hK := (h3.loop.chain n).1.owned.1
  have hY := hb.mreg.Y_pos (h3.loop.chain n).1.room hK
  have hδ : ownD.P.δ = 2 / 25 := by norm_num [ownD, yearD, scarceP, ordP]
  have hstock : ∀ g, 0 < stock (worn twoN useW)
      (voteOn (itree Bool) ihl shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
        fun _ => cT) z n g := fun g => ((h4 n).wear.sectors.stocks.1 g)
  refine ⟨h4 n, ?_, ?_, ?_, ?_⟩
  · unfold ageRate
    rw [rate_eq twoN_reg useW_lt twoN_pos hK]
    show ownD.P.δ + (0 : ℝ) / (1 - 0) * _ * _ + ageW 0 = _
    rw [hδ]; norm_num [ageW]
  · unfold ageRate
    rw [rate_eq twoN_reg useW_lt twoN_pos hK, h1]
    show _ < ownD.P.δ + (1 / 5 : ℝ) / (1 - 1 / 5) * (3 / 8 / (1 / 2)) * _ + ageW 1
    rw [hδ]
    have hpos : 0 < (1 / 5 : ℝ) / (1 - 1 / 5) * (3 / 8 / (1 / 2))
        * (yN (voteOn (itree Bool) ihl shock canonicalInstitutionalState
            (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
            fun _ => cT) plain z n
          / kN (voteOn (itree Bool) ihl shock canonicalInstitutionalState
            (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
            fun _ => cT) plain z n) :=
      mul_pos (by norm_num) (div_pos hY hK)
    norm_num [ageW] at hpos ⊢
    linarith [hpos]
  · unfold supplierReceipts extraMend
    rw [Fin.sum_univ_two]
    have e0 : supW 0 0 * (ageW 0 * stock (worn twoN useW)
        (voteOn (itree Bool) ihl shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
          fun _ => cT) z n 0) = 0 := by norm_num [supW, ageW]
    have e1 : supW 0 1 * (ageW 1 * stock (worn twoN useW)
        (voteOn (itree Bool) ihl shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
          fun _ => cT) z n 1)
        = (1 / 25) * stock (worn twoN useW)
          (voteOn (itree Bool) ihl shock canonicalInstitutionalState
            (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
            fun _ => cT) z n 1 := by norm_num [supW, ageW]
    rw [e0, e1, zero_add]
    exact mul_pos (by norm_num) (hstock 1)
  · unfold supplierReceipts
    rw [Fin.sum_univ_two]
    norm_num [supW]

end Witness

end CoreAgeWearSuppliers

#print axioms CoreAgeWearSuppliers.receipts_add_up
#print axioms CoreAgeWearSuppliers.age_node
#print axioms CoreAgeWearSuppliers.unpaid_NEGATIVE
#print axioms CoreAgeWearSuppliers.age_loop
#print axioms CoreAgeWearSuppliers.age_witness
